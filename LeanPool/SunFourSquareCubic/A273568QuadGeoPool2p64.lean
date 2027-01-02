/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable2

/-! # Quad Geo Pool2p64 -/

@[expose] public section

namespace Sun273568.Quad.Geo2
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool64` for the quad geo pool2p64 case. -/
noncomputable abbrev gPool2p64_pool64Part0000 : BasePool := (.leaf ⟨((5303, 2504, -80), (-2104,
    4553, 3040), (1360, -2720, 5015)), 2, 1, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0001 : BasePool := (.leaf ⟨((4063, -3400, -2516), (3880,
    4385,
    340), (1684, -1900, 5287)), 3, 2, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0002 : BasePool := (.node gPool2p64_pool64Part0000
    gPool2p64_pool64Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0003 : BasePool := (.leaf ⟨((2465, -4760, -2380), (3080,
    -863,
    4916), (-4340, -3316, 2137)), 3, 5, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0004 : BasePool := (.leaf ⟨((1129, -5680, -928), (5072,
    535,
    2896),
    (-2720, -1360, 5015)), 4, 2, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0005 : BasePool := (.node gPool2p64_pool64Part0003
    gPool2p64_pool64Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0006 : BasePool := (.node gPool2p64_pool64Part0002
    gPool2p64_pool64Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0007 : BasePool := (.leaf ⟨((-4385, 2600, 2900), (-3560,
    -4447, -1396), (1580, -2804, 4903)), 4, 5, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0008 : BasePool := (.leaf ⟨((-2135, -5000, -2200), (2680,
    -3017, 4256), (-4760, 544, 3383)), 2, 6, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0009 : BasePool := (.node gPool2p64_pool64Part0007
    gPool2p64_pool64Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0010 : BasePool := (.leaf ⟨((-5761, -1052, -320), (-700,
    4825, -3260), (848, -3164, -4865)), 4, 4, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0011 : BasePool := (.leaf ⟨((-2135, -2200, -5000),
    (-4760,
    3383, 544), (2680, 4256, -3017)), 3, 5, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0012 : BasePool := (.node gPool2p64_pool64Part0010
    gPool2p64_pool64Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0013 : BasePool := (.node gPool2p64_pool64Part0009
    gPool2p64_pool64Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0014 : BasePool := (.node gPool2p64_pool64Part0006
    gPool2p64_pool64Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0015 : BasePool := (.leaf ⟨((3175,
    -2740, 4100), (-1004, 4415, 3728), (-4828, -2720, 1921)), 4, 2, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0016 : BasePool := (.leaf ⟨((-5785, -940,
    220), (-884, 5695, 1088), (-388, 1040, -5759)), 2, 2, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0017 : BasePool := (.node gPool2p64_pool64Part0015
    gPool2p64_pool64Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0018 : BasePool := (.leaf ⟨((-4199, 4060,
    -532), (-3332, -2945, 3824), (2380, 3040, 4415)), 2, 2, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0019 : BasePool := (.leaf ⟨((-4199, -532, 4060),
    (2380, 4415, 3040), (-3332, 3824, -2945)), 3, 1, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0020 : BasePool := (.node gPool2p64_pool64Part0018
    gPool2p64_pool64Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0021 : BasePool := (.node gPool2p64_pool64Part0017
    gPool2p64_pool64Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0022 : BasePool := (.leaf ⟨((3871,
    -3460, 2728), (-4228, -1895, 3596), (-1240, -4340, -3745)), 3, 2, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0023 : BasePool := (.leaf ⟨((4505, 3196,
    -1972), (-3140, 4895, 760), (2060, 472, 5471)), 3, 5, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0024 : BasePool := (.node gPool2p64_pool64Part0022
    gPool2p64_pool64Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0025 : BasePool := (.leaf ⟨((-2615, 1160,
    5120), (-2936, -5065, -352), (4352, -2720, 2839)), 4, 3, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0026 : BasePool := (.leaf ⟨((-5569, -908,
    1600), (-340, -4505, -3740), (1808, -3644, 4225)), 4, 4, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0027 : BasePool := (.node gPool2p64_pool64Part0025
    gPool2p64_pool64Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0028 : BasePool := (.node gPool2p64_pool64Part0024
    gPool2p64_pool64Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0029 : BasePool := (.node gPool2p64_pool64Part0021
    gPool2p64_pool64Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0030 : BasePool := (.node gPool2p64_pool64Part0014
    gPool2p64_pool64Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0031 : BasePool := (.leaf ⟨((-5351, -1468, 1900), (1220,
    2335, 5240), (-2068, 5176, -1825)), 3, 1, 16,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0032 : BasePool := (.leaf ⟨((-5761, -1052, 320), (-700,
    4825, 3260), (-848, 3164, -4865)), 3, 4, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0033 : BasePool := (.node gPool2p64_pool64Part0031
    gPool2p64_pool64Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0034 : BasePool := (.leaf ⟨((-4865, 2140, 2480), (2876,
    665,
    5068), (1568, 5420, -1601)), 2, 2, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0035 : BasePool := (.leaf ⟨((5159, 1388, -2420), (-980,
    5665, 1160), (2612, -616, 5215)), 2, 4, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0036 : BasePool := (.node gPool2p64_pool64Part0034
    gPool2p64_pool64Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0037 : BasePool := (.node gPool2p64_pool64Part0033
    gPool2p64_pool64Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0038 : BasePool := (.leaf ⟨((3425, -2212, 4216), (-100,
    5159, 2788), (-4760, -1700, 2975)), 2, 6, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0039 : BasePool := (.leaf ⟨((-4769, -3160, 1292), (-1592,
    95, -5644), (3020, -4940, -935)), 4, 3, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0040 : BasePool := (.node gPool2p64_pool64Part0038
    gPool2p64_pool64Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0041 : BasePool := (.leaf ⟨((-3545, 340, -4660), (4652,
    -289, -3560), (-436, -5848, -95)), 2, 1, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0042 : BasePool := (.leaf ⟨((-4279, 3728, -1480), (2320,
    535, -5360), (-3272, -4496, -1865)), 1, 1, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0043 : BasePool := (.node gPool2p64_pool64Part0041
    gPool2p64_pool64Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0044 : BasePool := (.node gPool2p64_pool64Part0040
    gPool2p64_pool64Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0045 : BasePool := (.node gPool2p64_pool64Part0037
    gPool2p64_pool64Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0046 : BasePool := (.leaf ⟨((5479, -1580, 1372), (-1972,
    -5185, 1904), (700, -2240, -5375)), 1, 2,
    16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0047 : BasePool := (.leaf ⟨((2665, 4720, -2240), (-4720,
    1097, -3304), (-2240, 3304, 4297)), 1, 5, 10,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0048 : BasePool := (.node gPool2p64_pool64Part0046
    gPool2p64_pool64Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0049 : BasePool := (.leaf ⟨((4735, -1760, -2980), (-80,
    4993, -3076), (3460, 2524, 4007)), 2, 5, 14,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0050 : BasePool := (.leaf ⟨((4385, 3860, 520), (-2900,
    2713,
    4316), (2600, -3484, 3937)), 2, 6, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0051 : BasePool := (.node gPool2p64_pool64Part0049
    gPool2p64_pool64Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0052 : BasePool := (.node gPool2p64_pool64Part0048
    gPool2p64_pool64Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0053 : BasePool := (.leaf ⟨((-5185, -340, 2720), (844,
    -5735, 892), (2608, 1180, 5119)), 1, 2, 11,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0054 : BasePool := (.leaf ⟨((-2665, 2240, -4720), (-3904,
    -4375, 128), (-3472, 3200, 3479)), 1, 2, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0055 : BasePool := (.node gPool2p64_pool64Part0053
    gPool2p64_pool64Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0056 : BasePool := (.leaf ⟨((2329, -4580, -2828), (4828,
    415, 3304), (-2380, -3640, 3935)), 1, 2, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0057 : BasePool := (.leaf ⟨((217, 5356, -2380), (-5644,
    833,
    1360), (1580, 2240, 5185)), 2, 1, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0058 : BasePool := (.node gPool2p64_pool64Part0056
    gPool2p64_pool64Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0059 : BasePool := (.node gPool2p64_pool64Part0055
    gPool2p64_pool64Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0060 : BasePool := (.node gPool2p64_pool64Part0052
    gPool2p64_pool64Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0061 : BasePool := (.node gPool2p64_pool64Part0045
    gPool2p64_pool64Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0062 : BasePool := (.node gPool2p64_pool64Part0030
    gPool2p64_pool64Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0063 : BasePool := (.leaf ⟨((-1313, 5716, -40), (-2284,
    -487, 5380), (5240,
    1220, 2335)), 2, 1, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0064 : BasePool := (.leaf ⟨((5375, -1372, -1904), (700,
    5479, -1972), (2240, 1580,
    5185)), 2, 6, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0065 : BasePool := (.node gPool2p64_pool64Part0063
    gPool2p64_pool64Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0066 : BasePool := (.leaf ⟨((-4513, -884, -3640), (-884,
    -5287, 2380), (-3640,
    2380, 3935)), 3, 1, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0067 : BasePool := (.leaf ⟨((-5593, -476, 1700), (1276,
    -4993, 2800), (1220, 3040,
    4865)), 3, 4, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0068 : BasePool := (.node gPool2p64_pool64Part0066
    gPool2p64_pool64Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0069 : BasePool := (.node gPool2p64_pool64Part0065
    gPool2p64_pool64Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0070 : BasePool := (.leaf ⟨((5281, 2420, -808), (-1292,
    935,
    -5644),
    (-2200, 5260, 1375)), 4, 3, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0071 : BasePool := (.leaf ⟨((-2585, 5180, -940), (3332,
    799,
    -4760), (-4076,
    -2632, -3295)), 4, 4, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0072 : BasePool := (.node gPool2p64_pool64Part0070
    gPool2p64_pool64Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0073 : BasePool := (.leaf ⟨((-5695, 1360, 340), (1088,
    3391,
    4660), (884,
    4588, -3545)), 4, 4, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0074 : BasePool := (.leaf ⟨((479, -3880, 4372), (872,
    4385,
    3796), (-5780, 340,
    935)), 2, 2, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0075 : BasePool := (.node gPool2p64_pool64Part0073
    gPool2p64_pool64Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0076 : BasePool := (.node gPool2p64_pool64Part0072
    gPool2p64_pool64Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0077 : BasePool := (.node gPool2p64_pool64Part0069
    gPool2p64_pool64Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0078 : BasePool := (.leaf ⟨((-1535, 3460, -4480), (-1820,
    -4697,
    -3004), (-5360, 604, 2303)), 2, 6, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0079 : BasePool := (.leaf ⟨((-577, 80, 5836), (-2720,
    5185,
    -340),
    (-5164, -2740, -473)), 2, 3, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0080 : BasePool := (.node gPool2p64_pool64Part0078
    gPool2p64_pool64Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0081 : BasePool := (.leaf ⟨((5479, -700, -1972), (1372,
    5375, 1904),
    (1580, -2240, 5185)), 4, 3, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0082 : BasePool := (.leaf ⟨((-5695, 340, 1360), (-884,
    3545,
    -4588), (-1088,
    -4660, -3391)), 4, 3, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0083 : BasePool := (.node gPool2p64_pool64Part0081
    gPool2p64_pool64Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0084 : BasePool := (.node gPool2p64_pool64Part0080
    gPool2p64_pool64Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0085 : BasePool := (.leaf ⟨((4135, 1820, -3740), (-700,
    5503,
    1904), (4100, -896, 4097)), 3, 5, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0086 : BasePool := (.leaf ⟨((1207, -5576, 1360), (824,
    -1207, -5680),
    (5680, 1360, 535)), 1, 4, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0087 : BasePool := (.node gPool2p64_pool64Part0085
    gPool2p64_pool64Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0088 : BasePool := (.leaf ⟨((-793, 1876, 5500), (-3124,
    4543, -2000),
    (-4900, -3200, 385)), 4, 1, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0089 : BasePool := (.leaf ⟨((-1535, 3460, 4480), (-1820,
    -4697, 3004), (5360,
    -604, 2303)), 1, 5, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0090 : BasePool := (.node gPool2p64_pool64Part0088
    gPool2p64_pool64Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0091 : BasePool := (.node gPool2p64_pool64Part0087
    gPool2p64_pool64Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0092 : BasePool := (.node gPool2p64_pool64Part0084
    gPool2p64_pool64Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0093 : BasePool := (.node gPool2p64_pool64Part0077
    gPool2p64_pool64Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0094 : BasePool := (.leaf ⟨((-311, -2600, -5248),
    (-5848, 425, 136), (320, 5240, -2615)), 2, 2, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0095 : BasePool := (.leaf ⟨((857, -5660, 1276), (-5540,
    -415, 1880), (-1724, -1480, -5407)), 4, 2, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0096 : BasePool := (.node gPool2p64_pool64Part0094
    gPool2p64_pool64Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0097 : BasePool := (.leaf ⟨((-2713, 3860, -3484),
    (-2900, -4385, -2600), (-4316, 520, 3937)), 1, 2, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0098 : BasePool := (.leaf ⟨((-5567, -80, -1844),
    (-1760, -1535, 5380), (-556, 5660, 1433)), 1, 3, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0099 : BasePool := (.node gPool2p64_pool64Part0097
    gPool2p64_pool64Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0100 : BasePool := (.node gPool2p64_pool64Part0096
    gPool2p64_pool64Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0101 : BasePool := (.leaf ⟨((4735, 3196,
    -1328), (2140, -935, 5380), (2720, -4828, -1921)), 1, 6, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0102 : BasePool := (.leaf ⟨((-1985, 2860, 4720),
    (-2420, 4057, -3476), (-4960, -3124, -193)), 1, 6, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0103 : BasePool := (.node gPool2p64_pool64Part0101
    gPool2p64_pool64Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0104 : BasePool := (.leaf ⟨((-73, 5840,
    -536), (80, -535, -5840), (-5864, -80, -73)), 2, 3, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0105 : BasePool := (.leaf ⟨((-4375, -3904, -128),
    (2240, -2665, 4720), (-3200, 3472, 3479)), 2, 6, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0106 : BasePool := (.node gPool2p64_pool64Part0104
    gPool2p64_pool64Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0107 : BasePool := (.node gPool2p64_pool64Part0103
    gPool2p64_pool64Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0108 : BasePool := (.node gPool2p64_pool64Part0100
    gPool2p64_pool64Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0109 : BasePool := (.leaf ⟨((-3455, -4540, -1360),
    (-4708,
    3481, 340), (544, 1292, -5695)), 4, 1, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0110 : BasePool := (.leaf ⟨((-5695, -340, -1360), (884,
    3545, -4588), (1088, -4660, -3391)), 1, 2, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0111 : BasePool := (.node gPool2p64_pool64Part0109
    gPool2p64_pool64Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0112 : BasePool := (.leaf ⟨((-4063, -3560, -2284),
    (-3400,
    865, 4700), (-2516, 4580, -2663)), 3, 2, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0113 : BasePool := (.leaf ⟨((-4513, 884, 3640), (884,
    -5287,
    2380), (3640, 2380, 3935)), 2, 4, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0114 : BasePool := (.node gPool2p64_pool64Part0112
    gPool2p64_pool64Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0115 : BasePool := (.node gPool2p64_pool64Part0111
    gPool2p64_pool64Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0116 : BasePool := (.leaf ⟨((89, 5548, 1900), (1900,
    -1825,
    5240), (5548, 536, -1825)), 4, 4, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0117 : BasePool := (.leaf ⟨((3145, 4840, 1040), (-1768,
    2249, -5120), (-4624, 2432, 2665)), 2, 4, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0118 : BasePool := (.node gPool2p64_pool64Part0116
    gPool2p64_pool64Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0119 : BasePool := (.leaf ⟨((1481, 4792, 3040), (-1720,
    -2615, 4960), (5408, -2144, 745)), 4, 4, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0120 : BasePool := (.leaf ⟨((5089, 1148, -2680), (-1220,
    5735, 140), (2648, 436, 5215)), 4, 4, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0121 : BasePool := (.node gPool2p64_pool64Part0119
    gPool2p64_pool64Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0122 : BasePool := (.node gPool2p64_pool64Part0118
    gPool2p64_pool64Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0123 : BasePool := (.node gPool2p64_pool64Part0115
    gPool2p64_pool64Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0124 : BasePool := (.node gPool2p64_pool64Part0108
    gPool2p64_pool64Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0125 : BasePool := (.node gPool2p64_pool64Part0093
    gPool2p64_pool64Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0126 : BasePool := (.node gPool2p64_pool64Part0062
    gPool2p64_pool64Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0127 : BasePool := (.leaf ⟨((-3679, -4120, -1972),
    (-4328,
    2335, 3196),
    (-1460, 3460, -4505)), 1, 2, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0128 : BasePool := (.leaf ⟨((-5449, 2032, 760), (80,
    -1865,
    5560), (2168,
    5176, 1705)), 4, 4, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0129 : BasePool := (.node gPool2p64_pool64Part0127
    gPool2p64_pool64Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0130 : BasePool := (.leaf ⟨((1207, 5576, 1360), (-824,
    -1207, 5680), (5680,
    -1360, 535)), 3, 1, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0131 : BasePool := (.leaf ⟨((-5351, 2068, 1220), (-1900,
    -1825, -5240), (-1468,
    -5176, 2335)), 2, 4, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0132 : BasePool := (.node gPool2p64_pool64Part0130
    gPool2p64_pool64Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0133 : BasePool := (.node gPool2p64_pool64Part0129
    gPool2p64_pool64Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0134 : BasePool := (.leaf ⟨((-641, -3140, -4912), (2788,
    -4505,
    2516), (-5120, -2060, 1985)), 2, 3, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0135 : BasePool := (.leaf ⟨((-3073, 3964, -3040), (-4964,
    -2023,
    2380), (560, 3820, 4415)), 3, 4, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0136 : BasePool := (.node gPool2p64_pool64Part0134
    gPool2p64_pool64Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0137 : BasePool := (.leaf ⟨((2377, 4400, 3064), (-5360,
    1865,
    1480), (136, -3400, 4777)), 3, 3, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0138 : BasePool := (.leaf ⟨((1921, 5540, 128), (5372,
    -1895,
    1396),
    (1360, -340, -5695)), 4, 2, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0139 : BasePool := (.node gPool2p64_pool64Part0137
    gPool2p64_pool64Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0140 : BasePool := (.node gPool2p64_pool64Part0136
    gPool2p64_pool64Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0141 : BasePool := (.node gPool2p64_pool64Part0133
    gPool2p64_pool64Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0142 : BasePool := (.leaf ⟨((-2905, 4964, -1148),
    (3740, 2975, 3400), (3460, 952, -4639)), 2, 5, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0143 : BasePool := (.leaf ⟨((-865, 5464, -1948), (3560,
    -1055, -4540), (-4580, -1852, -3161)), 3, 5, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0144 : BasePool := (.node gPool2p64_pool64Part0142
    gPool2p64_pool64Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0145 : BasePool := (.leaf ⟨((5185, -1460, -2320),
    (-2516, -4505, -2788), (-1088, 3460, -4609)), 2, 2, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0146 : BasePool := (.leaf ⟨((2719, -5192, 220),
    (2200, 1375, 5260), (-4708, -2356, 2585)), 1, 4, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0147 : BasePool := (.node gPool2p64_pool64Part0145
    gPool2p64_pool64Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0148 : BasePool := (.node gPool2p64_pool64Part0144
    gPool2p64_pool64Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0149 : BasePool := (.leaf ⟨((5665, -88,
    -1516), (1480, -991, 5588), (-340, -5780, -935)), 4, 6, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0150 : BasePool := (.leaf ⟨((-865, -4580, -3560),
    (-4700, 2663, -2284), (3400, 2516, -4063)), 4, 6, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0151 : BasePool := (.node gPool2p64_pool64Part0149
    gPool2p64_pool64Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0152 : BasePool := (.leaf ⟨((2977, 1064, 4940),
    (-1064, -5473, 1820), (4940, -1820, -2585)), 4, 4, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0153 : BasePool := (.leaf ⟨((-5473, 1064, 1820),
    (-1064, 2977, -4940), (-1820, -4940, -2585)), 1, 4, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0154 : BasePool := (.node gPool2p64_pool64Part0152
    gPool2p64_pool64Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0155 : BasePool := (.node gPool2p64_pool64Part0151
    gPool2p64_pool64Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0156 : BasePool := (.node gPool2p64_pool64Part0148
    gPool2p64_pool64Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0157 : BasePool := (.node gPool2p64_pool64Part0141
    gPool2p64_pool64Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0158 : BasePool := (.leaf ⟨((-1055, -4568, -3524),
    (-4840,
    -1249, 3068), (-3140, 3460, -3545)), 1, 5, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0159 : BasePool := (.leaf ⟨((-5065, 2560, -1480), (-2560,
    -2327, 4736), (1480, 4736, 3127)), 3, 6, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0160 : BasePool := (.node gPool2p64_pool64Part0158
    gPool2p64_pool64Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0161 : BasePool := (.leaf ⟨((-3145, 1768, -4624), (-4840,
    -2249, 2432), (-1040, 5120, 2665)), 3, 6, 14,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0162 : BasePool := (.leaf ⟨((1975, -2128, -5096), (-2800,
    4279, -2872), (4760, 3400, 425)), 3, 6, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0163 : BasePool := (.node gPool2p64_pool64Part0161
    gPool2p64_pool64Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0164 : BasePool := (.node gPool2p64_pool64Part0160
    gPool2p64_pool64Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0165 : BasePool := (.leaf ⟨((919, 5792, -80), (-4960,
    745,
    -3040), (-2992, 544, 5015)), 3, 1, 6,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0166 : BasePool := (.leaf ⟨((-5119, 1180, 2608), (-892,
    -5735, 844), (2720, 340, 5185)), 4, 2, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0167 : BasePool := (.node gPool2p64_pool64Part0165
    gPool2p64_pool64Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0168 : BasePool := (.leaf ⟨((-535, 2896, 5072), (1360,
    5015,
    -2720), (-5680, 928, -1129)), 3, 6, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0169 : BasePool := (.leaf ⟨((-5633, 740, -1456), (-1540,
    -665, 5620), (544, 5780, 833)), 4, 3, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0170 : BasePool := (.node gPool2p64_pool64Part0168
    gPool2p64_pool64Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0171 : BasePool := (.node gPool2p64_pool64Part0167
    gPool2p64_pool64Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0172 : BasePool := (.node gPool2p64_pool64Part0164
    gPool2p64_pool64Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0173 : BasePool := (.leaf ⟨((-2975, 952, -4964), (-5000,
    289, 3052), (740, 5780, 665)), 1, 5, 3,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0174 : BasePool := (.leaf ⟨((-4417, 2956, -2480), (-2156,
    -5017, -2140), (-3200, -700, 4865)), 4, 4, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0175 : BasePool := (.node gPool2p64_pool64Part0173
    gPool2p64_pool64Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0176 : BasePool := (.leaf ⟨((-457, -5824, 520), (5824,
    -407,
    560), (-520, 560, 5815)), 2, 4, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0177 : BasePool := (.leaf ⟨((289, -340, -5848), (4652,
    -3545, 436), (-3560, -4660, 95)), 4, 2, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0178 : BasePool := (.node gPool2p64_pool64Part0176
    gPool2p64_pool64Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0179 : BasePool := (.node gPool2p64_pool64Part0175
    gPool2p64_pool64Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0180 : BasePool := (.leaf ⟨((5225, 1760, -2000), (-2656,
    3785, -3608), (208, 4120, 4169)), 2, 2, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0181 : BasePool := (.leaf ⟨((-5567, 80, 1844), (1760,
    -1535,
    5380), (556, 5660, 1433)), 4, 2, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0182 : BasePool := (.node gPool2p64_pool64Part0180
    gPool2p64_pool64Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0183 : BasePool := (.leaf ⟨((1535, -3460, -4480), (-4636,
    1895, -3052), (3248, 4340, -2239)), 1, 3, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0184 : BasePool := (.leaf ⟨((-2777, -140, -5164), (2420,
    -5215, -1160), (-4564, -2680, 2527)), 2, 3, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0185 : BasePool := (.node gPool2p64_pool64Part0183
    gPool2p64_pool64Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0186 : BasePool := (.node gPool2p64_pool64Part0182
    gPool2p64_pool64Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0187 : BasePool := (.node gPool2p64_pool64Part0179
    gPool2p64_pool64Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0188 : BasePool := (.node gPool2p64_pool64Part0172
    gPool2p64_pool64Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0189 : BasePool := (.node gPool2p64_pool64Part0157
    gPool2p64_pool64Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0190 : BasePool := (.leaf ⟨((1207, -1360, -5576), (-5680,
    535, -1360), (824, 5680,
    -1207)), 3, 3, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0191 : BasePool := (.leaf ⟨((3935, 2380, -3640), (-2380,
    5287, 884), (3640, 884, 4513)), 3,
    6, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0192 : BasePool := (.node gPool2p64_pool64Part0190
    gPool2p64_pool64Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0193 : BasePool := (.leaf ⟨((5665, -1516, -88), (340,
    935,
    5780), (-1480, -5588, 991)), 4, 5,
    5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0194 : BasePool := (.leaf ⟨((-935, -4420, 3740), (-548,
    3839, 4400), (-5764, 352, -1025)), 4, 4, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0195 : BasePool := (.node gPool2p64_pool64Part0193
    gPool2p64_pool64Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0196 : BasePool := (.node gPool2p64_pool64Part0192
    gPool2p64_pool64Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0197 : BasePool := (.leaf ⟨((2377, -4400, -3064), (5360,
    1865, 1480), (-136, -3400, 4777)), 2, 2,
    14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0198 : BasePool := (.leaf ⟨((-3545, -4652, -436), (340,
    289,
    -5848), (4660, -3560, 95)), 2, 5, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0199 : BasePool := (.node gPool2p64_pool64Part0197
    gPool2p64_pool64Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0200 : BasePool := (.leaf ⟨((5695, 1040, 940), (-1088,
    5759,
    220), (-884, -388, 5785)), 3, 4, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0201 : BasePool := (.leaf ⟨((-65, -2992, 5044), (5120,
    2431,
    1508), (-2860, 4420, 2585)), 3, 5, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0202 : BasePool := (.node gPool2p64_pool64Part0200
    gPool2p64_pool64Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0203 : BasePool := (.node gPool2p64_pool64Part0199
    gPool2p64_pool64Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0204 : BasePool := (.node gPool2p64_pool64Part0196
    gPool2p64_pool64Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0205 : BasePool := (.leaf ⟨((5863, -100, -116), (100,
    -865,
    5800), (-116, -5800, -863)), 3, 2, 14,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0206 : BasePool := (.leaf ⟨((-3689, -3248, 3200), (1360,
    3145, 4760), (-4352, 3736, -1225)), 2, 4, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0207 : BasePool := (.node gPool2p64_pool64Part0205
    gPool2p64_pool64Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0208 : BasePool := (.leaf ⟨((-4583, -3644, 340), (-3356,
    3967, -2720), (1460, -2320, -5185)), 1, 1, 4,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0209 : BasePool := (.leaf ⟨((4631, 2480, -2608), (2992,
    -5015, 544), (-2000, -1760, -5225)), 1, 3, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0210 : BasePool := (.node gPool2p64_pool64Part0208
    gPool2p64_pool64Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0211 : BasePool := (.node gPool2p64_pool64Part0207
    gPool2p64_pool64Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0212 : BasePool := (.leaf ⟨((-4199, -4060, 532), (3332,
    -2945, 3824), (-2380, 3040, 4415)), 3, 3,
    17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0213 : BasePool := (.leaf ⟨((-4135, -1820, 3740), (4132,
    -2401, 3400), (476, 5032, 2975)), 3, 4, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0214 : BasePool := (.node gPool2p64_pool64Part0212
    gPool2p64_pool64Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0215 : BasePool := (.leaf ⟨((5695, -544, 1292), (1360,
    3455,
    -4540), (-340, 4708, 3481)), 4, 6, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0216 : BasePool := (.leaf ⟨((-2431, 3740, -3808), (-5308,
    -1255, 2156), (560, 4340, 3905)), 1, 2, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0217 : BasePool := (.node gPool2p64_pool64Part0215
    gPool2p64_pool64Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0218 : BasePool := (.node gPool2p64_pool64Part0214
    gPool2p64_pool64Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0219 : BasePool := (.node gPool2p64_pool64Part0211
    gPool2p64_pool64Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0220 : BasePool := (.node gPool2p64_pool64Part0204
    gPool2p64_pool64Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0221 : BasePool := (.leaf ⟨((1865, -4496, 3272), (-5360,
    -535, 2320), (-1480, -3728,
    -4279)), 3, 5, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0222 : BasePool := (.leaf ⟨((4769, 2408, -2420), (-3400,
    2975, -3740), (-308, 4444,
    3815)), 2, 4, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0223 : BasePool := (.node gPool2p64_pool64Part0221
    gPool2p64_pool64Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0224 : BasePool := (.leaf ⟨((65, 3668, 4576), (-2380,
    4199,
    -3332), (-5360, -1820,
    1535)), 2, 6, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0225 : BasePool := (.leaf ⟨((5665, 88, -1516), (-1480,
    -991,
    -5588), (-340, 5780, -935)),
    2, 5, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0226 : BasePool := (.node gPool2p64_pool64Part0224
    gPool2p64_pool64Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0227 : BasePool := (.node gPool2p64_pool64Part0223
    gPool2p64_pool64Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0228 : BasePool := (.leaf ⟨((-5695, 1360, -340), (1088,
    3391, -4660), (-884, -4588,
    -3545)), 3, 4, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0229 : BasePool := (.leaf ⟨((-935, -2140, 5380), (3740,
    3937, 2216), (-4420, 3784, 737)),
    3, 5, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0230 : BasePool := (.node gPool2p64_pool64Part0228
    gPool2p64_pool64Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0231 : BasePool := (.leaf ⟨((5159, 2212, -1700), (-100,
    -3425, -4760), (-2788, 4216,
    -2975)), 4, 1, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0232 : BasePool := (.leaf ⟨((-599, -5560, -1768), (-632,
    -1705, 5576), (-5800, 760,
    -425)), 4, 3, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0233 : BasePool := (.node gPool2p64_pool64Part0231
    gPool2p64_pool64Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0234 : BasePool := (.node gPool2p64_pool64Part0230
    gPool2p64_pool64Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0235 : BasePool := (.node gPool2p64_pool64Part0227
    gPool2p64_pool64Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0236 : BasePool := (.leaf ⟨((-4225, -2756, 2992), (3740,
    -935,
    4420), (-1600, 5092, 2431)), 4, 5, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0237 : BasePool := (.leaf ⟨((-5065, -1160, 2720), (2936,
    -2615, 4352),
    (352, 5120, 2839)), 3, 3, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0238 : BasePool := (.node gPool2p64_pool64Part0236
    gPool2p64_pool64Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0239 : BasePool := (.leaf ⟨((5375, 1372, 1904), (-700,
    5479,
    -1972),
    (-2240, 1580, 5185)), 3, 6, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0240 : BasePool := (.leaf ⟨((479, -3880, -4372), (872,
    4385,
    -3796), (5780,
    -340, 935)), 1, 3, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0241 : BasePool := (.node gPool2p64_pool64Part0239
    gPool2p64_pool64Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0242 : BasePool := (.node gPool2p64_pool64Part0238
    gPool2p64_pool64Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0243 : BasePool := (.leaf ⟨((-4505, 3532, 1276), (340,
    -1601, 5632),
    (3740, 4400, 1025)), 1, 5, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0244 : BasePool := (.leaf ⟨((-4961, -952, -2980), (-3080,
    2465, 4340), (548,
    5236, -2585)), 4, 4, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0245 : BasePool := (.node gPool2p64_pool64Part0243
    gPool2p64_pool64Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0246 : BasePool := (.leaf ⟨((2335, 5240, -1220), (-5176,
    1825, -2068),
    (-1468, 1900, 5351)), 3, 2, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0247 : BasePool := (.leaf ⟨((-2431, -3740, -3808), (5308,
    -1255, -2156),
    (560, -4340, 3905)), 3, 2, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0248 : BasePool := (.node gPool2p64_pool64Part0246
    gPool2p64_pool64Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0249 : BasePool := (.node gPool2p64_pool64Part0245
    gPool2p64_pool64Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0250 : BasePool := (.node gPool2p64_pool64Part0242
    gPool2p64_pool64Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0251 : BasePool := (.node gPool2p64_pool64Part0235
    gPool2p64_pool64Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0252 : BasePool := (.node gPool2p64_pool64Part0220
    gPool2p64_pool64Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0253 : BasePool := (.node gPool2p64_pool64Part0189
    gPool2p64_pool64Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0254 : BasePool := (.node gPool2p64_pool64Part0126
    gPool2p64_pool64Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0255 : BasePool := (.leaf ⟨((5215, -2680, 140), (1160,
    2527,
    5164), (-2420, -4564, 2777)), 4, 6, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0256 : BasePool := (.leaf ⟨((-4583, 340, 3644), (-1460,
    5185, -2320), (-3356, -2720, -3967)), 2, 3, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0257 : BasePool := (.node gPool2p64_pool64Part0255
    gPool2p64_pool64Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0258 : BasePool := (.leaf ⟨((5215, 2228, -1496), (2380,
    -2329, 4828), (1240, -4900, -2975)), 3, 5, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0259 : BasePool := (.leaf ⟨((-3145, 4624, 1768), (1040,
    2665, -5120), (-4840, -2432, -2249)), 4, 6, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0260 : BasePool := (.node gPool2p64_pool64Part0258
    gPool2p64_pool64Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0261 : BasePool := (.node gPool2p64_pool64Part0257
    gPool2p64_pool64Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0262 : BasePool := (.leaf ⟨((1825, 1624, 5332), (-4760,
    -2465, 2380), (2900, -5068, 551)), 1, 5, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0263 : BasePool := (.leaf ⟨((473, 2740, -5164), (340,
    -5185,
    -2720), (-5836, -80, -577)), 3, 3, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0264 : BasePool := (.node gPool2p64_pool64Part0262
    gPool2p64_pool64Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0265 : BasePool := (.leaf ⟨((2791, -4340, 2788), (1612,
    3745, 4216), (-4900, -1240, 2975)), 1, 2, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0266 : BasePool := (.leaf ⟨((-407, 5824, -560), (-5824,
    -457, -520), (-560, 520, 5815)), 1, 1, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0267 : BasePool := (.node gPool2p64_pool64Part0265
    gPool2p64_pool64Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0268 : BasePool := (.node gPool2p64_pool64Part0264
    gPool2p64_pool64Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0269 : BasePool := (.node gPool2p64_pool64Part0261
    gPool2p64_pool64Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0270 : BasePool := (.leaf ⟨((89, -5548, -1900), (-1900,
    -1825, 5240), (-5548, 536, -1825)), 1, 1, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0271 : BasePool := (.leaf ⟨((2615, -3040, 4280), (-4000,
    1943, 3824), (-3400, -4624, -1207)), 1, 5, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0272 : BasePool := (.node gPool2p64_pool64Part0270
    gPool2p64_pool64Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0273 : BasePool := (.leaf ⟨((1921, 4828, -2720), (5380,
    -935, 2140), (1328, -3196, -4735)), 1, 1, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0274 : BasePool := (.leaf ⟨((3415, 4648, -1064), (-280,
    -1111, -5752), (-4760, 3400, -425)), 1, 6, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0275 : BasePool := (.node gPool2p64_pool64Part0273
    gPool2p64_pool64Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0276 : BasePool := (.node gPool2p64_pool64Part0272
    gPool2p64_pool64Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0277 : BasePool := (.leaf ⟨((95, 5864, -52), (3160, -95,
    -4940), (-4940, 52, -3161)), 1, 6, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0278 : BasePool := (.leaf ⟨((935, -2140, -5380), (-3196,
    -4735, 1328), (-4828, 2720, -1921)), 1, 3, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0279 : BasePool := (.node gPool2p64_pool64Part0277
    gPool2p64_pool64Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0280 : BasePool := (.leaf ⟨((95, -5848, 436), (-3560,
    289,
    4652), (-4660, -340, -3545)), 2, 5, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0281 : BasePool := (.leaf ⟨((-5855, 248, 236), (40, 4511,
    -3748), (-340, -3740, -4505)), 4, 6, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0282 : BasePool := (.node gPool2p64_pool64Part0280
    gPool2p64_pool64Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0283 : BasePool := (.node gPool2p64_pool64Part0279
    gPool2p64_pool64Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0284 : BasePool := (.node gPool2p64_pool64Part0276
    gPool2p64_pool64Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0285 : BasePool := (.node gPool2p64_pool64Part0269
    gPool2p64_pool64Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0286 : BasePool := (.leaf ⟨((-2945, 3040, -4060), (3824,
    4415, 532), (3332, -2380, -4199)),
    2, 2, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0287 : BasePool := (.leaf ⟨((3145, 4888, -784), (-4760,
    3241, 1112), (1360, 40, 5705)), 2, 6, 17,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0288 : BasePool := (.node gPool2p64_pool64Part0286
    gPool2p64_pool64Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0289 : BasePool := (.leaf ⟨((-5287, 1900, -1684), (-340,
    -4385, -3880), (-2516, -3400, 4063)), 3, 3,
    17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0290 : BasePool := (.leaf ⟨((-5185, 1580, 2240), (2380,
    217,
    5356), (1360, 5644, -833)), 1, 5, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0291 : BasePool := (.node gPool2p64_pool64Part0289
    gPool2p64_pool64Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0292 : BasePool := (.node gPool2p64_pool64Part0288
    gPool2p64_pool64Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0293 : BasePool := (.leaf ⟨((-4415, -3728, 1004), (-2720,
    1921, -4828), (2740, -4100, -3175)), 2,
    6, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0294 : BasePool := (.leaf ⟨((-3521, -3572, 3040), (-4180,
    665, -4060), (2128, -4604, -2945)), 1, 4,
    11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0295 : BasePool := (.node gPool2p64_pool64Part0293
    gPool2p64_pool64Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0296 : BasePool := (.leaf ⟨((-457, 5576, 1760), (5176,
    1207,
    -2480), (-2720, 1360, -5015)), 1,
    4, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0297 : BasePool := (.leaf ⟨((-407, -5824, -560), (5824,
    -457, 520), (-560, -520, 5815)), 3, 4, 15,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0298 : BasePool := (.node gPool2p64_pool64Part0296
    gPool2p64_pool64Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0299 : BasePool := (.node gPool2p64_pool64Part0295
    gPool2p64_pool64Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0300 : BasePool := (.node gPool2p64_pool64Part0292
    gPool2p64_pool64Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0301 : BasePool := (.leaf ⟨((1225, -5224, 2368), (-4760,
    425, 3400), (-3200, -2632,
    -4151)), 3, 5, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0302 : BasePool := (.leaf ⟨((3415, -4648, -1064), (280,
    -1111, 5752), (-4760, -3400,
    -425)), 3, 5, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0303 : BasePool := (.node gPool2p64_pool64Part0301
    gPool2p64_pool64Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0304 : BasePool := (.leaf ⟨((3937, 4184, -1180), (-4216,
    4063, 340), (1060, 620,
    5735)), 4, 4, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0305 : BasePool := (.leaf ⟨((-5273, -2564, 140), (-964,
    2273, 5320), (-2380, 4760,
    -2465)), 2, 1, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0306 : BasePool := (.node gPool2p64_pool64Part0304
    gPool2p64_pool64Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0307 : BasePool := (.node gPool2p64_pool64Part0303
    gPool2p64_pool64Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0308 : BasePool := (.leaf ⟨((5665, 340, -1480), (-340,
    -5287, -2516),
    (-1480, 2516, -5087)), 2, 5, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0309 : BasePool := (.leaf ⟨((-3553, -4604, 760), (3196,
    -3097, -3820),
    (3400, -1900, 4385)), 4, 1, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0310 : BasePool := (.node gPool2p64_pool64Part0308
    gPool2p64_pool64Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0311 : BasePool := (.leaf ⟨((2215, 3820, 3860), (-340,
    -4063, 4216),
    (5420, -1816, -1313)), 2, 5, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0312 : BasePool := (.leaf ⟨((599, 5800, 632), (1768, 425,
    -5576), (-5560,
    760, -1705)), 3, 2, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0313 : BasePool := (.node gPool2p64_pool64Part0311
    gPool2p64_pool64Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0314 : BasePool := (.node gPool2p64_pool64Part0310
    gPool2p64_pool64Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0315 : BasePool := (.node gPool2p64_pool64Part0307
    gPool2p64_pool64Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0316 : BasePool := (.node gPool2p64_pool64Part0300
    gPool2p64_pool64Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0317 : BasePool := (.node gPool2p64_pool64Part0285
    gPool2p64_pool64Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0318 : BasePool := (.leaf ⟨((2201, 1060,
    5332), (-4868, 2945, 1424), (-2420, -4960, 1985)), 4, 3, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0319 : BasePool := (.leaf ⟨((2903, -40, 5096),
    (3880, -3785, -2240), (3304, 4480, -1847)), 1, 3, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0320 : BasePool := (.node gPool2p64_pool64Part0318
    gPool2p64_pool64Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0321 : BasePool := (.leaf ⟨((511, -5552,
    -1820), (-2560, -1855, 4940), (-5252, 364, -2585)), 1, 1, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0322 : BasePool := (.leaf ⟨((-1601, 3532,
    -4400), (-340, 4505, 3740), (5632, 1276, -1025)), 1, 1, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0323 : BasePool := (.node gPool2p64_pool64Part0321
    gPool2p64_pool64Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0324 : BasePool := (.node gPool2p64_pool64Part0320
    gPool2p64_pool64Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0325 : BasePool := (.leaf ⟨((4897, -1496, -2860), (-1496,
    3553, -4420), (2860, 4420, 2585)), 2, 4, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0326 : BasePool := (.leaf ⟨((5215, 140, -2680), (-2420,
    2777, -4564), (1160, 5164, 2527)), 4, 5, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0327 : BasePool := (.node gPool2p64_pool64Part0325
    gPool2p64_pool64Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0328 : BasePool := (.leaf ⟨((4897, -2860, 1496), (2860,
    2585, -4420), (1496, 4420, 3553)), 4, 2, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0329 : BasePool := (.leaf ⟨((-3169, -4708, 1480), (1180,
    985, 5660), (-4792, 3356, 415)), 2, 4, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0330 : BasePool := (.node gPool2p64_pool64Part0328
    gPool2p64_pool64Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0331 : BasePool := (.node gPool2p64_pool64Part0327
    gPool2p64_pool64Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0332 : BasePool := (.node gPool2p64_pool64Part0324
    gPool2p64_pool64Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0333 : BasePool := (.leaf ⟨((-5209, -1820, 1988), (2212,
    -415, 5416), (-1540, 5560, 1055)), 3, 2, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0334 : BasePool := (.leaf ⟨((4033, -4256, 140), (4144,
    3967,
    1220), (-980, -740, 5735)), 2, 1, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0335 : BasePool := (.node gPool2p64_pool64Part0333
    gPool2p64_pool64Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0336 : BasePool := (.leaf ⟨((3415, 1064, 4648), (-4760,
    425,
    3400), (280, -5752, 1111)), 3, 6, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0337 : BasePool := (.leaf ⟨((4063, -1684, -3880), (2516,
    5287, 340), (3400, -1900, 4385)), 4, 4, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0338 : BasePool := (.node gPool2p64_pool64Part0336
    gPool2p64_pool64Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0339 : BasePool := (.node gPool2p64_pool64Part0335
    gPool2p64_pool64Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0340 : BasePool := (.leaf ⟨((-5759, 1040, 388), (-1088,
    -5695, -884), (220, -940, 5785)), 3, 2, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0341 : BasePool := (.leaf ⟨((-1409, 5680, 388), (1312,
    -65,
    5716), (5540, 1460, -1255)), 1, 2, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0342 : BasePool := (.node gPool2p64_pool64Part0340
    gPool2p64_pool64Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0343 : BasePool := (.leaf ⟨((-2777, 140, 5164), (-2420,
    -5215, -1160), (4564, -2680, 2527)), 3, 2, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0344 : BasePool := (.leaf ⟨((-2249, -5120, 1768), (2432,
    -2665, -4624), (4840, -1040, 3145)), 1, 2, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0345 : BasePool := (.node gPool2p64_pool64Part0343
    gPool2p64_pool64Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0346 : BasePool := (.node gPool2p64_pool64Part0342
    gPool2p64_pool64Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0347 : BasePool := (.node gPool2p64_pool64Part0339
    gPool2p64_pool64Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0348 : BasePool := (.node gPool2p64_pool64Part0332
    gPool2p64_pool64Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0349 : BasePool := (.leaf ⟨((-4609, 3460, 1088), (2788,
    4505, -2516), (-2320, -1460,
    -5185)), 3, 2, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0350 : BasePool := (.leaf ⟨((-4001, 2168, -3700), (-4280,
    -2335, 3260), (-268, 4924,
    3175)), 4, 4, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0351 : BasePool := (.node gPool2p64_pool64Part0349
    gPool2p64_pool64Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0352 : BasePool := (.leaf ⟨((-2335, -5240, -1220), (-40,
    -1313, 5716), (-5380,
    2284, 487)), 4, 5, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0353 : BasePool := (.leaf ⟨((2839, -2720, 4352), (4448,
    3785, -536), (-2560, 3560,
    3895)), 2, 2, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0354 : BasePool := (.node gPool2p64_pool64Part0352
    gPool2p64_pool64Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0355 : BasePool := (.node gPool2p64_pool64Part0351
    gPool2p64_pool64Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0356 : BasePool := (.leaf ⟨((-415, -2212, 5416), (1820,
    -5209, -1988),
    (5560, 1540, 1055)), 2, 6, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0357 : BasePool := (.leaf ⟨((5537, 1484, 1240), (884,
    -5287,
    2380), (1720,
    -2060, -5215)), 2, 4, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0358 : BasePool := (.node gPool2p64_pool64Part0356
    gPool2p64_pool64Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0359 : BasePool := (.leaf ⟨((-385, -5840, -380), (5600,
    -257, -1724),
    (1700, -476, 5593)), 4, 6, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0360 : BasePool := (.leaf ⟨((-3647, 2420, 3904), (-4180,
    -3815, -1540), (1904,
    -3740, 4097)), 3, 2, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0361 : BasePool := (.node gPool2p64_pool64Part0359
    gPool2p64_pool64Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0362 : BasePool := (.node gPool2p64_pool64Part0358
    gPool2p64_pool64Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0363 : BasePool := (.node gPool2p64_pool64Part0355
    gPool2p64_pool64Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0364 : BasePool := (.leaf ⟨((-5351, -1220, -2068), (1468,
    2335, -5176), (1900, -5240, -1825)), 2, 2, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0365 : BasePool := (.leaf ⟨((65, -2240, 5420), (784,
    5375,
    2212), (-5812, 700, 359)), 3, 2, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0366 : BasePool := (.node gPool2p64_pool64Part0364
    gPool2p64_pool64Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0367 : BasePool := (.leaf ⟨((2713, 4316, 2900), (3484,
    -3937,
    2600), (3860, 520, -4385)), 4, 4, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0368 : BasePool := (.leaf ⟨((-2135, 712, 5416), (5320,
    1591,
    1888),
    (-1240, 5600, -1225)), 1, 5, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0369 : BasePool := (.node gPool2p64_pool64Part0367
    gPool2p64_pool64Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0370 : BasePool := (.node gPool2p64_pool64Part0366
    gPool2p64_pool64Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0371 : BasePool := (.leaf ⟨((-737, 5380, -2216), (-4420,
    935, 3740), (3784, 2140, 3937)), 1, 2, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0372 : BasePool := (.leaf ⟨((289, 5848, 340), (3560, 95,
    -4660),
    (-4652, 436, -3545)), 1, 4, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0373 : BasePool := (.node gPool2p64_pool64Part0371
    gPool2p64_pool64Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0374 : BasePool := (.leaf ⟨((-799, -5768, 700), (-4760,
    1055, 3260),
    (-3332, -124, -4825)), 4, 4, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0375 : BasePool := (.leaf ⟨((3391, 4660, -1088), (-4588,
    3545, 884), (1360,
    340, 5695)), 1, 3, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0376 : BasePool := (.node gPool2p64_pool64Part0374
    gPool2p64_pool64Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0377 : BasePool := (.node gPool2p64_pool64Part0373
    gPool2p64_pool64Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0378 : BasePool := (.node gPool2p64_pool64Part0370
    gPool2p64_pool64Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0379 : BasePool := (.node gPool2p64_pool64Part0363
    gPool2p64_pool64Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0380 : BasePool := (.node gPool2p64_pool64Part0348
    gPool2p64_pool64Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0381 : BasePool := (.node gPool2p64_pool64Part0317
    gPool2p64_pool64Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0382 : BasePool := (.leaf ⟨((-193,
    5780, -976), (-3020, -935, -4940), (-5024, 340, 3007)), 1, 3, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0383 : BasePool := (.leaf ⟨((4063, 3880,
    1684), (3400, -4385, 1900), (2516, -340, -5287)), 1, 2, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0384 : BasePool := (.node gPool2p64_pool64Part0382
    gPool2p64_pool64Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0385 : BasePool := (.leaf ⟨((3047, 4196,
    2740), (-3196, 4097, -2720), (-3860, -80, 4415)), 2, 1, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0386 : BasePool := (.leaf ⟨((-535, -5072, -2896),
    (5680, -1129, 928), (-1360, -2720, 5015)), 3, 5, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0387 : BasePool := (.node gPool2p64_pool64Part0385
    gPool2p64_pool64Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0388 : BasePool := (.node gPool2p64_pool64Part0384
    gPool2p64_pool64Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0389 : BasePool := (.leaf ⟨((-3689,
    -4352, -1360), (-4480, 3785, 40), (848, 1064, -5705)), 2, 1, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0390 : BasePool := (.leaf ⟨((2377, 3064,
    -4400), (136, 4777, 3400), (5360, -1480, 1865)), 1, 4, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0391 : BasePool := (.node gPool2p64_pool64Part0389
    gPool2p64_pool64Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0392 : BasePool := (.leaf ⟨((-3553, 1220,
    -4504), (4420, -935, -3740), (-1496, -5660, -353)), 1, 2, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0393 : BasePool := (.leaf ⟨((4385, -3880,
    -340), (3400, 4063, -2516), (1900, 1684, 5287)), 1, 5, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0394 : BasePool := (.node gPool2p64_pool64Part0392
    gPool2p64_pool64Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0395 : BasePool := (.node gPool2p64_pool64Part0391
    gPool2p64_pool64Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0396 : BasePool := (.node gPool2p64_pool64Part0388
    gPool2p64_pool64Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0397 : BasePool := (.leaf ⟨((-3545, 436, 4652), (-4660,
    95,
    -3560), (-340, -5848, 289)), 2, 6, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0398 : BasePool := (.leaf ⟨((95,
    -5848, -436), (-3560, 289, -4652), (4660, 340, -3545)), 1, 6, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0399 : BasePool := (.node gPool2p64_pool64Part0397
    gPool2p64_pool64Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0400 : BasePool := (.leaf ⟨((-415,
    3640, 4580), (5560, -1183, 1444), (1820, 4444, -3367)), 3, 6, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0401 : BasePool := (.leaf ⟨((3745, 3596,
    -2728), (4340, -1895, 3460), (1240, -4228, -3871)), 4, 6, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0402 : BasePool := (.node gPool2p64_pool64Part0400
    gPool2p64_pool64Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0403 : BasePool := (.node gPool2p64_pool64Part0399
    gPool2p64_pool64Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0404 : BasePool := (.leaf ⟨((-1055, 4568, -3524), (4840,
    -1249, -3068), (-3140, -3460, -3545)), 3, 6, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0405 : BasePool := (.leaf ⟨((-2849, -1132, 5000), (-980,
    5735, 740), (-5032, -476, -2975)), 4, 1, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0406 : BasePool := (.node gPool2p64_pool64Part0404
    gPool2p64_pool64Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0407 : BasePool := (.leaf ⟨((439, 752, 5800), (-80,
    -5815,
    760), (5848, -136, -425)), 3, 1, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0408 : BasePool := (.leaf ⟨((-4711, 2900, -1948), (3052,
    1825, -4664), (-1700, -4760, -2975)), 1, 2, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0409 : BasePool := (.node gPool2p64_pool64Part0407
    gPool2p64_pool64Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0410 : BasePool := (.node gPool2p64_pool64Part0406
    gPool2p64_pool64Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0411 : BasePool := (.node gPool2p64_pool64Part0403
    gPool2p64_pool64Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0412 : BasePool := (.node gPool2p64_pool64Part0396
    gPool2p64_pool64Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0413 : BasePool := (.leaf ⟨((5855, 40, 340), (296, 2335,
    -5372), (-172, 5380, 2329)), 4, 2,
    1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0414 : BasePool := (.leaf ⟨((2719, 2200, -4708), (5192,
    -1375, 2356), (-220, -5260, -2585)), 2, 2, 10,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0415 : BasePool := (.node gPool2p64_pool64Part0413
    gPool2p64_pool64Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0416 : BasePool := (.leaf ⟨((-4135, 3740, 1820), (-476,
    -2975, 5032), (4132, 3400, 2401)), 1, 2, 3,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0417 : BasePool := (.leaf ⟨((-4513, 884, -3640), (884,
    -5287, -2380), (-3640, -2380, 3935)), 1, 4, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0418 : BasePool := (.node gPool2p64_pool64Part0416
    gPool2p64_pool64Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0419 : BasePool := (.node gPool2p64_pool64Part0415
    gPool2p64_pool64Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0420 : BasePool := (.leaf ⟨((2023, -3964, -3820), (-4964,
    -3073, 560), (-2380, 3040, -4415)), 4, 4,
    18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0421 : BasePool := (.leaf ⟨((863, 4916, 3080), (-3316,
    -2137, 4340), (4760, -2380, 2465)), 1, 4, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0422 : BasePool := (.node gPool2p64_pool64Part0420
    gPool2p64_pool64Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0423 : BasePool := (.leaf ⟨((473, -5164, -2740), (-5836,
    -577, 80), (-340, 2720, -5185)), 1, 4, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0424 : BasePool := (.leaf ⟨((1025, -352, -5764), (-4400,
    -3839, -548), (-3740, 4420, -935)), 1, 6, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0425 : BasePool := (.node gPool2p64_pool64Part0423
    gPool2p64_pool64Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0426 : BasePool := (.node gPool2p64_pool64Part0422
    gPool2p64_pool64Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0427 : BasePool := (.node gPool2p64_pool64Part0419
    gPool2p64_pool64Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0428 : BasePool := (.leaf ⟨((-3785, 4448, 536), (-2720,
    -2839, 4352), (3560, 2560, 3895)),
    4, 6, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0429 : BasePool := (.leaf ⟨((-2335, 40, -5380), (296,
    -5855,
    -172), (-5372, -340, 2329)), 3, 2, 14,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0430 : BasePool := (.node gPool2p64_pool64Part0428
    gPool2p64_pool64Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0431 : BasePool := (.leaf ⟨((-5209, -1540, -2212), (1988,
    1055, -5416), (1820, -5560, -415)), 1, 2,
    13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0432 : BasePool := (.leaf ⟨((-1535, -4480, -3460), (5360,
    -2303, 604), (-1820, -3004, 4697)), 4, 6, 5,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0433 : BasePool := (.node gPool2p64_pool64Part0431
    gPool2p64_pool64Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0434 : BasePool := (.node gPool2p64_pool64Part0430
    gPool2p64_pool64Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0435 : BasePool := (.leaf ⟨((1129, 5600, -1328), (-5728,
    1225, 296), (560, 1240, 5705)), 3,
    2, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0436 : BasePool := (.leaf ⟨((2615, -3040, -4280), (-4000,
    1943, -3824), (3400, 4624, -1207)), 2, 6,
    13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0437 : BasePool := (.node gPool2p64_pool64Part0435
    gPool2p64_pool64Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0438 : BasePool := (.leaf ⟨((935, -2140, 5380), (-3196,
    -4735, -1328), (4828, -2720, -1921)), 2,
    2, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0439 : BasePool := (.leaf ⟨((1129, -5600, -1328), (5728,
    1225, -296), (560, -1240, 5705)), 1, 2, 14,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0440 : BasePool := (.node gPool2p64_pool64Part0438
    gPool2p64_pool64Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0441 : BasePool := (.node gPool2p64_pool64Part0437
    gPool2p64_pool64Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0442 : BasePool := (.node gPool2p64_pool64Part0434
    gPool2p64_pool64Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0443 : BasePool := (.node gPool2p64_pool64Part0427
    gPool2p64_pool64Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0444 : BasePool := (.node gPool2p64_pool64Part0412
    gPool2p64_pool64Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0445 : BasePool := (.leaf ⟨((-1055, -4568, 3524), (-4840,
    -1249,
    -3068), (3140, -3460, -3545)), 2, 6, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0446 : BasePool := (.leaf ⟨((1129, 1328, 5600), (560,
    -5705,
    1240),
    (5728, 296, -1225)), 4, 4, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0447 : BasePool := (.node gPool2p64_pool64Part0445
    gPool2p64_pool64Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0448 : BasePool := (.leaf ⟨((1225, -1888, -5416), (5600,
    1591, 712),
    (1240, -5320, 2135)), 4, 6, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0449 : BasePool := (.leaf ⟨((-3553, -1220, 4504), (-4420,
    -935, -3740),
    (1496, -5660, -353)), 4, 3, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0450 : BasePool := (.node gPool2p64_pool64Part0448
    gPool2p64_pool64Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0451 : BasePool := (.node gPool2p64_pool64Part0447
    gPool2p64_pool64Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0452 : BasePool := (.leaf ⟨((-1249, 4568, 3460), (-4840,
    1055, -3140), (-3068, -3524, 3545)), 2, 1, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0453 : BasePool := (.leaf ⟨((5537, -1240, -1484), (-1720,
    -5215, -2060), (-884, 2380, -5287)), 2, 2, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0454 : BasePool := (.node gPool2p64_pool64Part0452
    gPool2p64_pool64Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0455 : BasePool := (.leaf ⟨((-2431, -2492, 4720),
    (3740, 2905, 3460), (-3808, 4444, 385)), 4, 4, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0456 : BasePool := (.leaf ⟨((5185, 1460, 2320), (2516,
    -4505, -2788), (1088, 3460, -4609)), 3, 3, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0457 : BasePool := (.node gPool2p64_pool64Part0455
    gPool2p64_pool64Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0458 : BasePool := (.node gPool2p64_pool64Part0454
    gPool2p64_pool64Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0459 : BasePool := (.node gPool2p64_pool64Part0451
    gPool2p64_pool64Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0460 : BasePool := (.leaf ⟨((-5569,
    -1600, 908), (1808, -4225, 3644), (-340, 3740, 4505)), 1, 2, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0461 : BasePool := (.leaf ⟨((2879, 620,
    -5072), (-1228, 5735, 4), (4960, 1060, 2945)), 2, 3, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0462 : BasePool := (.node gPool2p64_pool64Part0460
    gPool2p64_pool64Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0463 : BasePool := (.leaf ⟨((-4121, -100,
    -4172), (3428, -3425, -3304), (-2380, -4760, 2465)), 3, 3, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0464 : BasePool := (.leaf ⟨((-1955, -3910,
    -3910), (-3910, -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0465 : BasePool := (.node gPool2p64_pool64Part0463
    gPool2p64_pool64Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0466 : BasePool := (.node gPool2p64_pool64Part0462
    gPool2p64_pool64Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0467 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0468 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0469 : BasePool := (.node gPool2p64_pool64Part0467
    gPool2p64_pool64Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0470 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0471 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0472 : BasePool := (.node gPool2p64_pool64Part0470
    gPool2p64_pool64Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0473 : BasePool := (.node gPool2p64_pool64Part0469
    gPool2p64_pool64Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0474 : BasePool := (.node gPool2p64_pool64Part0466
    gPool2p64_pool64Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0475 : BasePool := (.node gPool2p64_pool64Part0459
    gPool2p64_pool64Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0476 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910,
    3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0477 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910,
    3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0478 : BasePool := (.node gPool2p64_pool64Part0476
    gPool2p64_pool64Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0479 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910),
    (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0480 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910),
    (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0481 : BasePool := (.node gPool2p64_pool64Part0479
    gPool2p64_pool64Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0482 : BasePool := (.node gPool2p64_pool64Part0478
    gPool2p64_pool64Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0483 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0484 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0485 : BasePool := (.node gPool2p64_pool64Part0483
    gPool2p64_pool64Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0486 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910, -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0487 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910, -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0488 : BasePool := (.node gPool2p64_pool64Part0486
    gPool2p64_pool64Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0489 : BasePool := (.node gPool2p64_pool64Part0485
    gPool2p64_pool64Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0490 : BasePool := (.node gPool2p64_pool64Part0482
    gPool2p64_pool64Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0491 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0492 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0493 : BasePool := (.node gPool2p64_pool64Part0491
    gPool2p64_pool64Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0494 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0495 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0496 : BasePool := (.node gPool2p64_pool64Part0494
    gPool2p64_pool64Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0497 : BasePool := (.node gPool2p64_pool64Part0493
    gPool2p64_pool64Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0498 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4,
    0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0499 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0500 : BasePool := (.node gPool2p64_pool64Part0498
    gPool2p64_pool64Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0501 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4,
    0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0502 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0503 : BasePool := (.node gPool2p64_pool64Part0501
    gPool2p64_pool64Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0504 : BasePool := (.node gPool2p64_pool64Part0500
    gPool2p64_pool64Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0505 : BasePool := (.node gPool2p64_pool64Part0497
    gPool2p64_pool64Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0506 : BasePool := (.node gPool2p64_pool64Part0490
    gPool2p64_pool64Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0507 : BasePool := (.node gPool2p64_pool64Part0475
    gPool2p64_pool64Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0508 : BasePool := (.node gPool2p64_pool64Part0444
    gPool2p64_pool64Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0509 : BasePool := (.node gPool2p64_pool64Part0381
    gPool2p64_pool64Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p64_pool64Part0510 : BasePool := (.node gPool2p64_pool64Part0254
    gPool2p64_pool64Part0509)

/-- Generated certificate root. -/
noncomputable def pool64 : BasePool := gPool2p64_pool64Part0510

theorem pool64_ok : poolValid 17 23 dirs17 dirs23 pool64 = true := by
  decide +kernel

end Sun273568.Quad.Geo2
