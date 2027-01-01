/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable2

/-! # Quad Geo Pool2p63 -/

@[expose] public section

namespace Sun273568.Quad.Geo2
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool63` for the quad geo pool2p63 case. -/
noncomputable abbrev gPool2p63_pool63_part_0000 : BasePool := (.leaf ⟨((3871, -4228, -1240), (-3460,
    -1895, -4340), (2728, 3596, -3745)), 4, 4, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0001 : BasePool := (.leaf ⟨((2665, 2240, -4720), (2240,
    4297,
    3304), (4720, -3304, 1097)), 4, 6, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0002 : BasePool := (.node gPool2p63_pool63_part_0000
    gPool2p63_pool63_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0003 : BasePool := (.leaf ⟨((-1055, -3140, 4840), (-5372,
    2329, 340), (-2104, -4372, -3295)), 1, 1, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0004 : BasePool := (.leaf ⟨((4769, 2420, -2408), (308,
    3815,
    4444), (3400, -3740, 2975)), 2, 2, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0005 : BasePool := (.node gPool2p63_pool63_part_0003
    gPool2p63_pool63_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0006 : BasePool := (.node gPool2p63_pool63_part_0002
    gPool2p63_pool63_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0007 : BasePool := (.leaf ⟨((-5209, 1820, -1988),
    (-2212, -415, 5416), (1540, 5560, 1055)), 2, 3, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0008 : BasePool := (.leaf ⟨((5303, 80, -2504), (1360,
    -5015, 2720), (-2104, -3040, -4553)), 2, 3, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0009 : BasePool := (.node gPool2p63_pool63_part_0007
    gPool2p63_pool63_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0010 : BasePool := (.leaf ⟨((4009, 4280, 88), (2888,
    -2615, -4384), (-3160, 3040, -3895)), 3, 3, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0011 : BasePool := (.leaf ⟨((2431, -5308, -560), (-3740,
    -1255, -4340), (3808, 2156, -3905)), 3, 4, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0012 : BasePool := (.node gPool2p63_pool63_part_0010
    gPool2p63_pool63_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0013 : BasePool := (.node gPool2p63_pool63_part_0009
    gPool2p63_pool63_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0014 : BasePool := (.node gPool2p63_pool63_part_0006
    gPool2p63_pool63_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0015 : BasePool := (.leaf ⟨((-5185,
    340, -2720), (-844, -5735, 892), (-2608, 1180, 5119)), 4, 3, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0016 : BasePool := (.leaf ⟨((2335, -4120,
    3460), (-4328, -3679, -1460), (3196, -1972, -4505)), 3, 1, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0017 : BasePool := (.node gPool2p63_pool63_part_0015
    gPool2p63_pool63_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0018 : BasePool := (.leaf ⟨((191,
    5012, -3040), (2060, -2905, -4660), (-5488, -916, -1855)), 1, 4, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0019 : BasePool := (.leaf ⟨((-353, -5800,
    796), (1720, -865, -5540), (5596, -100, 1753)), 3, 2, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0020 : BasePool := (.node gPool2p63_pool63_part_0018
    gPool2p63_pool63_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0021 : BasePool := (.node gPool2p63_pool63_part_0017
    gPool2p63_pool63_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0022 : BasePool := (.leaf ⟨((4777,
    3400, -136), (1480, -1865, 5360), (3064, -4400, -2377)), 2, 3, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0023 : BasePool := (.leaf ⟨((-737, 2216,
    -5380), (3784, -3937, -2140), (-4420, -3740, -935)), 4, 4, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0024 : BasePool := (.node gPool2p63_pool63_part_0022
    gPool2p63_pool63_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0025 : BasePool := (.leaf ⟨((-3647,
    3904, 2420), (-1904, -4097, 3740), (4180, 1540, 3815)), 2, 1, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0026 : BasePool := (.leaf ⟨((985, 5660,
    1180), (3356, 415, -4792), (-4708, 1480, -3169)), 3, 2, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0027 : BasePool := (.node gPool2p63_pool63_part_0025
    gPool2p63_pool63_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0028 : BasePool := (.node gPool2p63_pool63_part_0024
    gPool2p63_pool63_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0029 : BasePool := (.node gPool2p63_pool63_part_0021
    gPool2p63_pool63_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0030 : BasePool := (.node gPool2p63_pool63_part_0014
    gPool2p63_pool63_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0031 : BasePool := (.leaf ⟨((-4415, 3728, -1004), (2720,
    1921, -4828), (-2740, -4100, -3175)), 3, 6, 11,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0032 : BasePool := (.leaf ⟨((-1193, -5624, -1160),
    (-2824,
    -457, 5120), (-5000, 1600, -2615)), 1, 1, 14,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0033 : BasePool := (.node gPool2p63_pool63_part_0031
    gPool2p63_pool63_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0034 : BasePool := (.leaf ⟨((-577, -5836, -80), (-5164,
    473,
    2740), (-2720, 340, -5185)), 2, 1, 6,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0035 : BasePool := (.leaf ⟨((4769, -2408, 2420), (3400,
    2975, -3740), (308, 4444, 3815)), 3, 1, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0036 : BasePool := (.node gPool2p63_pool63_part_0034
    gPool2p63_pool63_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0037 : BasePool := (.node gPool2p63_pool63_part_0033
    gPool2p63_pool63_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0038 : BasePool := (.leaf ⟨((-5695, 940, 1040), (1292,
    1831,
    5420), (544, 5492, -1985)), 3, 1, 18,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0039 : BasePool := (.leaf ⟨((-3647, -4180, -1904), (2420,
    -3815, 3740), (-3904, 1540, 4097)), 3, 3, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0040 : BasePool := (.node gPool2p63_pool63_part_0038
    gPool2p63_pool63_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0041 : BasePool := (.leaf ⟨((-4183, -3560, -2056), (1880,
    -4265, 3560), (-3656, 1880, 4183)), 3, 3, 16,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0042 : BasePool := (.leaf ⟨((-1537, 16, 5660), (4384,
    3713,
    1180), (-3580, 4540, -985)), 3, 4, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0043 : BasePool := (.node gPool2p63_pool63_part_0041
    gPool2p63_pool63_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0044 : BasePool := (.node gPool2p63_pool63_part_0040
    gPool2p63_pool63_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0045 : BasePool := (.node gPool2p63_pool63_part_0037
    gPool2p63_pool63_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0046 : BasePool := (.leaf ⟨((-4375, 3904, 128), (-2240,
    -2665, 4720), (3200, 3472, 3479)),
    3, 6, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0047 : BasePool := (.leaf ⟨((-4513, -884, 3640), (-884,
    -5287, -2380), (3640, -2380, 3935)), 4, 1,
    3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0048 : BasePool := (.node gPool2p63_pool63_part_0046
    gPool2p63_pool63_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0049 : BasePool := (.leaf ⟨((-4225, -3524, 2032), (740,
    2215, 5380), (-4000, 4132, -1151)), 4, 6,
    10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0050 : BasePool := (.leaf ⟨((5759, -1088, 220), (1040,
    5695,
    940), (-388, -884, 5785)), 4, 1, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0051 : BasePool := (.node gPool2p63_pool63_part_0049
    gPool2p63_pool63_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0052 : BasePool := (.node gPool2p63_pool63_part_0048
    gPool2p63_pool63_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0053 : BasePool := (.leaf ⟨((-3383, -544, 4760), (-544,
    5833, 280), (-4760, -280, -3415)), 4, 1,
    18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0054 : BasePool := (.leaf ⟨((-385, -3808, 4444), (-4720,
    -2431, -2492), (3460, -3740, -2905)), 2, 6, 3,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0055 : BasePool := (.node gPool2p63_pool63_part_0053
    gPool2p63_pool63_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0056 : BasePool := (.leaf ⟨((5695, -340, -1360), (-268,
    -5849, 340), (-1376, -268, -5695)), 4, 1, 4,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0057 : BasePool := (.leaf ⟨((-3785, -4448, -536), (2720,
    -2839, 4352), (-3560, 2560, 3895)), 1, 6, 12,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0058 : BasePool := (.node gPool2p63_pool63_part_0056
    gPool2p63_pool63_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0059 : BasePool := (.node gPool2p63_pool63_part_0055
    gPool2p63_pool63_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0060 : BasePool := (.node gPool2p63_pool63_part_0052
    gPool2p63_pool63_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0061 : BasePool := (.node gPool2p63_pool63_part_0045
    gPool2p63_pool63_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0062 : BasePool := (.node gPool2p63_pool63_part_0030
    gPool2p63_pool63_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0063 : BasePool := (.leaf ⟨((-385, 380, 5840), (-5852,
    -89,
    -380),
    (64, -5852, 385)), 1, 4, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0064 : BasePool := (.leaf ⟨((1727, -3860, -4064), (5260,
    2585, -220), (1936,
    -3580, 4223)), 4, 2, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0065 : BasePool := (.node gPool2p63_pool63_part_0063
    gPool2p63_pool63_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0066 : BasePool := (.leaf ⟨((-1535, 4480, 3460), (-5360,
    -2303, 604), (1820,
    -3004, 4697)), 1, 6, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0067 : BasePool := (.leaf ⟨((-4225, 4000, 740), (3952,
    4289,
    -620), (-964, 52,
    -5785)), 3, 4, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0068 : BasePool := (.node gPool2p63_pool63_part_0066
    gPool2p63_pool63_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0069 : BasePool := (.node gPool2p63_pool63_part_0065
    gPool2p63_pool63_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0070 : BasePool := (.leaf ⟨((-4135, -476, -4132), (3740,
    -2975, -3400),
    (-1820, -5032, 2401)), 3, 6, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0071 : BasePool := (.leaf ⟨((4903, 2404, -2140), (3196,
    -4097, 2720), (-380,
    -3440, -4735)), 2, 1, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0072 : BasePool := (.node gPool2p63_pool63_part_0070
    gPool2p63_pool63_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0073 : BasePool := (.leaf ⟨((-799, 5768, 700), (4760,
    1055,
    -3260),
    (-3332, 124, -4825)), 2, 1, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0074 : BasePool := (.leaf ⟨((217, 2380, -5356), (1580,
    -5185, -2240),
    (-5644, -1360, -833)), 2, 3, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0075 : BasePool := (.node gPool2p63_pool63_part_0073
    gPool2p63_pool63_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0076 : BasePool := (.node gPool2p63_pool63_part_0072
    gPool2p63_pool63_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0077 : BasePool := (.node gPool2p63_pool63_part_0069
    gPool2p63_pool63_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0078 : BasePool := (.leaf ⟨((479, -4372, 3880),
    (5780, 935, 340), (-872, 3796, 4385)), 2, 4, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0079 : BasePool := (.leaf ⟨((-5273, -964, 2380), (2564,
    -2273, 4760), (140, 5320, 2465)), 3, 1, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0080 : BasePool := (.node gPool2p63_pool63_part_0078
    gPool2p63_pool63_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0081 : BasePool := (.leaf ⟨((2023, -3820, 3964), (2380,
    4415, 3040), (-4964, 560, 3073)), 3, 2, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0082 : BasePool := (.leaf ⟨((4631, -2480, -2608), (-2992,
    -5015,
    -544), (-2000, 1760, -5225)), 3, 3, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0083 : BasePool := (.node gPool2p63_pool63_part_0081
    gPool2p63_pool63_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0084 : BasePool := (.node gPool2p63_pool63_part_0080
    gPool2p63_pool63_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0085 : BasePool := (.leaf ⟨((-2713, 3484, -3860),
    (-4316, -3937, -520), (-2900, 2600, 4385)), 4, 4, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0086 : BasePool := (.leaf ⟨((-1535, -3460, -4480),
    (1820, -4697, 3004), (-5360, -604, 2303)), 4, 5, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0087 : BasePool := (.node gPool2p63_pool63_part_0085
    gPool2p63_pool63_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0088 : BasePool := (.leaf ⟨((-863, 4760, 3316),
    (3080, -2465, 4340), (4916, 2380, -2137)), 3, 2, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0089 : BasePool := (.leaf ⟨((-2585, -5260, 220), (-2356,
    1375, 5192), (-4708, 2200, -2719)), 3, 2, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0090 : BasePool := (.node gPool2p63_pool63_part_0088
    gPool2p63_pool63_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0091 : BasePool := (.node gPool2p63_pool63_part_0087
    gPool2p63_pool63_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0092 : BasePool := (.node gPool2p63_pool63_part_0084
    gPool2p63_pool63_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0093 : BasePool := (.node gPool2p63_pool63_part_0077
    gPool2p63_pool63_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0094 : BasePool := (.leaf ⟨((665, 4060, -4180), (-4604,
    2945, 2128), (3572, 3040, 3521)), 3, 2, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0095 : BasePool := (.leaf ⟨((1255,
    1460, 5540), (-1228, -5471, 1720), (5596, -1528, -865)), 4, 4, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0096 : BasePool := (.node gPool2p63_pool63_part_0094
    gPool2p63_pool63_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0097 : BasePool := (.leaf ⟨((-5215, 1240, 2380), (1496,
    -2975, 4828), (2228, 4900, 2329)), 4, 2, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0098 : BasePool := (.leaf ⟨((-665,
    -740, -5780), (4964, 2975, -952), (3052, -5000, 289)), 1, 3, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0099 : BasePool := (.node gPool2p63_pool63_part_0097
    gPool2p63_pool63_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0100 : BasePool := (.node gPool2p63_pool63_part_0096
    gPool2p63_pool63_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0101 : BasePool := (.leaf ⟨((2215, 4540, 2980), (-796,
    3455,
    -4672), (-5372, 1360, 1921)), 1, 3, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0102 : BasePool := (.leaf ⟨((1225,
    2368, 5224), (3200, 4151, -2632), (-4760, 3400, -425)), 1, 5, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0103 : BasePool := (.node gPool2p63_pool63_part_0101
    gPool2p63_pool63_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0104 : BasePool := (.leaf ⟨((935,
    4940, 3020), (340, 3007, -5024), (-5780, 976, 193)), 1, 5, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0105 : BasePool := (.leaf ⟨((-4505, 3748,
    -236), (3740, 4511, 248), (340, 40, -5855)), 1, 5, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0106 : BasePool := (.node gPool2p63_pool63_part_0104
    gPool2p63_pool63_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0107 : BasePool := (.node gPool2p63_pool63_part_0103
    gPool2p63_pool63_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0108 : BasePool := (.node gPool2p63_pool63_part_0100
    gPool2p63_pool63_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0109 : BasePool := (.leaf ⟨((-3905, -2156, 3808), (-4340,
    1255, -3740), (560, -5308, -2431)), 1, 6, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0110 : BasePool := (.leaf ⟨((-5855, -248, -236), (-40,
    4511,
    -3748), (340, -3740, -4505)), 1, 6, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0111 : BasePool := (.node gPool2p63_pool63_part_0109
    gPool2p63_pool63_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0112 : BasePool := (.leaf ⟨((-2135, -5000, 2200), (5320,
    -1367, 2056), (-1240, 2744, 5033)), 1, 6, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0113 : BasePool := (.leaf ⟨((-4417, -2956, -2480), (2156,
    -5017, 2140), (-3200, 700, 4865)), 2, 1, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0114 : BasePool := (.node gPool2p63_pool63_part_0112
    gPool2p63_pool63_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0115 : BasePool := (.node gPool2p63_pool63_part_0111
    gPool2p63_pool63_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0116 : BasePool := (.leaf ⟨((-3713, 16, -4540), (4384,
    1537,
    -3580), (1180, -5660, -985)), 2, 1, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0117 : BasePool := (.leaf ⟨((4063, 3400, 2516), (-3880,
    4385, 340), (-1684, -1900, 5287)), 2, 3, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0118 : BasePool := (.node gPool2p63_pool63_part_0116
    gPool2p63_pool63_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0119 : BasePool := (.leaf ⟨((-5225, 2656, -208), (-1760,
    -3785, -4120), (-2000, -3608, 4169)), 2, 6, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0120 : BasePool := (.leaf ⟨((5303, -2504, 80), (2104,
    4553,
    3040), (-1360, -2720, 5015)), 3, 4, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0121 : BasePool := (.node gPool2p63_pool63_part_0119
    gPool2p63_pool63_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0122 : BasePool := (.node gPool2p63_pool63_part_0118
    gPool2p63_pool63_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0123 : BasePool := (.node gPool2p63_pool63_part_0115
    gPool2p63_pool63_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0124 : BasePool := (.node gPool2p63_pool63_part_0108
    gPool2p63_pool63_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0125 : BasePool := (.node gPool2p63_pool63_part_0093
    gPool2p63_pool63_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0126 : BasePool := (.node gPool2p63_pool63_part_0062
    gPool2p63_pool63_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0127 : BasePool := (.leaf ⟨((4639, -952, -3460), (3400,
    2975, 3740),
    (1148, -4964, 2905)), 4, 4, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0128 : BasePool := (.leaf ⟨((-5185, -2720, 340), (2608,
    -5119, -1180), (844,
    -892, 5735)), 4, 4, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0129 : BasePool := (.node gPool2p63_pool63_part_0127
    gPool2p63_pool63_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0130 : BasePool := (.leaf ⟨((95, 5848, 436), (3560, 289,
    -4652), (-4660,
    340, -3545)), 4, 6, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0131 : BasePool := (.leaf ⟨((-2335, -1220, -5240),
    (-5380,
    487, 2284), (-40, 5716,
    -1313)), 4, 6, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0132 : BasePool := (.node gPool2p63_pool63_part_0130
    gPool2p63_pool63_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0133 : BasePool := (.node gPool2p63_pool63_part_0129
    gPool2p63_pool63_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0134 : BasePool := (.leaf ⟨((-4505, 3644, 908), (-3740,
    -4225, -1600),
    (-340, -1808, 5569)), 4, 6, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0135 : BasePool := (.leaf ⟨((-3041, -4988, 520), (3580,
    -2585, -3860), (3512,
    -1684, 4385)), 1, 1, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0136 : BasePool := (.node gPool2p63_pool63_part_0134
    gPool2p63_pool63_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0137 : BasePool := (.leaf ⟨((4063, 1684, 3880), (-2516,
    5287, 340), (-3400,
    -1900, 4385)), 1, 1, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0138 : BasePool := (.leaf ⟨((-3607, 4400, -1424), (-80,
    -1865, -5560), (-4624,
    -3400, 1207)), 2, 3, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0139 : BasePool := (.node gPool2p63_pool63_part_0137
    gPool2p63_pool63_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0140 : BasePool := (.node gPool2p63_pool63_part_0136
    gPool2p63_pool63_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0141 : BasePool := (.node gPool2p63_pool63_part_0133
    gPool2p63_pool63_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0142 : BasePool := (.leaf ⟨((-4375, 128, 3904), (3200,
    3479, 3472), (-2240, 4720, -2665)), 2, 5, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0143 : BasePool := (.leaf ⟨((2585, 5236, 548), (4340,
    -2465,
    3080), (2980, -952, -4961)), 3, 5, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0144 : BasePool := (.node gPool2p63_pool63_part_0142
    gPool2p63_pool63_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0145 : BasePool := (.leaf ⟨((3145, -616, 4912), (4760,
    1975,
    -2800), (-1360, 5488, 1559)), 3, 5, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0146 : BasePool := (.leaf ⟨((5537, 1240, 1484), (1720,
    -5215,
    -2060), (884, 2380, -5287)), 3, 3, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0147 : BasePool := (.node gPool2p63_pool63_part_0145
    gPool2p63_pool63_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0148 : BasePool := (.node gPool2p63_pool63_part_0144
    gPool2p63_pool63_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0149 : BasePool := (.leaf ⟨((3455, -3812, 2816),
    (3260, 4441, 2012), (-3440, 380, 4735)), 3, 6, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0150 : BasePool := (.leaf ⟨((4415, 3136, -2252), (560,
    -3905, -4340), (-3820, 3052, -3239)), 4, 5, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0151 : BasePool := (.node gPool2p63_pool63_part_0149
    gPool2p63_pool63_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0152 : BasePool := (.leaf ⟨((1151, -5380, 2032),
    (4132, 2215, 3524), (-4000, 740, 4225)), 2, 3, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0153 : BasePool := (.leaf ⟨((-1055, 4568, 3524), (4840,
    -1249, 3068), (3140, 3460, -3545)), 4, 5, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0154 : BasePool := (.node gPool2p63_pool63_part_0152
    gPool2p63_pool63_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0155 : BasePool := (.node gPool2p63_pool63_part_0151
    gPool2p63_pool63_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0156 : BasePool := (.node gPool2p63_pool63_part_0148
    gPool2p63_pool63_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0157 : BasePool := (.node gPool2p63_pool63_part_0141
    gPool2p63_pool63_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0158 : BasePool := (.leaf ⟨((-5017, -2956, -700), (-2156,
    4417, -3200), (2140, -2480, -4865)), 1, 1, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0159 : BasePool := (.leaf ⟨((4511, 248, 3740), (-40,
    5855,
    -340), (-3748, 236, 4505)), 1, 1, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0160 : BasePool := (.node gPool2p63_pool63_part_0158
    gPool2p63_pool63_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0161 : BasePool := (.leaf ⟨((-5407, -1276, 1880), (1724,
    857, 5540), (-1480, 5660, -415)), 1, 1, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0162 : BasePool := (.leaf ⟨((-1921, 5380, 1328), (-4828,
    -935, -3196), (-2720, -2140, 4735)), 3, 3, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0163 : BasePool := (.node gPool2p63_pool63_part_0161
    gPool2p63_pool63_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0164 : BasePool := (.node gPool2p63_pool63_part_0160
    gPool2p63_pool63_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0165 : BasePool := (.leaf ⟨((1831, -4708, 2980), (-5500,
    -1025, 1760), (-892, -3344, -4735)), 3, 4, 10,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0166 : BasePool := (.leaf ⟨((1375, -808, 5644), (2200,
    -5281, -1292), (5260, 2420, -935)), 3, 6, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0167 : BasePool := (.node gPool2p63_pool63_part_0165
    gPool2p63_pool63_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0168 : BasePool := (.leaf ⟨((2623, -2800, 4436), (320,
    -4865, -3260), (5236, 1700, -2023)), 4, 3, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0169 : BasePool := (.leaf ⟨((3097, -1900, 4604), (3820,
    4385, -760), (-3196, 3400, 3553)), 4, 3, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0170 : BasePool := (.node gPool2p63_pool63_part_0168
    gPool2p63_pool63_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0171 : BasePool := (.node gPool2p63_pool63_part_0167
    gPool2p63_pool63_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0172 : BasePool := (.node gPool2p63_pool63_part_0164
    gPool2p63_pool63_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0173 : BasePool := (.leaf ⟨((-5065, -2720, -1160), (2720,
    -3383, -3944), (1160, -3944,
    4183)), 4, 5, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0174 : BasePool := (.leaf ⟨((3895, 4328, 704), (-3560,
    3671,
    -2872), (-2560, 1480, 5065)),
    4, 5, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0175 : BasePool := (.node gPool2p63_pool63_part_0173
    gPool2p63_pool63_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0176 : BasePool := (.leaf ⟨((2945, 3824, 3332), (-3040,
    4415, -2380), (-4060, -532, 4199)),
    1, 5, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0177 : BasePool := (.leaf ⟨((-5065, 704, -2872), (2560,
    3895, -3560), (1480, -4328, -3671)), 1, 6,
    15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0178 : BasePool := (.node gPool2p63_pool63_part_0176
    gPool2p63_pool63_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0179 : BasePool := (.node gPool2p63_pool63_part_0175
    gPool2p63_pool63_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0180 : BasePool := (.leaf ⟨((2023, 3964, -3820), (4964,
    -3073, -560), (-2380, -3040,
    -4415)), 2, 1, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0181 : BasePool := (.leaf ⟨((-3455, -3440, 3260), (-2816,
    4735, 2012), (-3812, -380,
    -4441)), 2, 2, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0182 : BasePool := (.node gPool2p63_pool63_part_0180
    gPool2p63_pool63_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0183 : BasePool := (.leaf ⟨((-4697, 1820, 3004), (-3460,
    -1535, -4480), (-604,
    -5360, 2303)), 3, 2, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0184 : BasePool := (.leaf ⟨((-3553, -1496, -4420), (4504,
    353, -3740), (1220, -5660,
    935)), 3, 4, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0185 : BasePool := (.node gPool2p63_pool63_part_0183
    gPool2p63_pool63_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0186 : BasePool := (.node gPool2p63_pool63_part_0182
    gPool2p63_pool63_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0187 : BasePool := (.node gPool2p63_pool63_part_0179
    gPool2p63_pool63_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0188 : BasePool := (.node gPool2p63_pool63_part_0172
    gPool2p63_pool63_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0189 : BasePool := (.node gPool2p63_pool63_part_0157
    gPool2p63_pool63_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0190 : BasePool := (.leaf ⟨((4169, 4120, 208), (3608,
    -3785, 2656), (2000, -1760, -5225)), 4, 3, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0191 : BasePool := (.leaf ⟨((-833, -3856, 4340), (544,
    -4417,
    -3820), (5780, -140, 985)), 4, 4, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0192 : BasePool := (.node gPool2p63_pool63_part_0190
    gPool2p63_pool63_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0193 : BasePool := (.leaf ⟨((95, 5864, 52), (3160, -95,
    4940),
    (4940, -52, -3161)), 2, 5, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0194 : BasePool := (.leaf ⟨((4063, -340, -4216), (3820,
    -2215, 3860), (-1816,
    -5420, -1313)), 4, 2, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0195 : BasePool := (.node gPool2p63_pool63_part_0193
    gPool2p63_pool63_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0196 : BasePool := (.node gPool2p63_pool63_part_0192
    gPool2p63_pool63_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0197 : BasePool := (.leaf ⟨((2975, 740, -5000), (4964,
    665,
    3052),
    (952, -5780, -289)), 2, 2, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0198 : BasePool := (.leaf ⟨((-535, -2896, 5072), (-1360,
    5015, 2720), (-5680,
    -928, -1129)), 1, 5, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0199 : BasePool := (.node gPool2p63_pool63_part_0197
    gPool2p63_pool63_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0200 : BasePool := (.leaf ⟨((-5785, -220, -940), (740,
    2657,
    -5176), (620,
    -5224, -2593)), 1, 6, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0201 : BasePool := (.leaf ⟨((3127, 4960, -136), (4000,
    -2615, -3400), (-2936, 1720,
    -4777)), 2, 3, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0202 : BasePool := (.node gPool2p63_pool63_part_0200
    gPool2p63_pool63_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0203 : BasePool := (.node gPool2p63_pool63_part_0199
    gPool2p63_pool63_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0204 : BasePool := (.node gPool2p63_pool63_part_0196
    gPool2p63_pool63_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0205 : BasePool := (.leaf ⟨((-665, -4180, -4060), (5420,
    1057,
    -1976), (2140, -3976, 3743)), 4, 6, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0206 : BasePool := (.leaf ⟨((1865, -5560, 80), (5176,
    1705,
    -2168),
    (2032, 760, 5449)), 1, 3, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0207 : BasePool := (.node gPool2p63_pool63_part_0205
    gPool2p63_pool63_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0208 : BasePool := (.leaf ⟨((-2791, 5012, -1220), (-4660,
    -1855,
    3040), (2212, 2416, 4865)), 2, 1, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0209 : BasePool := (.leaf ⟨((857, 5660, -1276), (5540,
    -415,
    1880),
    (1724, -1480, -5407)), 1, 3, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0210 : BasePool := (.node gPool2p63_pool63_part_0208
    gPool2p63_pool63_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0211 : BasePool := (.node gPool2p63_pool63_part_0207
    gPool2p63_pool63_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0212 : BasePool := (.leaf ⟨((-3479, 4720, -128), (-3472,
    -2665, -3904), (-3200, -2240, 4375)), 1, 3, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0213 : BasePool := (.leaf ⟨((2215, 2980, 4540), (-5372,
    1921,
    1360), (-796, -4672, 3455)), 1, 4, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0214 : BasePool := (.node gPool2p63_pool63_part_0212
    gPool2p63_pool63_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0215 : BasePool := (.leaf ⟨((1825, -4664, 3052), (-4760,
    -2975, -1700), (2900, -1948, -4711)), 1, 6, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0216 : BasePool := (.leaf ⟨((1535, -4672, 3196), (80,
    3329,
    4828), (-5660, -1220, 935)), 2, 6, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0217 : BasePool := (.node gPool2p63_pool63_part_0215
    gPool2p63_pool63_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0218 : BasePool := (.node gPool2p63_pool63_part_0214
    gPool2p63_pool63_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0219 : BasePool := (.node gPool2p63_pool63_part_0211
    gPool2p63_pool63_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0220 : BasePool := (.node gPool2p63_pool63_part_0204
    gPool2p63_pool63_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0221 : BasePool := (.leaf ⟨((-5633,
    -1540, 544), (740, -665, 5780), (-1456, 5620, 833)), 3, 3, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0222 : BasePool := (.leaf ⟨((2497, -5296,
    340), (-704, -703, -5780), (5260, 2420, -935)), 3, 4, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0223 : BasePool := (.node gPool2p63_pool63_part_0221
    gPool2p63_pool63_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0224 : BasePool := (.leaf ⟨((5479, 1580,
    -1372), (1972, -5185, 1904), (-700, -2240, -5375)), 4, 3, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0225 : BasePool := (.leaf ⟨((-1409, -388,
    -5680), (5540, 1255, -1460), (1312, -5716, 65)), 4, 4, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0226 : BasePool := (.node gPool2p63_pool63_part_0224
    gPool2p63_pool63_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0227 : BasePool := (.node gPool2p63_pool63_part_0223
    gPool2p63_pool63_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0228 : BasePool := (.leaf ⟨((5537,
    -1240, 1484), (-1720, -5215, 2060), (884, -2380, -5287)), 1, 3, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0229 : BasePool := (.leaf ⟨((-4609,
    -3460, -1088), (-2788, 4505, -2516), (2320, -1460, -5185)), 2, 3, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0230 : BasePool := (.node gPool2p63_pool63_part_0228
    gPool2p63_pool63_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0231 : BasePool := (.leaf ⟨((4825, 3260, -700), (124,
    1055,
    5768), (3332, -4760, 799)), 4, 3, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0232 : BasePool := (.leaf ⟨((4735,
    -3196, 1328), (-2140, -935, 5380), (-2720, -4828, -1921)), 4, 6, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0233 : BasePool := (.node gPool2p63_pool63_part_0231
    gPool2p63_pool63_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0234 : BasePool := (.node gPool2p63_pool63_part_0230
    gPool2p63_pool63_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0235 : BasePool := (.node gPool2p63_pool63_part_0227
    gPool2p63_pool63_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0236 : BasePool := (.leaf ⟨((863, 5684, 1160), (5684,
    -1063,
    980), (1160, 980, -5665)), 1, 1, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0237 : BasePool := (.leaf ⟨((2623, 2800, -4436), (-320,
    -4865, -3260), (-5236, 1700, -2023)), 1, 2, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0238 : BasePool := (.node gPool2p63_pool63_part_0236
    gPool2p63_pool63_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0239 : BasePool := (.leaf ⟨((2359, 4312, 3200), (3880,
    -3785, 2240), (3712, 1216, -4375)), 2, 1, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0240 : BasePool := (.leaf ⟨((-2663, -4700, -2284),
    (-4580,
    865, 3560), (-2516, 3400, -4063)), 2, 2, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0241 : BasePool := (.node gPool2p63_pool63_part_0239
    gPool2p63_pool63_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0242 : BasePool := (.node gPool2p63_pool63_part_0238
    gPool2p63_pool63_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0243 : BasePool := (.leaf ⟨((-2975, 3556, -3592), (3740,
    -1255, -4340), (-3400, -4492, -1631)), 2,
    5, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0244 : BasePool := (.leaf ⟨((-5351, -2068, -1220), (1900,
    -1825, -5240), (1468, -5176, 2335)), 3, 1,
    9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0245 : BasePool := (.node gPool2p63_pool63_part_0243
    gPool2p63_pool63_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0246 : BasePool := (.leaf ⟨((3295, 3608, -3244), (-4840,
    2719, -1892), (340, 3740, 4505)), 4, 6,
    10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0247 : BasePool := (.leaf ⟨((-1921, 5372, -1360), (-2980,
    -2215, -4540), (-4672, -796, 3455)), 1, 1, 12,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0248 : BasePool := (.node gPool2p63_pool63_part_0246
    gPool2p63_pool63_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0249 : BasePool := (.node gPool2p63_pool63_part_0245
    gPool2p63_pool63_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0250 : BasePool := (.node gPool2p63_pool63_part_0242
    gPool2p63_pool63_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0251 : BasePool := (.node gPool2p63_pool63_part_0235
    gPool2p63_pool63_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0252 : BasePool := (.node gPool2p63_pool63_part_0220
    gPool2p63_pool63_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0253 : BasePool := (.node gPool2p63_pool63_part_0189
    gPool2p63_pool63_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0254 : BasePool := (.node gPool2p63_pool63_part_0126
    gPool2p63_pool63_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0255 : BasePool := (.leaf ⟨((-2905, 4964, 1148),
    (3740, 2975, -3400), (-3460, -952, -4639)), 1, 6, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0256 : BasePool := (.leaf ⟨((-425, -4184, 4088),
    (-4760, -2135, -2680), (3400, -3512, -3241)), 2, 5, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0257 : BasePool := (.node gPool2p63_pool63_part_0255
    gPool2p63_pool63_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0258 : BasePool := (.leaf ⟨((4777, -1480,
    3064), (-3400, -1865, 4400), (-136, -5360, -2377)), 3, 3, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0259 : BasePool := (.leaf ⟨((1375, 2888,
    -4916), (-5000, 3041, 388), (2740, 4100, 3175)), 3, 5, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0260 : BasePool := (.node gPool2p63_pool63_part_0258
    gPool2p63_pool63_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0261 : BasePool := (.node gPool2p63_pool63_part_0257
    gPool2p63_pool63_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0262 : BasePool := (.leaf ⟨((-4865, 3040, -1220), (2416,
    1855, -5012), (-2212, -4660, -2791)), 1, 2, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0263 : BasePool := (.leaf ⟨((3175, -3260, 3700), (-4924,
    -2335, 2168), (268, -4280, -4001)), 1, 2, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0264 : BasePool := (.node gPool2p63_pool63_part_0262
    gPool2p63_pool63_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0265 : BasePool := (.leaf ⟨((2713, -2900, -4316), (3860,
    4385, -520), (3484, -2600, 3937)), 1, 2, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0266 : BasePool := (.leaf ⟨((1225, 5224, 2368), (4760,
    425,
    -3400), (-3200, 2632, -4151)), 1, 6, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0267 : BasePool := (.node gPool2p63_pool63_part_0265
    gPool2p63_pool63_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0268 : BasePool := (.node gPool2p63_pool63_part_0264
    gPool2p63_pool63_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0269 : BasePool := (.node gPool2p63_pool63_part_0261
    gPool2p63_pool63_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0270 : BasePool := (.leaf ⟨((3161, -52, -4940), (-4940,
    -95,
    -3160), (-52, 5864, -95)), 2, 1, 11,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0271 : BasePool := (.leaf ⟨((-487, -5380, 2284), (-1220,
    2335, 5240), (-5716, -40, -1313)), 2, 2, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0272 : BasePool := (.node gPool2p63_pool63_part_0270
    gPool2p63_pool63_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0273 : BasePool := (.leaf ⟨((-3127, -4736, -1480), (4736,
    -2327, -2560), (1480, -2560, 5065)), 3, 1, 16,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0274 : BasePool := (.leaf ⟨((3047, 2740, 4196), (3860,
    -4415, 80), (3196, 2720, -4097)), 3, 2, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0275 : BasePool := (.node gPool2p63_pool63_part_0273
    gPool2p63_pool63_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0276 : BasePool := (.node gPool2p63_pool63_part_0272
    gPool2p63_pool63_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0277 : BasePool := (.leaf ⟨((5023, -2980, -536), (740,
    2215,
    -5380), (2936, 4540, 2273)), 3, 2, 9,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0278 : BasePool := (.leaf ⟨((-385, -5600, 1700), (5840,
    -257, 476), (-380, 1724, 5593)), 3, 6, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0279 : BasePool := (.node gPool2p63_pool63_part_0277
    gPool2p63_pool63_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0280 : BasePool := (.leaf ⟨((-1631, -5620, 392), (908,
    -665,
    -5756), (5560, -1540, 1055)), 4, 2, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0281 : BasePool := (.leaf ⟨((-5017, 2956, 700), (2156,
    4417,
    -3200), (-2140, -2480, -4865)), 4, 4, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0282 : BasePool := (.node gPool2p63_pool63_part_0280
    gPool2p63_pool63_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0283 : BasePool := (.node gPool2p63_pool63_part_0279
    gPool2p63_pool63_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0284 : BasePool := (.node gPool2p63_pool63_part_0276
    gPool2p63_pool63_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0285 : BasePool := (.node gPool2p63_pool63_part_0269
    gPool2p63_pool63_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0286 : BasePool := (.leaf ⟨((-3239, 2252, 4340), (3820,
    4415, 560), (-3052, 3136,
    -3905)), 4, 4, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0287 : BasePool := (.leaf ⟨((-1865, -5560, 80), (-3400,
    1207, 4624), (-4400, 1424,
    -3607)), 4, 6, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0288 : BasePool := (.node gPool2p63_pool63_part_0286
    gPool2p63_pool63_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0289 : BasePool := (.leaf ⟨((-257, -476, 5840), (1724,
    -5593, -380), (5600, 1700,
    385)), 2, 1, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0290 : BasePool := (.leaf ⟨((3967, -3356, -2720), (-3644,
    -4583, 340), (-2320, 1460,
    -5185)), 1, 4, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0291 : BasePool := (.node gPool2p63_pool63_part_0289
    gPool2p63_pool63_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0292 : BasePool := (.node gPool2p63_pool63_part_0288
    gPool2p63_pool63_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0293 : BasePool := (.leaf ⟨((-1985, -5420, 1040), (2060,
    -1753, -5204),
    (5120, -1396, 2497)), 2, 5, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0294 : BasePool := (.leaf ⟨((-4279, -3728, 1480), (-2320,
    535, -5360), (3272,
    -4496, -1865)), 4, 4, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0295 : BasePool := (.node gPool2p63_pool63_part_0293
    gPool2p63_pool63_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0296 : BasePool := (.leaf ⟨((-425, -5800, -760), (-5848,
    439, -80), (136,
    752, -5815)), 4, 4, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0297 : BasePool := (.leaf ⟨((-3713, 4540, 16), (1180,
    985,
    -5660), (-4384, -3580,
    -1537)), 1, 2, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0298 : BasePool := (.node gPool2p63_pool63_part_0296
    gPool2p63_pool63_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0299 : BasePool := (.node gPool2p63_pool63_part_0295
    gPool2p63_pool63_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0300 : BasePool := (.node gPool2p63_pool63_part_0292
    gPool2p63_pool63_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0301 : BasePool := (.leaf ⟨((3647, -940, 4496), (-4340,
    -2585,
    2980), (1504, -5180, -2303)), 1, 2, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0302 : BasePool := (.leaf ⟨((5665, 88, 1516), (-1480,
    -991,
    5588),
    (340, -5780, -935)), 1, 6, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0303 : BasePool := (.node gPool2p63_pool63_part_0301
    gPool2p63_pool63_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0304 : BasePool := (.leaf ⟨((89, -1900, 5548), (5548,
    1825,
    536),
    (-1900, 5240, 1825)), 2, 3, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0305 : BasePool := (.leaf ⟨((-1207, -5680, -824), (-1360,
    -535, 5680),
    (-5576, 1360, -1207)), 2, 3, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0306 : BasePool := (.node gPool2p63_pool63_part_0304
    gPool2p63_pool63_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0307 : BasePool := (.node gPool2p63_pool63_part_0303
    gPool2p63_pool63_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0308 : BasePool := (.leaf ⟨((-457, 5824, -520), (-5824,
    -407, 560), (520, 560, 5815)), 3, 1, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0309 : BasePool := (.leaf ⟨((4097, -2720, -3196), (-80,
    4415, -3860),
    (4196, 2740, 3047)), 3, 3, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0310 : BasePool := (.node gPool2p63_pool63_part_0308
    gPool2p63_pool63_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0311 : BasePool := (.leaf ⟨((-665, -5068, -2876), (5420,
    -1601,
    1568), (-2140, -2480, 4865)), 3, 6, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0312 : BasePool := (.leaf ⟨((-3329, 1220, -4672), (4828,
    935,
    -3196), (80, -5660, -1535)), 4, 2, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0313 : BasePool := (.node gPool2p63_pool63_part_0311
    gPool2p63_pool63_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0314 : BasePool := (.node gPool2p63_pool63_part_0310
    gPool2p63_pool63_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0315 : BasePool := (.node gPool2p63_pool63_part_0307
    gPool2p63_pool63_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0316 : BasePool := (.node gPool2p63_pool63_part_0300
    gPool2p63_pool63_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0317 : BasePool := (.node gPool2p63_pool63_part_0285
    gPool2p63_pool63_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0318 : BasePool := (.leaf ⟨((3329, -80, 4828), (4672,
    1535,
    -3196), (-1220, 5660, 935)), 4, 3, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0319 : BasePool := (.leaf ⟨((-5351,
    2068, -1220), (-1900, -1825, 5240), (1468, 5176, 2335)), 1, 4, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0320 : BasePool := (.node gPool2p63_pool63_part_0318
    gPool2p63_pool63_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0321 : BasePool := (.leaf ⟨((-4225, -2992, 2756), (-1600,
    -2431, -5092), (3740, -4420, 935)), 1, 6, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0322 : BasePool := (.leaf ⟨((-2537, -4016, -3440),
    (-2384,
    -2537, 4720), (-4720, 3440, -535)), 1, 1, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0323 : BasePool := (.node gPool2p63_pool63_part_0321
    gPool2p63_pool63_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0324 : BasePool := (.node gPool2p63_pool63_part_0320
    gPool2p63_pool63_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0325 : BasePool := (.leaf ⟨((935, 5780, -340), (5588,
    -991,
    -1480), (-1516, -88, -5665)), 1, 1, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0326 : BasePool := (.leaf ⟨((-5569, 908, -1600), (340,
    -4505, -3740), (-1808, -3644, 4225)), 1, 1, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0327 : BasePool := (.node gPool2p63_pool63_part_0325
    gPool2p63_pool63_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0328 : BasePool := (.leaf ⟨((473, -2740, -5164), (-340,
    -5185, 2720), (-5836, 80, -577)), 1, 3, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0329 : BasePool := (.leaf ⟨((-4583, -3356, -1460), (3644,
    -3967, -2320), (340, -2720, 5185)), 1, 4, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0330 : BasePool := (.node gPool2p63_pool63_part_0328
    gPool2p63_pool63_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0331 : BasePool := (.node gPool2p63_pool63_part_0327
    gPool2p63_pool63_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0332 : BasePool := (.node gPool2p63_pool63_part_0324
    gPool2p63_pool63_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0333 : BasePool := (.leaf ⟨((-385, 5840, 380), (-5600,
    -257,
    -1724), (-1700, -476, 5593)),
    1, 6, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0334 : BasePool := (.leaf ⟨((-257, 476, -5840), (-1724,
    -5593, -380), (-5600, 1700, 385)), 3, 4, 2,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0335 : BasePool := (.node gPool2p63_pool63_part_0333
    gPool2p63_pool63_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0336 : BasePool := (.leaf ⟨((1985, -5492, -544), (5420,
    1831, 1292), (-1040, -940, 5695)), 3, 6, 1,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0337 : BasePool := (.leaf ⟨((665, 3572, 4604), (-4180,
    3521,
    -2128), (-4060, -3040, 2945)), 1, 6, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0338 : BasePool := (.node gPool2p63_pool63_part_0336
    gPool2p63_pool63_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0339 : BasePool := (.node gPool2p63_pool63_part_0335
    gPool2p63_pool63_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0340 : BasePool := (.leaf ⟨((5085, -2922, 54), (2490,
    4275,
    -3150), (1530, 2754, 4947)), 0, 5, 11,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0341 : BasePool := (.leaf ⟨((-217, -5644, 1580), (5356,
    -833, -2240), (2380, 1360, 5185)), 1, 4, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0342 : BasePool := (.node gPool2p63_pool63_part_0340
    gPool2p63_pool63_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0343 : BasePool := (.leaf ⟨((-737, -5380, -2216), (4420,
    935, -3740), (3784, -2140, 3937)), 3, 2, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0344 : BasePool := (.leaf ⟨((-385, 4444, -3808), (3460,
    -2905, -3740), (-4720, -2492, -2431)), 3, 5, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0345 : BasePool := (.node gPool2p63_pool63_part_0343
    gPool2p63_pool63_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0346 : BasePool := (.node gPool2p63_pool63_part_0342
    gPool2p63_pool63_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0347 : BasePool := (.node gPool2p63_pool63_part_0339
    gPool2p63_pool63_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0348 : BasePool := (.node gPool2p63_pool63_part_0332
    gPool2p63_pool63_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0349 : BasePool := (.leaf ⟨((-1865, -1480, -5360),
    (-3400,
    4777, -136), (4400, 3064,
    -2377)), 3, 6, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0350 : BasePool := (.leaf ⟨((-2791, 5012, 1220), (-4660,
    -1855, -3040), (-2212, -2416,
    4865)), 1, 1, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0351 : BasePool := (.node gPool2p63_pool63_part_0349
    gPool2p63_pool63_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0352 : BasePool := (.leaf ⟨((2327, 1664, 5120), (-1664,
    5527, -1040), (-5120,
    -1040, 2665)), 1, 4, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0353 : BasePool := (.leaf ⟨((-865, -5464, -1948), (-3560,
    -1055, 4540), (-4580,
    1852, -3161)), 1, 6, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0354 : BasePool := (.node gPool2p63_pool63_part_0352
    gPool2p63_pool63_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0355 : BasePool := (.node gPool2p63_pool63_part_0351
    gPool2p63_pool63_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0356 : BasePool := (.leaf ⟨((4681, 3440, 808), (2992,
    -3145,
    -3944),
    (-1880, 3560, -4265)), 3, 2, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0357 : BasePool := (.leaf ⟨((-3553, -1220, -4504),
    (-4420,
    -935, 3740),
    (-1496, 5660, -353)), 3, 2, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0358 : BasePool := (.node gPool2p63_pool63_part_0356
    gPool2p63_pool63_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0359 : BasePool := (.leaf ⟨((95, -4940, -3160), (5644,
    935,
    -1292),
    (1592, -3020, 4769)), 3, 3, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0360 : BasePool := (.leaf ⟨((89, 5548, -1900), (1900,
    -1825,
    -5240), (-5548,
    -536, -1825)), 3, 4, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0361 : BasePool := (.node gPool2p63_pool63_part_0359
    gPool2p63_pool63_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0362 : BasePool := (.node gPool2p63_pool63_part_0358
    gPool2p63_pool63_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0363 : BasePool := (.node gPool2p63_pool63_part_0355
    gPool2p63_pool63_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0364 : BasePool := (.leaf ⟨((-3241, -3512, 3400), (2680,
    2135, 4760), (-4088, 4184, 425)), 4, 4, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0365 : BasePool := (.leaf ⟨((1831, -4708, -2980), (-5500,
    -1025,
    -1760), (892, 3344, -4735)), 4, 4, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0366 : BasePool := (.node gPool2p63_pool63_part_0364
    gPool2p63_pool63_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0367 : BasePool := (.leaf ⟨((-1207, -3824, -4280),
    (-4624,
    -1943, 3040), (-3400, 4000, -2615)), 4, 4, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0368 : BasePool := (.leaf ⟨((-2249, 5120, -1768), (-2432,
    -2665, -4624), (-4840, -1040, 3145)), 4, 3, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0369 : BasePool := (.node gPool2p63_pool63_part_0367
    gPool2p63_pool63_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0370 : BasePool := (.node gPool2p63_pool63_part_0366
    gPool2p63_pool63_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0371 : BasePool := (.leaf ⟨((1129, 5600,
    1328), (-5728, 1225, -296), (-560, -1240, 5705)), 4, 3, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0372 : BasePool := (.leaf ⟨((-385, 380, 5840),
    (-1700, 5593, -476), (-5600, -1724, -257)), 1, 5, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0373 : BasePool := (.node gPool2p63_pool63_part_0371
    gPool2p63_pool63_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0374 : BasePool := (.leaf ⟨((-479, 872, 5780),
    (3880, 4385, -340), (-4372, 3796, -935)), 4, 4, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0375 : BasePool := (.leaf ⟨((65, -2860, 5120), (5044,
    -2585, -1508), (2992, 4420, 2431)), 1, 2, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0376 : BasePool := (.node gPool2p63_pool63_part_0374
    gPool2p63_pool63_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0377 : BasePool := (.node gPool2p63_pool63_part_0373
    gPool2p63_pool63_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0378 : BasePool := (.node gPool2p63_pool63_part_0370
    gPool2p63_pool63_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0379 : BasePool := (.node gPool2p63_pool63_part_0363
    gPool2p63_pool63_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0380 : BasePool := (.node gPool2p63_pool63_part_0348
    gPool2p63_pool63_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0381 : BasePool := (.node gPool2p63_pool63_part_0317
    gPool2p63_pool63_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0382 : BasePool := (.leaf ⟨((-1535, -3332, 4576), (-1820,
    -4199, -3668), (5360, -2380, 65)), 1, 6, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0383 : BasePool := (.leaf ⟨((-385, -4720, 3460), (3808,
    2431, 3740), (-4444, 2492, 2905)), 2, 4, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0384 : BasePool := (.node gPool2p63_pool63_part_0382
    gPool2p63_pool63_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0385 : BasePool := (.leaf ⟨((2615, 4280, 3040), (-3400,
    -1207, 4624), (4000, -3824, 1943)), 2, 5, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0386 : BasePool := (.leaf ⟨((935, 2140, -5380), (3196,
    -4735, -1328), (-4828, -2720, -1921)), 3, 3, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0387 : BasePool := (.node gPool2p63_pool63_part_0385
    gPool2p63_pool63_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0388 : BasePool := (.node gPool2p63_pool63_part_0384
    gPool2p63_pool63_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0389 : BasePool := (.leaf ⟨((-935, 2140, -5380), (-3740,
    3937, 2216), (4420, 3784, 737)), 2, 5, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0390 : BasePool := (.leaf ⟨((-5209, -2212, -1540), (1820,
    -415, -5560), (1988, -5416, 1055)), 1, 1, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0391 : BasePool := (.node gPool2p63_pool63_part_0389
    gPool2p63_pool63_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0392 : BasePool := (.leaf ⟨((1097, -4720, -3304), (4720,
    2665, -2240), (3304, -2240, 4297)), 1, 2, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0393 : BasePool := (.leaf ⟨((-2465, -140, 5320), (-5236,
    -985, -2452), (952, -5780, 289)), 1, 3, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0394 : BasePool := (.node gPool2p63_pool63_part_0392
    gPool2p63_pool63_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0395 : BasePool := (.node gPool2p63_pool63_part_0391
    gPool2p63_pool63_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0396 : BasePool := (.node gPool2p63_pool63_part_0388
    gPool2p63_pool63_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0397 : BasePool := (.leaf ⟨((1943, 5024, 2320), (1376,
    1943,
    -5360), (-5360, 2320, -535)),
    2, 1, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0398 : BasePool := (.leaf ⟨((1865, -3400, -4400), (-1480,
    -4777, 3064), (-5360, 136, -2377)), 2, 5,
    2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0399 : BasePool := (.node gPool2p63_pool63_part_0397
    gPool2p63_pool63_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0400 : BasePool := (.leaf ⟨((865, 1720, -5540), (-1528,
    5471, 1460), (5596, 1228, 1255)), 1, 1,
    16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0401 : BasePool := (.leaf ⟨((-1447, -3196, -4700), (3196,
    3553, -3400), (4700, -3400, 865)), 2, 1, 3,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0402 : BasePool := (.node gPool2p63_pool63_part_0400
    gPool2p63_pool63_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0403 : BasePool := (.node gPool2p63_pool63_part_0399
    gPool2p63_pool63_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0404 : BasePool := (.leaf ⟨((4009, 88, 4280), (-3160,
    -3895,
    3040), (2888, -4384, -2615)),
    2, 4, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0405 : BasePool := (.leaf ⟨((1727, -4064, 3860), (-1936,
    -4223, -3580), (5260, -220, -2585)), 3, 1,
    7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0406 : BasePool := (.node gPool2p63_pool63_part_0404
    gPool2p63_pool63_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0407 : BasePool := (.leaf ⟨((65, 4576, -3668), (-5360,
    1535,
    1820), (2380, 3332, 4199)), 4, 6,
    13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0408 : BasePool := (.leaf ⟨((-5785, -964, -52), (740,
    -4225,
    -4000), (620, -3952, 4289)), 1, 5, 14,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0409 : BasePool := (.node gPool2p63_pool63_part_0407
    gPool2p63_pool63_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0410 : BasePool := (.node gPool2p63_pool63_part_0406
    gPool2p63_pool63_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0411 : BasePool := (.node gPool2p63_pool63_part_0403
    gPool2p63_pool63_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0412 : BasePool := (.node gPool2p63_pool63_part_0396
    gPool2p63_pool63_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0413 : BasePool := (.leaf ⟨((-4225, 2756, -2992), (-3740,
    -935, 4420),
    (1600, 5092, 2431)), 1, 5, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0414 : BasePool := (.leaf ⟨((1825, -2900, 4760), (-3052,
    -4711, -1700), (4664,
    -1948, -2975)), 2, 1, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0415 : BasePool := (.node gPool2p63_pool63_part_0413
    gPool2p63_pool63_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0416 : BasePool := (.leaf ⟨((-3169, 4708, 1480), (-1180,
    985, -5660),
    (-4792, -3356, 415)), 4, 1, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0417 : BasePool := (.leaf ⟨((3745, -2728, 3596), (-1240,
    3871, 4228), (-4340,
    -3460, 1895)), 4, 5, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0418 : BasePool := (.node gPool2p63_pool63_part_0416
    gPool2p63_pool63_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0419 : BasePool := (.node gPool2p63_pool63_part_0415
    gPool2p63_pool63_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0420 : BasePool := (.leaf ⟨((833, -5620, -1456), (5780,
    665,
    740),
    (-544, -1540, 5633)), 1, 2, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0421 : BasePool := (.leaf ⟨((-193, -976, 5780), (-5024,
    3007, 340), (-3020,
    -4940, -935)), 1, 4, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0422 : BasePool := (.node gPool2p63_pool63_part_0420
    gPool2p63_pool63_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0423 : BasePool := (.leaf ⟨((4777, 1480, -3064), (3400,
    -1865, 4400), (136,
    -5360, -2377)), 2, 2, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0424 : BasePool := (.leaf ⟨((-1631, 3400, -4492), (3592,
    -2975, -3556), (-4340,
    -3740, -1255)), 2, 3, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0425 : BasePool := (.node gPool2p63_pool63_part_0423
    gPool2p63_pool63_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0426 : BasePool := (.node gPool2p63_pool63_part_0422
    gPool2p63_pool63_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0427 : BasePool := (.node gPool2p63_pool63_part_0419
    gPool2p63_pool63_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0428 : BasePool := (.leaf ⟨((-4993, -1276, 2800), (476,
    -5593, -1700), (3040, -1220, 4865)), 2, 4, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0429 : BasePool := (.leaf ⟨((4735, -3440, 380), (-2720,
    -4097,
    -3196), (2140, 2404, -4903)), 2, 5, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0430 : BasePool := (.node gPool2p63_pool63_part_0428
    gPool2p63_pool63_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0431 : BasePool := (.leaf ⟨((-665, 3052, 4964), (5780,
    -289,
    952), (740, 5000, -2975)), 2, 6, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0432 : BasePool := (.leaf ⟨((-2777, -1636, -4900), (3836,
    3073, -3200),
    (3460, -4720, -385)), 4, 1, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0433 : BasePool := (.node gPool2p63_pool63_part_0431
    gPool2p63_pool63_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0434 : BasePool := (.node gPool2p63_pool63_part_0430
    gPool2p63_pool63_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0435 : BasePool := (.leaf ⟨((641, 2788, -5120), (3140,
    -4505,
    -2060), (-4912, -2516, -1985)), 4, 1, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0436 : BasePool := (.leaf ⟨((3937, 1060, -4216), (-1180,
    5735, 340),
    (4184, 620, 4063)), 2, 3, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0437 : BasePool := (.node gPool2p63_pool63_part_0435
    gPool2p63_pool63_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0438 : BasePool := (.leaf ⟨((2023, 3964, 3820), (4964,
    -3073, 560),
    (2380, 3040, -4415)), 1, 1, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0439 : BasePool := (.leaf ⟨((-3913, 4016, 1720), (-2416,
    -3913, 3640),
    (3640, 1720, 4265)), 2, 1, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0440 : BasePool := (.node gPool2p63_pool63_part_0438
    gPool2p63_pool63_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0441 : BasePool := (.node gPool2p63_pool63_part_0437
    gPool2p63_pool63_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0442 : BasePool := (.node gPool2p63_pool63_part_0434
    gPool2p63_pool63_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0443 : BasePool := (.node gPool2p63_pool63_part_0427
    gPool2p63_pool63_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0444 : BasePool := (.node gPool2p63_pool63_part_0412
    gPool2p63_pool63_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0445 : BasePool := (.leaf ⟨((-2713,
    -3484, 3860), (4316, -3937, -520), (2900, 2600, 4385)), 1, 1, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0446 : BasePool := (.leaf ⟨((-5633, -740,
    1456), (1540, -665, 5620), (-544, 5780, 833)), 1, 2, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0447 : BasePool := (.node gPool2p63_pool63_part_0445
    gPool2p63_pool63_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0448 : BasePool := (.leaf ⟨((-3073, -3964,
    3040), (4964, -2023, 2380), (-560, 3820, 4415)), 2, 1, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0449 : BasePool := (.leaf ⟨((833, -1360, 5644),
    (-2240, 5185, 1580), (-5356, -2380, 217)), 2, 2, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0450 : BasePool := (.node gPool2p63_pool63_part_0448
    gPool2p63_pool63_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0451 : BasePool := (.node gPool2p63_pool63_part_0447
    gPool2p63_pool63_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0452 : BasePool := (.leaf ⟨((-479, 5780,
    -872), (4372, 935, 3796), (3880, -340, -4385)), 3, 2, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0453 : BasePool := (.leaf ⟨((737, 4420, -3784),
    (-5380, -935, -2140), (-2216, 3740, 3937)), 3, 2, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0454 : BasePool := (.node gPool2p63_pool63_part_0452
    gPool2p63_pool63_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0455 : BasePool := (.leaf ⟨((-2791, -5012,
    1220), (4660, -1855, 3040), (-2212, 2416, 4865)), 3, 4, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0456 : BasePool := (.leaf ⟨((2791, -1612,
    -4900), (4340, 3745, 1240), (2788, -4216, 2975)), 4, 1, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0457 : BasePool := (.node gPool2p63_pool63_part_0455
    gPool2p63_pool63_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0458 : BasePool := (.node gPool2p63_pool63_part_0454
    gPool2p63_pool63_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0459 : BasePool := (.node gPool2p63_pool63_part_0451
    gPool2p63_pool63_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0460 : BasePool := (.leaf ⟨((-3839, -4420, -352), (-548,
    935, -5764), (4400, -3740, -1025)), 4, 2, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0461 : BasePool := (.leaf ⟨((-4825, 2740, 1900), (1396,
    -1375, 5528), (3028, 5000, 479)), 4, 2, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0462 : BasePool := (.node gPool2p63_pool63_part_0460
    gPool2p63_pool63_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0463 : BasePool := (.leaf ⟨((289, 1880, -5548), (5848,
    -415,
    164), (-340, -5540, -1895)), 4, 2, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0464 : BasePool := (.leaf ⟨((1375,
    -4916, 2888), (2740, 3175, 4100), (-5000, 388, 3041)), 2, 6, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0465 : BasePool := (.node gPool2p63_pool63_part_0463
    gPool2p63_pool63_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0466 : BasePool := (.node gPool2p63_pool63_part_0462
    gPool2p63_pool63_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0467 : BasePool := (.leaf ⟨((89, 1900, 5548), (-5548,
    1825,
    -536), (-1900, -5240, 1825)), 4, 3, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0468 : BasePool := (.leaf ⟨((-5785,
    964, 52), (-740, -4225, -4000), (-620, -3952, 4289)), 4, 5, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0469 : BasePool := (.node gPool2p63_pool63_part_0467
    gPool2p63_pool63_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0470 : BasePool := (.leaf ⟨((3943,
    4340, 124), (-4340, 3935, 280), (124, -280, 5857)), 3, 2, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0471 : BasePool := (.leaf ⟨((-4199, 532, -4060),
    (-2380, 4415, 3040), (3332, 3824, -2945)), 2, 4, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0472 : BasePool := (.node gPool2p63_pool63_part_0470
    gPool2p63_pool63_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0473 : BasePool := (.node gPool2p63_pool63_part_0469
    gPool2p63_pool63_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0474 : BasePool := (.node gPool2p63_pool63_part_0466
    gPool2p63_pool63_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0475 : BasePool := (.node gPool2p63_pool63_part_0459
    gPool2p63_pool63_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0476 : BasePool := (.leaf ⟨((865, -1720, 5540), (1528,
    5471,
    1460), (-5596, 1228, 1255)), 4, 4, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0477 : BasePool := (.leaf ⟨((2273, 2936, 4540), (536,
    -5023,
    2980), (5380, -740, -2215)), 2, 4, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0478 : BasePool := (.node gPool2p63_pool63_part_0476
    gPool2p63_pool63_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0479 : BasePool := (.leaf ⟨((-3553, -760, 4604), (-3400,
    4385, -1900), (-3196, -3820, -3097)), 1, 3, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0480 : BasePool := (.leaf ⟨((-4327, 3836, 980), (3164,
    4223,
    -2560), (-2380, -1360, -5185)), 1, 4, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0481 : BasePool := (.node gPool2p63_pool63_part_0479
    gPool2p63_pool63_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0482 : BasePool := (.node gPool2p63_pool63_part_0478
    gPool2p63_pool63_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0483 : BasePool := (.leaf ⟨((2879, -620, 5072), (1228,
    5735,
    4), (-4960, 1060, 2945)), 3, 2, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0484 : BasePool := (.leaf ⟨((-415, 5560, 1820), (5416,
    1055,
    -1988), (-2212, 1540, -5209)), 3, 3, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0485 : BasePool := (.node gPool2p63_pool63_part_0483
    gPool2p63_pool63_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0486 : BasePool := (.leaf ⟨((2615, 3040, 4280), (4000,
    1943,
    -3824), (-3400, 4624, -1207)), 3, 6, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0487 : BasePool := (.leaf ⟨((-4385, -3560, -1580),
    (-2056,
    95, 5492), (-3308, 4660, -1319)), 1, 2, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0488 : BasePool := (.node gPool2p63_pool63_part_0486
    gPool2p63_pool63_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0489 : BasePool := (.node gPool2p63_pool63_part_0485
    gPool2p63_pool63_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0490 : BasePool := (.node gPool2p63_pool63_part_0482
    gPool2p63_pool63_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0491 : BasePool := (.leaf ⟨((-4903, 2900, -1396), (-1580,
    -4385, -3560), (-2804, -2600, 4447)), 1,
    3, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0492 : BasePool := (.leaf ⟨((1367, 3560, 4456), (-4120,
    3785, -1760), (-3944, -2720, 3383)), 2, 2,
    11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0493 : BasePool := (.node gPool2p63_pool63_part_0491
    gPool2p63_pool63_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0494 : BasePool := (.leaf ⟨((-3553, 1220, 4504), (4420,
    -935, 3740), (1496, 5660, -353)), 2, 3,
    17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0495 : BasePool := (.leaf ⟨((-3383, -1760, -4456),
    (-2720,
    -3785, 3560), (-3944, 4120, 1367)), 2, 3, 18,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0496 : BasePool := (.node gPool2p63_pool63_part_0494
    gPool2p63_pool63_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0497 : BasePool := (.node gPool2p63_pool63_part_0493
    gPool2p63_pool63_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0498 : BasePool := (.leaf ⟨((-385, 5500, 2000), (1700,
    2023,
    -5236), (-5600, 236, -1727)), 3,
    5, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0499 : BasePool := (.leaf ⟨((2023, 3820, 3964), (-2380,
    4415, -3040), (-4964, -560, 3073)), 1, 2, 17,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0500 : BasePool := (.node gPool2p63_pool63_part_0498
    gPool2p63_pool63_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0501 : BasePool := (.leaf ⟨((961, -3440, -4652), (4448,
    3455, -1636), (3700, -3260, 3175)), 1, 2, 7,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0502 : BasePool := (.leaf ⟨((-2335, 1220, 5240), (5380,
    487,
    2284), (40, 5716, -1313)), 1, 6, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0503 : BasePool := (.node gPool2p63_pool63_part_0501
    gPool2p63_pool63_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0504 : BasePool := (.node gPool2p63_pool63_part_0500
    gPool2p63_pool63_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0505 : BasePool := (.node gPool2p63_pool63_part_0497
    gPool2p63_pool63_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0506 : BasePool := (.node gPool2p63_pool63_part_0490
    gPool2p63_pool63_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0507 : BasePool := (.node gPool2p63_pool63_part_0475
    gPool2p63_pool63_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0508 : BasePool := (.node gPool2p63_pool63_part_0444
    gPool2p63_pool63_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0509 : BasePool := (.node gPool2p63_pool63_part_0381
    gPool2p63_pool63_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p63_pool63_part_0510 : BasePool := (.node gPool2p63_pool63_part_0254
    gPool2p63_pool63_part_0509)

/-- Generated certificate root. -/
noncomputable def pool63 : BasePool := gPool2p63_pool63_part_0510

theorem pool63_ok : poolValid 17 23 dirs17 dirs23 pool63 = true := by
  decide +kernel

end Sun273568.Quad.Geo2
