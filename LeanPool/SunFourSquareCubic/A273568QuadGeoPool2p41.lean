/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable2

/-! # Quad Geo Pool2p41 -/

@[expose] public section

namespace Sun273568.Quad.Geo2
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool41` for the quad geo pool2p41 case. -/
noncomputable abbrev gPool2p41_pool41_part_0000 : BasePool := (.leaf ⟨((-5185, 2380, 1360), (2740,
    4415, 2720), (80, 3040, -5015)), 4, 0, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0001 : BasePool := (.leaf ⟨((4131, -2142, -3570), (-4158,
    -1869,
    -3690), (210, 5130, -2835)), 0, 1, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0002 : BasePool := (.node gPool2p41_pool41_part_0000
    gPool2p41_pool41_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0003 : BasePool := (.leaf ⟨((2733, 5094, -990), (4230,
    -2835,
    -2910), (-3006, 642, -4995)), 0, 1, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0004 : BasePool := (.leaf ⟨((-2205, -3690, 3990), (1926,
    -4557,
    -3150), (5082, 126, 2925)), 0, 1, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0005 : BasePool := (.node gPool2p41_pool41_part_0003
    gPool2p41_pool41_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0006 : BasePool := (.node gPool2p41_pool41_part_0002
    gPool2p41_pool41_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0007 : BasePool := (.leaf ⟨((-2061, -5310, 1398),
    (5490, -1965, 630), (-102, 1530, 5661)), 0, 3, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0008 : BasePool := (.leaf ⟨((5185, -1460, 2320), (-2380,
    65, 5360), (-1360, -5680, -535)), 1, 0, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0009 : BasePool := (.node gPool2p41_pool41_part_0007
    gPool2p41_pool41_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0010 : BasePool := (.leaf ⟨((3545, 340, 4660), (-3140,
    4505, 2060), (-3460, -3740, 2905)), 4, 0, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0011 : BasePool := (.leaf ⟨((-1059, -5670, 1062), (1530,
    765,
    5610), (-5562, 1290, 1341)), 0, 3, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0012 : BasePool := (.node gPool2p41_pool41_part_0010
    gPool2p41_pool41_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0013 : BasePool := (.node gPool2p41_pool41_part_0009
    gPool2p41_pool41_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0014 : BasePool := (.node gPool2p41_pool41_part_0006
    gPool2p41_pool41_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0015 : BasePool := (.leaf ⟨((-1341, -3330,
    4638), (-4770, -1965, -2790), (3138, -4410, -2259)), 0, 3, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0016 : BasePool := (.leaf ⟨((-3391, 3020,
    -3712), (788, -4135, -4084), (-4720, -2860, 1985)), 1, 3, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0017 : BasePool := (.node gPool2p41_pool41_part_0015
    gPool2p41_pool41_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0018 : BasePool := (.leaf ⟨((-3161,
    4540, 1948), (-1852, 1055, -5464), (-4580, -3560, 865)), 1, 3, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0019 : BasePool := (.leaf ⟨((-3391,
    -3712, 3020), (-4720, 1985, -2860), (788, -4084, -4135)), 1, 4, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0020 : BasePool := (.node gPool2p41_pool41_part_0018
    gPool2p41_pool41_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0021 : BasePool := (.node gPool2p41_pool41_part_0017
    gPool2p41_pool41_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0022 : BasePool := (.leaf ⟨((-3161, 1948, 4540), (-4580,
    865, -3560), (-1852, -5464, 1055)), 1, 4, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0023 : BasePool := (.leaf ⟨((3689, 4352, 1360), (3200,
    -1225, -4760), (-3248, 3736, -3145)), 2, 1, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0024 : BasePool := (.node gPool2p41_pool41_part_0022
    gPool2p41_pool41_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0025 : BasePool := (.leaf ⟨((5033, -1240, -2744), (2200,
    -2135, 5000), (-2056, -5320, -1367)), 2, 3, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0026 : BasePool := (.leaf ⟨((4097, -3196, -2720), (-2404,
    -4903, 2140), (-3440, -380, -4735)), 2, 4, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0027 : BasePool := (.node gPool2p41_pool41_part_0025
    gPool2p41_pool41_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0028 : BasePool := (.node gPool2p41_pool41_part_0024
    gPool2p41_pool41_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0029 : BasePool := (.node gPool2p41_pool41_part_0021
    gPool2p41_pool41_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0030 : BasePool := (.node gPool2p41_pool41_part_0014
    gPool2p41_pool41_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0031 : BasePool := (.leaf ⟨((4223, 2560, 3164), (-1360,
    5185, -2380), (-3836, 980,
    4327)), 3, 2, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0032 : BasePool := (.leaf ⟨((4097, -2720, -3196), (-3440,
    -4735, -380), (-2404, 2140,
    -4903)), 3, 3, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0033 : BasePool := (.node gPool2p41_pool41_part_0031
    gPool2p41_pool41_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0034 : BasePool := (.leaf ⟨((5033, -2744, -1240), (2056,
    1367, 5320), (-2200,
    -5000, 2135)), 3, 4, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0035 : BasePool := (.leaf ⟨((1193, 2824, -5000), (-5624,
    -457, -1600), (-1160, 5120,
    2615)), 4, 1, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0036 : BasePool := (.node gPool2p41_pool41_part_0034
    gPool2p41_pool41_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0037 : BasePool := (.node gPool2p41_pool41_part_0033
    gPool2p41_pool41_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0038 : BasePool := (.leaf ⟨((-3415, -4760, 280), (-1064,
    425, -5752), (4648,
    -3400, -1111)), 4, 2, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0039 : BasePool := (.leaf ⟨((-4865, -2140, 2480), (-2876,
    665, -5068), (1568, -5420,
    -1601)), 4, 2, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0040 : BasePool := (.node gPool2p41_pool41_part_0038
    gPool2p41_pool41_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0041 : BasePool := (.leaf ⟨((4375, 3200, 2240), (128,
    -3479,
    4720), (3904, -3472,
    -2665)), 4, 4, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0042 : BasePool := (.leaf ⟨((-1433, 1844, -5380), (-556,
    -5567, -1760), (-5660, 80,
    1535)), 4, 4, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0043 : BasePool := (.node gPool2p41_pool41_part_0041
    gPool2p41_pool41_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0044 : BasePool := (.node gPool2p41_pool41_part_0040
    gPool2p41_pool41_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0045 : BasePool := (.node gPool2p41_pool41_part_0037
    gPool2p41_pool41_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0046 : BasePool := (.leaf ⟨((-5759, -388, 1040), (220,
    -5785,
    -940), (1088, -884, 5695)), 4, 4, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0047 : BasePool := (.leaf ⟨((425, -2600, -5240), (5848,
    311,
    320), (136,
    -5248, 2615)), 4, 4, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0048 : BasePool := (.node gPool2p41_pool41_part_0046
    gPool2p41_pool41_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0049 : BasePool := (.leaf ⟨((-935, 5780, 340), (4420,
    935,
    -3740), (-3740,
    -340, -4505)), 3, 0, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0050 : BasePool := (.leaf ⟨((3815, 3740, -2420), (4444,
    -2975, 2408), (308, -3400,
    -4769)), 2, 3, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0051 : BasePool := (.node gPool2p41_pool41_part_0049
    gPool2p41_pool41_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0052 : BasePool := (.node gPool2p41_pool41_part_0048
    gPool2p41_pool41_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0053 : BasePool := (.leaf ⟨((-4505, -340, -3740), (-3740,
    935, 4420),
    (340, 5780, -935)), 3, 0, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0054 : BasePool := (.leaf ⟨((2975, -4760, 1700), (952,
    2465,
    5236), (-4964,
    -2380, 2023)), 3, 2, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0055 : BasePool := (.node gPool2p41_pool41_part_0053
    gPool2p41_pool41_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0056 : BasePool := (.leaf ⟨((-2431, -3808, -3740),
    (-2992,
    -2431, 4420),
    (-4420, 3740, -935)), 2, 1, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0057 : BasePool := (.leaf ⟨((-2665, 5120, 1040), (2240,
    65,
    5420), (4720,
    2860, -1985)), 1, 0, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0058 : BasePool := (.node gPool2p41_pool41_part_0056
    gPool2p41_pool41_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0059 : BasePool := (.node gPool2p41_pool41_part_0055
    gPool2p41_pool41_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0060 : BasePool := (.node gPool2p41_pool41_part_0052
    gPool2p41_pool41_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0061 : BasePool := (.node gPool2p41_pool41_part_0045
    gPool2p41_pool41_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0062 : BasePool := (.node gPool2p41_pool41_part_0030
    gPool2p41_pool41_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0063 : BasePool := (.leaf ⟨((5215, 2380,
    -1240), (140, 2465, 5320), (2680, -4760, 2135)), 2, 0, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0064 : BasePool := (.leaf ⟨((-1683, 2370, 5094),
    (-5406, 765, -2142), (-1530, -5310, 1965)), 0, 3, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0065 : BasePool := (.node gPool2p41_pool41_part_0063
    gPool2p41_pool41_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0066 : BasePool := (.leaf ⟨((2945, -4060,
    -3040), (4604, 665, 3572), (-2128, -4180, 3521)), 1, 2, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0067 : BasePool := (.leaf ⟨((2239, 3052, -4480),
    (-4340, -1895, -3460), (-3248, 4636, 1535)), 2, 1, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0068 : BasePool := (.node gPool2p41_pool41_part_0066
    gPool2p41_pool41_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0069 : BasePool := (.node gPool2p41_pool41_part_0065
    gPool2p41_pool41_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0070 : BasePool := (.leaf ⟨((5023,
    -740, 2936), (2980, 2215, -4540), (-536, 5380, 2273)), 2, 3, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0071 : BasePool := (.leaf ⟨((833, -5620,
    1456), (5780, 665, -740), (544, 1540, 5633)), 2, 3, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0072 : BasePool := (.node gPool2p41_pool41_part_0070
    gPool2p41_pool41_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0073 : BasePool := (.leaf ⟨((2329, -4580,
    2828), (4828, 415, -3304), (2380, 3640, 3935)), 2, 3, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0074 : BasePool := (.leaf ⟨((-5705, -560, -1240),
    (-1328, 1129, 5600), (-296, 5728, -1225)), 2, 4, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0075 : BasePool := (.node gPool2p41_pool41_part_0073
    gPool2p41_pool41_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0076 : BasePool := (.node gPool2p41_pool41_part_0072
    gPool2p41_pool41_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0077 : BasePool := (.node gPool2p41_pool41_part_0069
    gPool2p41_pool41_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0078 : BasePool := (.leaf ⟨((2239, -4480, 3052), (3248,
    -1535, -4636), (4340, 3460, 1895)), 3, 2, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0079 : BasePool := (.leaf ⟨((-4993, -1760, -2524), (80,
    4735, -3460), (3076, -2980, -4007)), 3, 2, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0080 : BasePool := (.node gPool2p41_pool41_part_0078
    gPool2p41_pool41_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0081 : BasePool := (.leaf ⟨((-1129, -2720, 5072), (-928,
    -5015, -2896), (5680, -1360, 535)), 3, 3, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0082 : BasePool := (.leaf ⟨((5023, 2936, -740), (536,
    -2273,
    -5380), (-2980, 4540, -2215)), 3, 4, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0083 : BasePool := (.node gPool2p41_pool41_part_0081
    gPool2p41_pool41_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0084 : BasePool := (.node gPool2p41_pool41_part_0080
    gPool2p41_pool41_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0085 : BasePool := (.leaf ⟨((2329, 2828, -4580), (-2380,
    -3935, -3640), (-4828, 3304, -415)), 3, 4, 17,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0086 : BasePool := (.leaf ⟨((833, 1456, -5620), (-544,
    -5633, -1540), (-5780, 740, -665)), 3, 4, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0087 : BasePool := (.node gPool2p41_pool41_part_0085
    gPool2p41_pool41_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0088 : BasePool := (.leaf ⟨((3553, -4420, 1496), (-4420,
    -2585, 2860), (-1496, -2860, -4897)), 4, 3, 17,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0089 : BasePool := (.leaf ⟨((-4097, 896, 4100), (-1904,
    -5503, -700), (3740, -1820, 4135)), 4, 4, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0090 : BasePool := (.node gPool2p41_pool41_part_0088
    gPool2p41_pool41_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0091 : BasePool := (.node gPool2p41_pool41_part_0087
    gPool2p41_pool41_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0092 : BasePool := (.node gPool2p41_pool41_part_0084
    gPool2p41_pool41_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0093 : BasePool := (.node gPool2p41_pool41_part_0077
    gPool2p41_pool41_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0094 : BasePool := (.leaf ⟨((3553, 1496, -4420), (1496,
    4897, 2860), (4420, -2860,
    2585)), 4, 4, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0095 : BasePool := (.leaf ⟨((1395, 990, -5610), (-2574,
    -5043, -1530), (-5082, 2826,
    -765)), 0, 4, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0096 : BasePool := (.node gPool2p41_pool41_part_0094
    gPool2p41_pool41_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0097 : BasePool := (.leaf ⟨((535, -5840, -80), (5584,
    535,
    -1712), (1712, 80,
    5609)), 1, 3, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0098 : BasePool := (.leaf ⟨((-2975, -1700, 4760), (-2788,
    5159, 100), (-4216, -2212,
    -3425)), 2, 4, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0099 : BasePool := (.node gPool2p41_pool41_part_0097
    gPool2p41_pool41_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0100 : BasePool := (.node gPool2p41_pool41_part_0096
    gPool2p41_pool41_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0101 : BasePool := (.leaf ⟨((353, -5660, 1496), (3740,
    -935,
    -4420),
    (4504, 1220, 3553)), 3, 3, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0102 : BasePool := (.leaf ⟨((-3145, -3440, 3560), (4624,
    -535, 3568), (-1768,
    4720, 2999)), 3, 3, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0103 : BasePool := (.node gPool2p41_pool41_part_0101
    gPool2p41_pool41_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0104 : BasePool := (.leaf ⟨((45, -5310, 2490), (-5610,
    -765,
    -1530), (1710,
    -2370, -5085)), 0, 0, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0105 : BasePool := (.leaf ⟨((-4275, 3990, -450), (-3150,
    -2925, 3990), (2490, 3150,
    4275)), 0, 0, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0106 : BasePool := (.node gPool2p41_pool41_part_0104
    gPool2p41_pool41_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0107 : BasePool := (.node gPool2p41_pool41_part_0103
    gPool2p41_pool41_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0108 : BasePool := (.node gPool2p41_pool41_part_0100
    gPool2p41_pool41_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0109 : BasePool := (.leaf ⟨((5735, -1060, -620), (-980,
    -5735,
    740), (-740, -620, -5785)), 2, 0, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0110 : BasePool := (.leaf ⟨((535, -80, -5840), (1712,
    5609,
    80), (5584,
    -1712, 535)), 1, 4, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0111 : BasePool := (.node gPool2p41_pool41_part_0109
    gPool2p41_pool41_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0112 : BasePool := (.leaf ⟨((353, 1496, -5660), (-4504,
    -3553, -1220),
    (-3740, 4420, 935)), 2, 4, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0113 : BasePool := (.leaf ⟨((5313, -2484, 0), (2484,
    5313,
    0), (0, 0, 5865)),
    0, 4, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0114 : BasePool := (.node gPool2p41_pool41_part_0112
    gPool2p41_pool41_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0115 : BasePool := (.node gPool2p41_pool41_part_0111
    gPool2p41_pool41_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0116 : BasePool := (.leaf ⟨((-4199, 2380, 3332), (-2380,
    2465, -4760), (-3332,
    -4760, -799)), 2, 3, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0117 : BasePool := (.leaf ⟨((3689, -1360, -4352), (1360,
    -5015, 2720), (-4352,
    -2720, -2839)), 2, 3, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0118 : BasePool := (.node gPool2p41_pool41_part_0116
    gPool2p41_pool41_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0119 : BasePool := (.leaf ⟨((3565, -322, 4646), (1610,
    -5405, -1610), (4370,
    2254, -3197)), 4, 6, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0120 : BasePool := (.leaf ⟨((-5215, 2680, 140), (1240,
    2135,
    5320), (2380, 4760,
    -2465)), 3, 0, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0121 : BasePool := (.node gPool2p41_pool41_part_0119
    gPool2p41_pool41_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0122 : BasePool := (.node gPool2p41_pool41_part_0118
    gPool2p41_pool41_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0123 : BasePool := (.node gPool2p41_pool41_part_0115
    gPool2p41_pool41_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0124 : BasePool := (.node gPool2p41_pool41_part_0108
    gPool2p41_pool41_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0125 : BasePool := (.node gPool2p41_pool41_part_0093
    gPool2p41_pool41_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0126 : BasePool := (.node gPool2p41_pool41_part_0062
    gPool2p41_pool41_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0127 : BasePool := (.leaf ⟨((-4385, 1900,
    3400), (2900, -1825, 4760), (2600, 5240, 425)), 1, 0, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0128 : BasePool := (.leaf ⟨((5185, 2720, 340),
    (-2240, 3785, 3880), (1580, -3560, 4385)), 3, 0, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0129 : BasePool := (.node gPool2p41_pool41_part_0127
    gPool2p41_pool41_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0130 : BasePool := (.leaf ⟨((-5695, -1040,
    -940), (-1360, 3145, 4760), (-340, 4840, -3295)), 3, 0, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0131 : BasePool := (.leaf ⟨((1251, -18, 5730),
    (4482, -3651, -990), (3570, 4590, -765)), 0, 4, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0132 : BasePool := (.node gPool2p41_pool41_part_0130
    gPool2p41_pool41_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0133 : BasePool := (.node gPool2p41_pool41_part_0129
    gPool2p41_pool41_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0134 : BasePool := (.leaf ⟨((3213, 1566,
    4650), (4590, 1005, -3510), (-1734, 5562, -675)), 0, 4, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0135 : BasePool := (.leaf ⟨((385, 4900, -3200),
    (1700, 2975, 4760), (5600, -1240, -1225)), 1, 0, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0136 : BasePool := (.node gPool2p41_pool41_part_0134
    gPool2p41_pool41_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0137 : BasePool := (.leaf ⟨((-2615, -4280,
    -3040), (5240, -2335, -1220), (-320, -3260, 4865)), 2, 0, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0138 : BasePool := (.leaf ⟨((-4125, 306,
    -4158), (4050, 1683, -3894), (990, -5610, -1395)), 0, 6, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0139 : BasePool := (.node gPool2p41_pool41_part_0137
    gPool2p41_pool41_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0140 : BasePool := (.node gPool2p41_pool41_part_0136
    gPool2p41_pool41_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0141 : BasePool := (.node gPool2p41_pool41_part_0133
    gPool2p41_pool41_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0142 : BasePool := (.leaf ⟨((2925, -126, -5082), (-3150,
    4557, -1926), (3990, 3690, 2205)), 0, 6, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0143 : BasePool := (.leaf ⟨((765,
    -5610, 1530), (1290, -1341, -5562), (5670, 1062, 1059)), 0, 6, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0144 : BasePool := (.node gPool2p41_pool41_part_0142
    gPool2p41_pool41_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0145 : BasePool := (.leaf ⟨((-4121, 100, -4172), (-3428,
    -3425, 3304), (-2380, 4760, 2465)), 1, 3, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0146 : BasePool := (.leaf ⟨((-5471, 1720, 1228), (-1528,
    -865, -5596), (-1460, -5540, 1255)), 1, 3, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0147 : BasePool := (.node gPool2p41_pool41_part_0145
    gPool2p41_pool41_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0148 : BasePool := (.node gPool2p41_pool41_part_0144
    gPool2p41_pool41_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0149 : BasePool := (.leaf ⟨((4505, 3740, -340), (-3644,
    4225, -1808), (-908, 1600, 5569)), 1, 3, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0150 : BasePool := (.leaf ⟨((1375, -2888, -4916), (5000,
    3041, -388), (2740, -4100, 3175)), 1, 6, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0151 : BasePool := (.node gPool2p41_pool41_part_0149
    gPool2p41_pool41_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0152 : BasePool := (.leaf ⟨((2975, 1496, -4828), (-4760,
    -1055, -3260), (-1700, 5572, 679)), 1, 6, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0153 : BasePool := (.leaf ⟨((5855, 40, -340), (296, 2335,
    5372), (172, -5380, 2329)), 3, 3, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0154 : BasePool := (.node gPool2p41_pool41_part_0152
    gPool2p41_pool41_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0155 : BasePool := (.node gPool2p41_pool41_part_0151
    gPool2p41_pool41_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0156 : BasePool := (.node gPool2p41_pool41_part_0148
    gPool2p41_pool41_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0157 : BasePool := (.node gPool2p41_pool41_part_0141
    gPool2p41_pool41_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0158 : BasePool := (.leaf ⟨((-1847, 5096, -2240), (3304,
    2903, 3880), (4480, -40, -3785)),
    3, 4, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0159 : BasePool := (.leaf ⟨((-2975, -3400, -3740), (5032,
    -2401, -1820), (-476, -4132, 4135)), 3, 4,
    17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0160 : BasePool := (.node gPool2p41_pool41_part_0158
    gPool2p41_pool41_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0161 : BasePool := (.leaf ⟨((-2023, -4436, 3260), (-5236,
    2623, 320), (-1700, -2800, -4865)), 3,
    4, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0162 : BasePool := (.leaf ⟨((865, -5800, 100), (1720,
    353,
    5596), (-5540, -796, 1753)), 3, 6, 9,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0163 : BasePool := (.node gPool2p41_pool41_part_0161
    gPool2p41_pool41_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0164 : BasePool := (.node gPool2p41_pool41_part_0160
    gPool2p41_pool41_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0165 : BasePool := (.leaf ⟨((5185, 1460, 2320), (-340,
    -4583, 3644), (2720, -3356, -3967)),
    3, 6, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0166 : BasePool := (.leaf ⟨((5215, -1720, 2060), (2632,
    2399, -4660), (524, 5068, 2905)), 4, 4, 7,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0167 : BasePool := (.node gPool2p41_pool41_part_0165
    gPool2p41_pool41_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0168 : BasePool := (.leaf ⟨((2975, -5000, -740), (-5032,
    -2849, -980), (476, 1132, -5735)), 4, 4,
    17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0169 : BasePool := (.leaf ⟨((-4301, -1150, 3818), (3910,
    -115, 4370), (-782, 5750, 851)), 4, 3, 17,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0170 : BasePool := (.node gPool2p41_pool41_part_0168
    gPool2p41_pool41_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0171 : BasePool := (.node gPool2p41_pool41_part_0167
    gPool2p41_pool41_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0172 : BasePool := (.node gPool2p41_pool41_part_0164
    gPool2p41_pool41_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0173 : BasePool := (.leaf ⟨((535, -5360, 2320), (-4496,
    -1865, -3272), (3728, -1480,
    -4279)), 1, 3, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0174 : BasePool := (.leaf ⟨((-425, -5224, 2632), (4760,
    1225, 3200), (-3400, 2368, 4151)),
    3, 6, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0175 : BasePool := (.node gPool2p41_pool41_part_0173
    gPool2p41_pool41_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0176 : BasePool := (.leaf ⟨((-5865, 0, 0), (0, 5175,
    -2760),
    (0, -2760, -5175)), 0, 0, 18,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0177 : BasePool := (.leaf ⟨((2975, 4828, 1496), (3740,
    -935,
    -4420), (-3400, 3196, -3553)), 3, 6, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0178 : BasePool := (.node gPool2p41_pool41_part_0176
    gPool2p41_pool41_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0179 : BasePool := (.node gPool2p41_pool41_part_0175
    gPool2p41_pool41_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0180 : BasePool := (.leaf ⟨((5785, 220, 940), (-940,
    2585,
    5180), (-220, -5260, 2585)), 1, 0, 9,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0181 : BasePool := (.leaf ⟨((-679, 3260, -4828), (5572,
    -1055, -1496), (-1700, -4760, -2975)), 1, 3, 1,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0182 : BasePool := (.node gPool2p41_pool41_part_0180
    gPool2p41_pool41_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0183 : BasePool := (.leaf ⟨((5015, -1360, -2720), (-2896,
    -535, -5072), (928, 5680, -1129)), 2, 3,
    15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0184 : BasePool := (.leaf ⟨((3689, -4352, -1360), (4352,
    2839, 2720), (-1360, -2720, 5015)), 3, 4, 0,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0185 : BasePool := (.node gPool2p41_pool41_part_0183
    gPool2p41_pool41_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0186 : BasePool := (.node gPool2p41_pool41_part_0182
    gPool2p41_pool41_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0187 : BasePool := (.node gPool2p41_pool41_part_0179
    gPool2p41_pool41_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0188 : BasePool := (.node gPool2p41_pool41_part_0172
    gPool2p41_pool41_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0189 : BasePool := (.node gPool2p41_pool41_part_0157
    gPool2p41_pool41_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0190 : BasePool := (.leaf ⟨((-935, -4420, 3740), (5260,
    935,
    2420),
    (-2420, 3740, 3815)), 4, 0, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0191 : BasePool := (.leaf ⟨((-425, -3400, 4760), (-5800,
    865, 100), (-760,
    -4700, -3425)), 4, 0, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0192 : BasePool := (.node gPool2p41_pool41_part_0190
    gPool2p41_pool41_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0193 : BasePool := (.leaf ⟨((1251, 5730, -18), (-3570,
    765,
    -4590), (-4482,
    990, 3651)), 0, 3, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0194 : BasePool := (.leaf ⟨((3213, 4650, 1566), (-1734,
    -675, 5562), (4590, -3510,
    1005)), 0, 3, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0195 : BasePool := (.node gPool2p41_pool41_part_0193
    gPool2p41_pool41_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0196 : BasePool := (.node gPool2p41_pool41_part_0192
    gPool2p41_pool41_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0197 : BasePool := (.leaf ⟨((4385, -760, -3820), (-520,
    -5815, 560),
    (-3860, -80, -4415)), 1, 0, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0198 : BasePool := (.leaf ⟨((935, -5260, -2420), (4420,
    -935, 3740), (-3740,
    -2420, 3815)), 2, 0, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0199 : BasePool := (.node gPool2p41_pool41_part_0197
    gPool2p41_pool41_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0200 : BasePool := (.leaf ⟨((-1535, -5360, -1820), (4576,
    -65, -3668),
    (3332, -2380, 4199)), 1, 3, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0201 : BasePool := (.leaf ⟨((1055, 4760, 3260), (5768,
    -799,
    -700), (-124,
    3332, -4825)), 1, 4, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0202 : BasePool := (.node gPool2p41_pool41_part_0200
    gPool2p41_pool41_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0203 : BasePool := (.node gPool2p41_pool41_part_0199
    gPool2p41_pool41_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0204 : BasePool := (.node gPool2p41_pool41_part_0196
    gPool2p41_pool41_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0205 : BasePool := (.leaf ⟨((-4121, -4172, 100), (-2380,
    2465, 4760), (-3428, 3304, -3425)), 1, 4, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0206 : BasePool := (.leaf ⟨((4505, -340, 3740), (-908,
    5569,
    1600), (-3644, -1808, 4225)), 1, 4, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0207 : BasePool := (.node gPool2p41_pool41_part_0205
    gPool2p41_pool41_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0208 : BasePool := (.leaf ⟨((1375, -4916, -2888), (2740,
    3175, -4100), (5000, -388, 3041)), 1, 5, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0209 : BasePool := (.leaf ⟨((5815, -560, 520), (560, 407,
    -5824), (520, 5824, 457)), 1, 5, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0210 : BasePool := (.node gPool2p41_pool41_part_0208
    gPool2p41_pool41_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0211 : BasePool := (.node gPool2p41_pool41_part_0207
    gPool2p41_pool41_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0212 : BasePool := (.leaf ⟨((-1535, -3248, 4636), (4480,
    2239, 3052), (-3460, 4340, 1895)), 1, 5, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0213 : BasePool := (.leaf ⟨((-1847, -2240, 5096), (-4480,
    3785,
    40), (-3304, -3880, -2903)), 2, 3, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0214 : BasePool := (.node gPool2p41_pool41_part_0212
    gPool2p41_pool41_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0215 : BasePool := (.leaf ⟨((-2023, 3260, -4436), (1700,
    4865,
    2800), (5236, -320, -2623)), 2, 3, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0216 : BasePool := (.leaf ⟨((-2975, -3740, -3400), (476,
    -4135, 4132),
    (-5032, 1820, 2401)), 2, 3, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0217 : BasePool := (.node gPool2p41_pool41_part_0215
    gPool2p41_pool41_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0218 : BasePool := (.node gPool2p41_pool41_part_0214
    gPool2p41_pool41_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0219 : BasePool := (.node gPool2p41_pool41_part_0211
    gPool2p41_pool41_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0220 : BasePool := (.node gPool2p41_pool41_part_0204
    gPool2p41_pool41_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0221 : BasePool := (.leaf ⟨((5855, -340,
    40), (172, 2329, -5380), (296, 5372, 2335)), 2, 4, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0222 : BasePool := (.leaf ⟨((2215, 340, 5420), (3820,
    4063, -1816), (-3860, 4216, 1313)), 2, 5, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0223 : BasePool := (.node gPool2p41_pool41_part_0221
    gPool2p41_pool41_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0224 : BasePool := (.leaf ⟨((-4825, -124, -3332),
    (-3260, -1055, 4760), (-700, 5768, 799)), 2, 5, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0225 : BasePool := (.leaf ⟨((-3785, 2656, 3608), (-1760,
    -5225, 2000), (4120, 208, 4169)), 2, 5, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0226 : BasePool := (.node gPool2p41_pool41_part_0224
    gPool2p41_pool41_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0227 : BasePool := (.node gPool2p41_pool41_part_0223
    gPool2p41_pool41_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0228 : BasePool := (.leaf ⟨((865, 100, -5800),
    (-5540, 1753, -796), (1720, 5596, 353)), 2, 5, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0229 : BasePool := (.leaf ⟨((-3145, 3944, 2992), (4840,
    1705, 2840), (1040, 3992, -4169)), 2, 5, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0230 : BasePool := (.node gPool2p41_pool41_part_0228
    gPool2p41_pool41_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0231 : BasePool := (.leaf ⟨((5185, 2320, 1460), (2720,
    -3967, -3356), (-340, 3644, -4583)), 2, 5, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0232 : BasePool := (.leaf ⟨((4777, -136, 3400), (2936,
    3127,
    -4000), (-1720, 4960, 2615)), 3, 4, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0233 : BasePool := (.node gPool2p41_pool41_part_0231
    gPool2p41_pool41_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0234 : BasePool := (.node gPool2p41_pool41_part_0230
    gPool2p41_pool41_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0235 : BasePool := (.node gPool2p41_pool41_part_0227
    gPool2p41_pool41_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0236 : BasePool := (.leaf ⟨((535, 2320,
    -5360), (3728, -4279, -1480), (-4496, -3272, -1865)), 1, 4, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0237 : BasePool := (.leaf ⟨((-3145, -1040,
    4840), (-2992, -4169, -2840), (3944, -3992, 1705)), 4, 4, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0238 : BasePool := (.node gPool2p41_pool41_part_0236
    gPool2p41_pool41_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0239 : BasePool := (.leaf ⟨((-2945,
    4960, -1060), (3040, 745, -4960), (-4060, -3040, -2945)), 2, 0, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0240 : BasePool := (.leaf ⟨((-1683,
    -306, 5610), (-4050, 4125, -990), (-3894, -4158, -1395)), 0, 4, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0241 : BasePool := (.node gPool2p41_pool41_part_0239
    gPool2p41_pool41_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0242 : BasePool := (.node gPool2p41_pool41_part_0238
    gPool2p41_pool41_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0243 : BasePool := (.leaf ⟨((5281, -808, -2420), (2200,
    -1375, 5260), (-1292, -5644, -935)), 3, 4, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0244 : BasePool := (.leaf ⟨((4511, 3740, -248), (3748,
    -4505, 236), (-40, -340, -5855)), 2, 3, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0245 : BasePool := (.node gPool2p41_pool41_part_0243
    gPool2p41_pool41_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0246 : BasePool := (.leaf ⟨((2397, 2754, 4590), (-2754,
    4947, -1530), (-4590, -1530, 3315)), 0, 4, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0247 : BasePool := (.leaf ⟨((-4199, 3332, -2380), (3332,
    799, -4760), (-2380, -4760, -2465)), 4, 4, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0248 : BasePool := (.node gPool2p41_pool41_part_0246
    gPool2p41_pool41_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0249 : BasePool := (.node gPool2p41_pool41_part_0245
    gPool2p41_pool41_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0250 : BasePool := (.node gPool2p41_pool41_part_0242
    gPool2p41_pool41_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0251 : BasePool := (.node gPool2p41_pool41_part_0235
    gPool2p41_pool41_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0252 : BasePool := (.node gPool2p41_pool41_part_0220
    gPool2p41_pool41_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0253 : BasePool := (.node gPool2p41_pool41_part_0189
    gPool2p41_pool41_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0254 : BasePool := (.node gPool2p41_pool41_part_0126
    gPool2p41_pool41_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0255 : BasePool := (.leaf ⟨((-1705, 5576, -632), (-760,
    425,
    5800), (5560, 1768, 599)), 2, 5, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0256 : BasePool := (.leaf ⟨((5015, -2720, -1360), (-928,
    1129, -5680),
    (2896, 5072, 535)), 3, 4, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0257 : BasePool := (.node gPool2p41_pool41_part_0255
    gPool2p41_pool41_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0258 : BasePool := (.leaf ⟨((-4071, 828, -4140), (4140,
    -345, -4140),
    (-828, -5796, -345)), 0, 4, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0259 : BasePool := (.leaf ⟨((-5405, -322, -2254), (-1610,
    -3565, 4370),
    (-1610, 4646, 3197)), 4, 6, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0260 : BasePool := (.node gPool2p41_pool41_part_0258
    gPool2p41_pool41_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0261 : BasePool := (.node gPool2p41_pool41_part_0257
    gPool2p41_pool41_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0262 : BasePool := (.leaf ⟨((-1395, 5610, -990), (-990,
    765,
    5730), (5610, 1530, 765)), 0, 0, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0263 : BasePool := (.leaf ⟨((4125, -2250, -3510), (990,
    5325, -2250),
    (4050, 990, 4125)), 0, 0, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0264 : BasePool := (.node gPool2p41_pool41_part_0262
    gPool2p41_pool41_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0265 : BasePool := (.leaf ⟨((-2461, 1150, 5198), (-5290,
    115, -2530),
    (-598, -5750, 989)), 3, 3, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0266 : BasePool := (.leaf ⟨((-425, -4760, -3400), (5848,
    -425, -136), (-136,
    -3400, 4777)), 2, 2, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0267 : BasePool := (.node gPool2p41_pool41_part_0265
    gPool2p41_pool41_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0268 : BasePool := (.node gPool2p41_pool41_part_0264
    gPool2p41_pool41_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0269 : BasePool := (.node gPool2p41_pool41_part_0261
    gPool2p41_pool41_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0270 : BasePool := (.leaf ⟨((-2975, 476, 5032), (-1700,
    -5593, -476), (4760, -1700, 2975)), 3, 6, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0271 : BasePool := (.leaf ⟨((5185, 2720, 340), (1360,
    -1921,
    -5372), (-2380, 4828, -2329)), 3, 6, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0272 : BasePool := (.node gPool2p41_pool41_part_0270
    gPool2p41_pool41_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0273 : BasePool := (.leaf ⟨((-2975, 3740, 3400), (-4828,
    -935, -3196), (-1496, -4420, 3553)), 3, 3, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0274 : BasePool := (.leaf ⟨((3553, -3196, -3400), (-4420,
    -935, -3740), (1496, 4828, -2975)), 4, 1, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0275 : BasePool := (.node gPool2p41_pool41_part_0273
    gPool2p41_pool41_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0276 : BasePool := (.node gPool2p41_pool41_part_0272
    gPool2p41_pool41_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0277 : BasePool := (.leaf ⟨((-2431, 4420, 2992),
    (3740, -935, 4420), (3808, 3740, -2431)), 4, 2, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0278 : BasePool := (.leaf ⟨((-5287, 2380, -884), (2516,
    5185, -1088), (340, -1360, -5695)), 4, 3, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0279 : BasePool := (.node gPool2p41_pool41_part_0277
    gPool2p41_pool41_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0280 : BasePool := (.leaf ⟨((5705, -1240, -560),
    (-1240, -3745, -4340), (560, 4340, -3905)), 2, 0, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0281 : BasePool := (.leaf ⟨((-2615, 4280, 3040),
    (-5240, -2335, -1220), (320, -3260, 4865)), 3, 0, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0282 : BasePool := (.node gPool2p41_pool41_part_0280
    gPool2p41_pool41_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0283 : BasePool := (.node gPool2p41_pool41_part_0279
    gPool2p41_pool41_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0284 : BasePool := (.node gPool2p41_pool41_part_0276
    gPool2p41_pool41_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0285 : BasePool := (.node gPool2p41_pool41_part_0269
    gPool2p41_pool41_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0286 : BasePool := (.leaf ⟨((-3895, -2560, 3560), (-3040,
    -1855, -4660), (3160, -4940, -95)), 1, 0, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0287 : BasePool := (.leaf ⟨((-3815, 4180, 1540), (1540,
    -665, 5620), (4180, 4060, -665)), 1, 0, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0288 : BasePool := (.node gPool2p41_pool41_part_0286
    gPool2p41_pool41_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0289 : BasePool := (.leaf ⟨((-5735, -740, 980), (-620,
    5785,
    740), (-1060, 620, -5735)), 2, 0, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0290 : BasePool := (.leaf ⟨((-1375,
    5000, 2740), (2200, -2135, 5000), (5260, 2200, -1375)), 2, 0, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0291 : BasePool := (.node gPool2p41_pool41_part_0289
    gPool2p41_pool41_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0292 : BasePool := (.node gPool2p41_pool41_part_0288
    gPool2p41_pool41_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0293 : BasePool := (.leaf ⟨((-1865, 5560, 80), (1480,
    415,
    5660), (5360, 1820, -1535)), 2, 0, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0294 : BasePool := (.leaf ⟨((1055,
    1540, -5560), (-3140, 4895, 760), (4840, 2840, 1705)), 3, 0, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0295 : BasePool := (.node gPool2p41_pool41_part_0293
    gPool2p41_pool41_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0296 : BasePool := (.leaf ⟨((-1025,
    4400, 3740), (-4400, 1865, -3400), (-3740, -3400, 2975)), 4, 0, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0297 : BasePool := (.leaf ⟨((-2215, 2980,
    4540), (3860, -2585, 3580), (3820, 4340, -985)), 4, 0, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0298 : BasePool := (.node gPool2p41_pool41_part_0296
    gPool2p41_pool41_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0299 : BasePool := (.node gPool2p41_pool41_part_0295
    gPool2p41_pool41_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0300 : BasePool := (.node gPool2p41_pool41_part_0292
    gPool2p41_pool41_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0301 : BasePool := (.leaf ⟨((-2615, 320, 5240), (-3040,
    -4865, -1220), (4280, -3260, 2335)), 4, 0, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0302 : BasePool := (.leaf ⟨((-2615, 5240, 320), (4280,
    2335,
    -3260), (-3040, -1220, -4865)), 4, 0, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0303 : BasePool := (.node gPool2p41_pool41_part_0301
    gPool2p41_pool41_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0304 : BasePool := (.leaf ⟨((2335, -3460, -4120), (5380,
    1535, 1760), (40, -4480, 3785)), 4, 0, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0305 : BasePool := (.leaf ⟨((-1985, 4720, 2860), (1040,
    -2665, 5120), (5420, 2240, 65)), 1, 0, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0306 : BasePool := (.node gPool2p41_pool41_part_0304
    gPool2p41_pool41_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0307 : BasePool := (.node gPool2p41_pool41_part_0303
    gPool2p41_pool41_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0308 : BasePool := (.leaf ⟨((3145, -1360, -4760), (-3440,
    3455, -3260), (3560, 4540, 1055)), 3, 0, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0309 : BasePool := (.leaf ⟨((2665, -4720, -2240), (1040,
    -1985, 5420), (-5120, -2860, -65)), 3, 0, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0310 : BasePool := (.node gPool2p41_pool41_part_0308
    gPool2p41_pool41_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0311 : BasePool := (.leaf ⟨((3905, -560, -4340), (560,
    -5705, 1240), (-4340, -1240, -3745)), 4, 0, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0312 : BasePool := (.leaf ⟨((3905, -4340, -560), (-4340,
    -3745, -1240), (560, 1240, -5705)), 4, 0, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0313 : BasePool := (.node gPool2p41_pool41_part_0311
    gPool2p41_pool41_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0314 : BasePool := (.node gPool2p41_pool41_part_0310
    gPool2p41_pool41_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0315 : BasePool := (.node gPool2p41_pool41_part_0307
    gPool2p41_pool41_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0316 : BasePool := (.node gPool2p41_pool41_part_0300
    gPool2p41_pool41_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0317 : BasePool := (.node gPool2p41_pool41_part_0285
    gPool2p41_pool41_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0318 : BasePool := (.leaf ⟨((3747, -954, 4410), (-2790,
    -4995, 1290), (3546, -2922,
    -3645)), 0, 1, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0319 : BasePool := (.leaf ⟨((3747, 4410, -954), (3546,
    -3645, -2922), (-2790, 1290,
    -4995)), 0, 2, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0320 : BasePool := (.node gPool2p41_pool41_part_0318
    gPool2p41_pool41_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0321 : BasePool := (.leaf ⟨((-3213, 4590, 1734), (-1566,
    1005, -5562), (-4650,
    -3510, 675)), 0, 3, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0322 : BasePool := (.leaf ⟨((1155, -5598, -1314), (5490,
    675, 1950), (-1710, -1614,
    5373)), 0, 5, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0323 : BasePool := (.node gPool2p41_pool41_part_0321
    gPool2p41_pool41_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0324 : BasePool := (.node gPool2p41_pool41_part_0320
    gPool2p41_pool41_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0325 : BasePool := (.leaf ⟨((2205, -5406, 558), (-2910,
    -1683, -4806),
    (4590, 1530, -3315)), 0, 6, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0326 : BasePool := (.leaf ⟨((3411, -4590, 1302), (-4770,
    -3315, 810), (102,
    -1530, -5661)), 0, 3, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0327 : BasePool := (.node gPool2p41_pool41_part_0325
    gPool2p41_pool41_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0328 : BasePool := (.leaf ⟨((-5757, 450, 1026), (-1026,
    -4275, -3882),
    (450, -3990, 4275)), 0, 3, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0329 : BasePool := (.leaf ⟨((5715, -870, -990), (-1194,
    -5283, -2250), (-558,
    2394, -5325)), 0, 4, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0330 : BasePool := (.node gPool2p41_pool41_part_0328
    gPool2p41_pool41_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0331 : BasePool := (.node gPool2p41_pool41_part_0327
    gPool2p41_pool41_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0332 : BasePool := (.node gPool2p41_pool41_part_0324
    gPool2p41_pool41_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0333 : BasePool := (.leaf ⟨((-5715, 558, 1194), (990,
    5325,
    2250), (-870, 2394, -5283)), 0, 5, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0334 : BasePool := (.leaf ⟨((-4995, -954, 2922), (-2790,
    3747,
    -3546), (-1290, -4410, -3645)), 0, 6, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0335 : BasePool := (.node gPool2p41_pool41_part_0333
    gPool2p41_pool41_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0336 : BasePool := (.leaf ⟨((-5715, 1194, 558), (870,
    5283,
    -2394), (-990, -2250, -5325)), 0, 6, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0337 : BasePool := (.leaf ⟨((5715, -1290, 270), (-102,
    765,
    5814),
    (-1314, -5670, 723)), 0, 2, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0338 : BasePool := (.node gPool2p41_pool41_part_0336
    gPool2p41_pool41_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0339 : BasePool := (.node gPool2p41_pool41_part_0335
    gPool2p41_pool41_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0340 : BasePool := (.leaf ⟨((2835, -2910, -4230), (5070,
    2349, 1782), (810, -4518, 3651)), 0, 5, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0341 : BasePool := (.leaf ⟨((-2835, 5130, 210), (3690,
    1869,
    4158), (3570, 2142, -4131)), 0, 6, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0342 : BasePool := (.node gPool2p41_pool41_part_0340
    gPool2p41_pool41_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0343 : BasePool := (.leaf ⟨((2355, -810, -5310), (-4986,
    1827, -2490), (1998, 5514, 45)), 0, 1, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0344 : BasePool := (.leaf ⟨((5805, -210, -810), (654,
    -2403,
    5310),
    (-522, -5346, -2355)), 0, 1, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0345 : BasePool := (.node gPool2p41_pool41_part_0343
    gPool2p41_pool41_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0346 : BasePool := (.node gPool2p41_pool41_part_0342
    gPool2p41_pool41_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0347 : BasePool := (.node gPool2p41_pool41_part_0339
    gPool2p41_pool41_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0348 : BasePool := (.node gPool2p41_pool41_part_0332
    gPool2p41_pool41_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0349 : BasePool := (.leaf ⟨((4461, -3798,
    270), (-3402, -3789, 2910), (-1710, -2370, -5085)), 0, 4, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0350 : BasePool := (.leaf ⟨((-5015, -2720,
    1360), (-1888, 4841, 2720), (-2384, 1888, -5015)), 1, 1, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0351 : BasePool := (.node gPool2p41_pool41_part_0349
    gPool2p41_pool41_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0352 : BasePool := (.leaf ⟨((4121, 3428,
    -2380), (-100, 3425, 4760), (4172, -3304, 2465)), 1, 1, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0353 : BasePool := (.leaf ⟨((4951, -632, -3080),
    (1720, -4265, 3640), (-2632, -3976, -3415)), 1, 1, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0354 : BasePool := (.node gPool2p41_pool41_part_0352
    gPool2p41_pool41_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0355 : BasePool := (.node gPool2p41_pool41_part_0351
    gPool2p41_pool41_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0356 : BasePool := (.leaf ⟨((5087,
    2216, -1900), (584, -4513, -3700), (-2860, 3020, -4135)), 1, 1, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0357 : BasePool := (.leaf ⟨((-2663, 3916,
    3460), (4084, -863, 4120), (3260, 4280, -2335)), 1, 1, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0358 : BasePool := (.node gPool2p41_pool41_part_0356
    gPool2p41_pool41_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0359 : BasePool := (.leaf ⟨((-89, -5852,
    -380), (380, -385, 5840), (-5852, 64, 385)), 1, 1, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0360 : BasePool := (.leaf ⟨((2849, -2968, -4180),
    (-2840, -4895, 1540), (-4268, 1276, -3815)), 1, 1, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0361 : BasePool := (.node gPool2p41_pool41_part_0359
    gPool2p41_pool41_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0362 : BasePool := (.node gPool2p41_pool41_part_0358
    gPool2p41_pool41_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0363 : BasePool := (.node gPool2p41_pool41_part_0355
    gPool2p41_pool41_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0364 : BasePool := (.leaf ⟨((-2249, -2432, 4840), (5120,
    -2665, 1040), (1768, 4624, 3145)), 1, 1, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0365 : BasePool := (.leaf ⟨((1831, -5492, 940), (5420,
    1985,
    1040), (-1292, 544, 5695)), 1, 1, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0366 : BasePool := (.node gPool2p41_pool41_part_0364
    gPool2p41_pool41_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0367 : BasePool := (.leaf ⟨((-5015, 1360, -2720), (2384,
    5015, -1888), (1888, -2720, -4841)), 1, 2, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0368 : BasePool := (.leaf ⟨((4951, -3080, -632), (2632,
    3415, 3976), (-1720, -3640, 4265)), 1, 2, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0369 : BasePool := (.node gPool2p41_pool41_part_0367
    gPool2p41_pool41_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0370 : BasePool := (.node gPool2p41_pool41_part_0366
    gPool2p41_pool41_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0371 : BasePool := (.leaf ⟨((5087, -1900, 2216), (2860,
    4135, -3020), (-584, 3700, 4513)), 1, 2, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0372 : BasePool := (.leaf ⟨((-2249, 4840, -2432), (-1768,
    -3145, -4624), (-5120, -1040, 2665)), 1, 2, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0373 : BasePool := (.node gPool2p41_pool41_part_0371
    gPool2p41_pool41_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0374 : BasePool := (.leaf ⟨((1831, 940, -5492), (1292,
    -5695, -544), (-5420, -1040, -1985)), 1, 2, 14,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0375 : BasePool := (.leaf ⟨((2905, 3460, -3740), (4444,
    385,
    3808), (2492, -4720, -2431)), 1, 3, 4,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0376 : BasePool := (.node gPool2p41_pool41_part_0374
    gPool2p41_pool41_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0377 : BasePool := (.node gPool2p41_pool41_part_0373
    gPool2p41_pool41_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0378 : BasePool := (.node gPool2p41_pool41_part_0370
    gPool2p41_pool41_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0379 : BasePool := (.node gPool2p41_pool41_part_0363
    gPool2p41_pool41_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0380 : BasePool := (.node gPool2p41_pool41_part_0348
    gPool2p41_pool41_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0381 : BasePool := (.node gPool2p41_pool41_part_0317
    gPool2p41_pool41_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0382 : BasePool := (.leaf ⟨((-5719, -1240, 392), (-1192,
    5705, 656), (-520, 560, -5815)), 1, 3, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0383 : BasePool := (.leaf ⟨((863, -5800, 116), (5800,
    865,
    100),
    (-116, 100, 5863)), 1, 3, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0384 : BasePool := (.node gPool2p41_pool41_part_0382
    gPool2p41_pool41_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0385 : BasePool := (.leaf ⟨((-1591, 5600, -712), (-1888,
    -1225, -5416),
    (-5320, -1240, 2135)), 1, 3, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0386 : BasePool := (.leaf ⟨((4417, -3200, -2156), (-2480,
    -4865, 2140),
    (-2956, -700, -5017)), 1, 3, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0387 : BasePool := (.node gPool2p41_pool41_part_0385
    gPool2p41_pool41_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0388 : BasePool := (.node gPool2p41_pool41_part_0384
    gPool2p41_pool41_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0389 : BasePool := (.leaf ⟨((2905, -3740, 3460), (2492,
    -2431, -4720), (4444, 3808, 385)), 1, 4, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0390 : BasePool := (.leaf ⟨((-1825, 2900, 4760), (-5332,
    551,
    -2380), (-1624, -5068, 2465)), 1, 4, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0391 : BasePool := (.node gPool2p41_pool41_part_0389
    gPool2p41_pool41_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0392 : BasePool := (.leaf ⟨((-4151, 2368, 3400), (-3200,
    1225, -4760), (-2632, -5224, 425)), 1, 4, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0393 : BasePool := (.leaf ⟨((-3785, 3880, -2240), (4312,
    2359,
    -3200), (-1216, -3712, -4375)), 1, 4, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0394 : BasePool := (.node gPool2p41_pool41_part_0392
    gPool2p41_pool41_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0395 : BasePool := (.node gPool2p41_pool41_part_0391
    gPool2p41_pool41_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0396 : BasePool := (.node gPool2p41_pool41_part_0388
    gPool2p41_pool41_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0397 : BasePool := (.leaf ⟨((863, 116,
    -5800), (-116, 5863, 100), (5800, 100, 865)), 1, 4, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0398 : BasePool := (.leaf ⟨((385, -1700, -5600),
    (-5500, -2023, 236), (-2000, 5236, -1727)), 1, 5, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0399 : BasePool := (.node gPool2p41_pool41_part_0397
    gPool2p41_pool41_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0400 : BasePool := (.leaf ⟨((-745, 5792, -544),
    (-4960, -919, -2992), (-3040, 80, 5015)), 1, 5, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0401 : BasePool := (.leaf ⟨((1375, 2356, -5192), (5260,
    -2585, 220), (-2200, -4708, -2719)), 1, 5, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0402 : BasePool := (.node gPool2p41_pool41_part_0400
    gPool2p41_pool41_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0403 : BasePool := (.node gPool2p41_pool41_part_0399
    gPool2p41_pool41_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0404 : BasePool := (.leaf ⟨((-4135, -2860,
    3020), (1900, -5087, -2216), (3700, -584, 4513)), 1, 5, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0405 : BasePool := (.leaf ⟨((4265, -3640, -1720),
    (1720, 3913, -4016), (3640, 2416, 3913)), 1, 5, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0406 : BasePool := (.node gPool2p41_pool41_part_0404
    gPool2p41_pool41_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0407 : BasePool := (.leaf ⟨((-2585, 220, 5260),
    (-3580, 4223, -1936), (-3860, -4064, -1727)), 1, 5, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0408 : BasePool := (.leaf ⟨((2465, -952, -5236),
    (-3080, -4961, -548), (-4340, 2980, -2585)), 1, 5, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0409 : BasePool := (.node gPool2p41_pool41_part_0407
    gPool2p41_pool41_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0410 : BasePool := (.node gPool2p41_pool41_part_0406
    gPool2p41_pool41_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0411 : BasePool := (.node gPool2p41_pool41_part_0403
    gPool2p41_pool41_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0412 : BasePool := (.node gPool2p41_pool41_part_0396
    gPool2p41_pool41_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0413 : BasePool := (.leaf ⟨((1855, 364, -5552), (4940,
    2585,
    1820), (2560, -5252, 511)), 1, 6, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0414 : BasePool := (.leaf ⟨((-2585, 5260, 220), (-3860,
    -1727, -4064), (-3580, -1936, 4223)), 1, 6, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0415 : BasePool := (.node gPool2p41_pool41_part_0413
    gPool2p41_pool41_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0416 : BasePool := (.leaf ⟨((-4135, 3020, -2860), (3700,
    4513, -584), (1900, -2216, -5087)), 1, 6, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0417 : BasePool := (.leaf ⟨((-5159, -2612, 980), (-2420,
    5215, 1160), (-1388, 616, -5665)), 2, 1, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0418 : BasePool := (.node gPool2p41_pool41_part_0416
    gPool2p41_pool41_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0419 : BasePool := (.node gPool2p41_pool41_part_0415
    gPool2p41_pool41_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0420 : BasePool := (.leaf ⟨((-2905, 2060, 4660), (5012,
    191,
    3040), (916, 5488, -1855)), 2, 1, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0421 : BasePool := (.leaf ⟨((-1727, -236, 5600), (5236,
    2023, 1700), (-2000, 5500, -385)), 2, 1, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0422 : BasePool := (.node gPool2p41_pool41_part_0420
    gPool2p41_pool41_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0423 : BasePool := (.leaf ⟨((-3455, -3440, 3260), (4448,
    -961, 3700), (-1636, 4652, 3175)), 2, 1, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0424 : BasePool := (.leaf ⟨((3239, -3748, -3140), (-4700,
    -3425, -760), (-1348, 2936, -4895)), 2, 1, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0425 : BasePool := (.node gPool2p41_pool41_part_0423
    gPool2p41_pool41_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0426 : BasePool := (.node gPool2p41_pool41_part_0422
    gPool2p41_pool41_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0427 : BasePool := (.node gPool2p41_pool41_part_0419
    gPool2p41_pool41_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0428 : BasePool := (.leaf ⟨((95, 3560, 4660), (5848, 289,
    -340), (-436, 4652, -3545)), 2, 1, 14,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0429 : BasePool := (.leaf ⟨((5527, 1600, 1136), (320,
    2615,
    -5240), (-1936, 5000, 2377)), 2, 2, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0430 : BasePool := (.node gPool2p41_pool41_part_0428
    gPool2p41_pool41_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0431 : BasePool := (.leaf ⟨((1055, -4540, -3560), (-5764,
    -985, -452), (-248, 3580, -4639)), 2, 2, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0432 : BasePool := (.leaf ⟨((-5087, 2860, 584), (-1900,
    -4135, 3700), (2216, 3020, 4513)), 2, 2, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0433 : BasePool := (.node gPool2p41_pool41_part_0431
    gPool2p41_pool41_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0434 : BasePool := (.node gPool2p41_pool41_part_0430
    gPool2p41_pool41_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0435 : BasePool := (.leaf ⟨((5569, 340, 1808), (-908,
    -4505,
    3644), (1600, -3740, -4225)), 2, 3, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0436 : BasePool := (.leaf ⟨((-5185, -340, -2720), (-2636,
    2215, 4748), (752, 5420, -2111)), 2, 3, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0437 : BasePool := (.node gPool2p41_pool41_part_0435
    gPool2p41_pool41_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0438 : BasePool := (.leaf ⟨((4007, -3460, 2524), (2980,
    4735, 1760), (-3076, 80, 4993)), 2, 3, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0439 : BasePool := (.leaf ⟨((-2249, 4840, 2432), (-1768,
    -3145, 4624), (5120, 1040, 2665)), 2, 3, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0440 : BasePool := (.node gPool2p41_pool41_part_0438
    gPool2p41_pool41_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0441 : BasePool := (.node gPool2p41_pool41_part_0437
    gPool2p41_pool41_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0442 : BasePool := (.node gPool2p41_pool41_part_0434
    gPool2p41_pool41_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0443 : BasePool := (.node gPool2p41_pool41_part_0427
    gPool2p41_pool41_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0444 : BasePool := (.node gPool2p41_pool41_part_0412
    gPool2p41_pool41_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0445 : BasePool := (.leaf ⟨((3047, -3196, -3860), (-4196,
    -4097, 80), (-2740, 2720,
    -4415)), 2, 4, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0446 : BasePool := (.leaf ⟨((-4265, -1880, 3560), (808,
    4681, 3440), (-3944, 2992, -3145)),
    2, 4, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0447 : BasePool := (.node gPool2p41_pool41_part_0445
    gPool2p41_pool41_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0448 : BasePool := (.leaf ⟨((4735, -80, -3460), (2368,
    4351,
    3140), (2524, -3932, 3545)),
    2, 4, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0449 : BasePool := (.leaf ⟨((-3545, 4588, 884), (-4660,
    -3391, -1088), (-340, -1360, 5695)), 2, 5,
    4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0450 : BasePool := (.node gPool2p41_pool41_part_0448
    gPool2p41_pool41_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0451 : BasePool := (.node gPool2p41_pool41_part_0447
    gPool2p41_pool41_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0452 : BasePool := (.leaf ⟨((5705, -784, -1112), (1360,
    3145, 4760), (-40, -4888, 3241)),
    2, 5, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0453 : BasePool := (.leaf ⟨((5185, -1088, 2516), (80,
    5441,
    2188), (-2740, -1900, 4825)), 2, 5, 9,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0454 : BasePool := (.node gPool2p41_pool41_part_0452
    gPool2p41_pool41_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0455 : BasePool := (.leaf ⟨((-4865, -3200, -700), (-1360,
    833, 5644), (-2980, 4844, -1433)), 2, 5,
    15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0456 : BasePool := (.leaf ⟨((5815, -656, 392), (560,
    5705,
    1240), (-520, -1192, 5719)), 2, 5, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0457 : BasePool := (.node gPool2p41_pool41_part_0455
    gPool2p41_pool41_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0458 : BasePool := (.node gPool2p41_pool41_part_0454
    gPool2p41_pool41_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0459 : BasePool := (.node gPool2p41_pool41_part_0451
    gPool2p41_pool41_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0460 : BasePool := (.leaf ⟨((3935, -3304, -2828), (3640,
    415, 4580), (-2380, -4828, 2329)),
    2, 6, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0461 : BasePool := (.leaf ⟨((-4415, -1844, 3392), (-3860,
    2215, -3820), (-80, -5108, -2881)), 2, 6,
    5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0462 : BasePool := (.node gPool2p41_pool41_part_0460
    gPool2p41_pool41_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0463 : BasePool := (.leaf ⟨((4265, 3560, -1880), (-1880,
    4183, 3656), (3560, -2056, 4183)), 2, 6,
    8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0464 : BasePool := (.leaf ⟨((-2585, 5044, 1508), (-2860,
    65,
    -5120), (-4420, -2992, 2431)), 2, 6, 8,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0465 : BasePool := (.node gPool2p41_pool41_part_0463
    gPool2p41_pool41_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0466 : BasePool := (.node gPool2p41_pool41_part_0462
    gPool2p41_pool41_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0467 : BasePool := (.leaf ⟨((-5735, -1148, -436), (1220,
    -5089, -2648), (140, -2680, 5215)),
    2, 6, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0468 : BasePool := (.leaf ⟨((-5065, -2872, -704), (1480,
    -3671, 4328), (-2560, 3560, 3895)), 2, 6,
    11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0469 : BasePool := (.node gPool2p41_pool41_part_0467
    gPool2p41_pool41_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0470 : BasePool := (.leaf ⟨((415, -3356, -4792), (-5660,
    985, -1180), (1480, 4708, -3169)), 2,
    6, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0471 : BasePool := (.leaf ⟨((-5735, -980, 740), (-140,
    4033,
    4256), (-1220, 4144, -3967)), 2, 6, 14,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0472 : BasePool := (.node gPool2p41_pool41_part_0470
    gPool2p41_pool41_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0473 : BasePool := (.node gPool2p41_pool41_part_0469
    gPool2p41_pool41_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0474 : BasePool := (.node gPool2p41_pool41_part_0466
    gPool2p41_pool41_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0475 : BasePool := (.node gPool2p41_pool41_part_0459
    gPool2p41_pool41_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0476 : BasePool := (.leaf ⟨((1055, -3560, -4540), (-248,
    -4639, 3580),
    (-5764, -452, -985)), 3, 1, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0477 : BasePool := (.leaf ⟨((-703, 5296, 2420), (704,
    2497,
    -5260), (-5780,
    -340, -935)), 3, 1, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0478 : BasePool := (.node gPool2p41_pool41_part_0476
    gPool2p41_pool41_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0479 : BasePool := (.leaf ⟨((-5087, 584, 2860), (2216,
    4513,
    3020), (-1900,
    3700, -4135)), 3, 1, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0480 : BasePool := (.leaf ⟨((3239, -3140, -3748), (1348,
    4895, -2936), (4700, 760,
    3425)), 3, 2, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0481 : BasePool := (.node gPool2p41_pool41_part_0479
    gPool2p41_pool41_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0482 : BasePool := (.node gPool2p41_pool41_part_0478
    gPool2p41_pool41_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0483 : BasePool := (.leaf ⟨((-3967, 2320, 3644), (-2720,
    -5185, 340),
    (3356, -1460, 4583)), 3, 2, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0484 : BasePool := (.leaf ⟨((-1727, 5600, -236), (-2000,
    -385, 5500), (5236,
    1700, 2023)), 3, 2, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0485 : BasePool := (.node gPool2p41_pool41_part_0483
    gPool2p41_pool41_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0486 : BasePool := (.leaf ⟨((95, 4660, 3560), (-436,
    -3545,
    4652), (5848,
    -340, 289)), 3, 2, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0487 : BasePool := (.leaf ⟨((3047, -3860, -3196), (2740,
    4415, -2720), (4196, -80,
    4097)), 3, 3, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0488 : BasePool := (.node gPool2p41_pool41_part_0486
    gPool2p41_pool41_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0489 : BasePool := (.node gPool2p41_pool41_part_0485
    gPool2p41_pool41_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0490 : BasePool := (.node gPool2p41_pool41_part_0482
    gPool2p41_pool41_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0491 : BasePool := (.leaf ⟨((-2335, -3260, 4280), (4924,
    -3175,
    268), (2168, 3700, 4001)), 3, 3, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0492 : BasePool := (.leaf ⟨((1225, -1240, -5600), (5416,
    2135, 712),
    (1888, -5320, 1591)), 3, 3, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0493 : BasePool := (.node gPool2p41_pool41_part_0491
    gPool2p41_pool41_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0494 : BasePool := (.leaf ⟨((4735, -3460, -80), (2524,
    3545,
    -3932),
    (2368, 3140, 4351)), 3, 3, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0495 : BasePool := (.leaf ⟨((-4967, -2860, -1244),
    (-1460,
    65, 5680), (-2756,
    5120, -767)), 3, 3, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0496 : BasePool := (.node gPool2p41_pool41_part_0494
    gPool2p41_pool41_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0497 : BasePool := (.node gPool2p41_pool41_part_0493
    gPool2p41_pool41_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0498 : BasePool := (.leaf ⟨((-4993, -476, -3040), (1276,
    -5593,
    -1220), (-2800, -1700, 4865)), 3, 4, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0499 : BasePool := (.leaf ⟨((5569, 1808, 340), (-1600,
    4225,
    3740),
    (908, -3644, 4505)), 3, 4, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0500 : BasePool := (.node gPool2p41_pool41_part_0498
    gPool2p41_pool41_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0501 : BasePool := (.leaf ⟨((-5185, -2720, -340), (-752,
    2111, -5420),
    (2636, -4748, -2215)), 3, 4, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0502 : BasePool := (.leaf ⟨((-2249, 2432, 4840), (-5120,
    -2665, -1040),
    (1768, -4624, 3145)), 3, 4, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0503 : BasePool := (.node gPool2p41_pool41_part_0501
    gPool2p41_pool41_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0504 : BasePool := (.node gPool2p41_pool41_part_0500
    gPool2p41_pool41_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0505 : BasePool := (.node gPool2p41_pool41_part_0497
    gPool2p41_pool41_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0506 : BasePool := (.node gPool2p41_pool41_part_0490
    gPool2p41_pool41_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0507 : BasePool := (.node gPool2p41_pool41_part_0475
    gPool2p41_pool41_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0508 : BasePool := (.node gPool2p41_pool41_part_0444
    gPool2p41_pool41_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0509 : BasePool := (.node gPool2p41_pool41_part_0381
    gPool2p41_pool41_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p41_pool41_part_0510 : BasePool := (.node gPool2p41_pool41_part_0254
    gPool2p41_pool41_part_0509)

/-- Generated certificate root. -/
noncomputable def pool41 : BasePool := gPool2p41_pool41_part_0510

theorem pool41_ok : poolValid 17 23 dirs17 dirs23 pool41 = true := by
  decide +kernel

end Sun273568.Quad.Geo2
