/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable2

/-! # Quad Geo Pool2p59 -/

@[expose] public section

namespace Sun273568.Quad.Geo2
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool59` for the quad geo pool2p59 case. -/
noncomputable abbrev gPool2p59_pool59_part_0000 : BasePool := (.leaf ⟨((5215, -2228, 1496), (-2380,
    -2329, 4828), (-1240, -4900, -2975)), 2, 5, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0001 : BasePool := (.leaf ⟨((-665, 5620, -1540), (5780,
    833,
    544), (740, -1456, -5633)), 2, 5, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0002 : BasePool := (.node gPool2p59_pool59_part_0000
    gPool2p59_pool59_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0003 : BasePool := (.leaf ⟨((-865, -5464, 1948), (-3560,
    -1055,
    -4540), (4580, -1852, -3161)), 2, 5, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0004 : BasePool := (.leaf ⟨((-217, 5644, -1580), (-5356,
    -833,
    -2240), (-2380, 1360, 5185)), 4, 1, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0005 : BasePool := (.node gPool2p59_pool59_part_0003
    gPool2p59_pool59_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0006 : BasePool := (.node gPool2p59_pool59_part_0002
    gPool2p59_pool59_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0007 : BasePool := (.leaf ⟨((3895, -3040, -3160),
    (-1312, -4841, 3040), (-4184, -1312, -3895)), 4, 1, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0008 : BasePool := (.leaf ⟨((799, 4760, 3332), (-5768,
    1055, -124), (-700, -3260, 4825)), 4, 2, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0009 : BasePool := (.node gPool2p59_pool59_part_0007
    gPool2p59_pool59_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0010 : BasePool := (.leaf ⟨((-2135, 5000, -2200),
    (-5320, -1367, 2056), (1240, 2744, 5033)), 4, 6, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0011 : BasePool := (.leaf ⟨((-415, -5560, -1820),
    (-5416, 1055, -1988), (2212, 1540, -5209)), 2, 2, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0012 : BasePool := (.node gPool2p59_pool59_part_0010
    gPool2p59_pool59_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0013 : BasePool := (.node gPool2p59_pool59_part_0009
    gPool2p59_pool59_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0014 : BasePool := (.node gPool2p59_pool59_part_0006
    gPool2p59_pool59_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0015 : BasePool := (.leaf ⟨((-2061, -5490, 102), (5310,
    -1965, 1530), (-1398, 630, 5661)), 0, 2, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0016 : BasePool := (.leaf ⟨((1537,
    -3580, -4384), (-5660, -985, -1180), (-16, 4540, -3713)), 4, 2, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0017 : BasePool := (.node gPool2p59_pool59_part_0015
    gPool2p59_pool59_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0018 : BasePool := (.leaf ⟨((1975, -4760, -2800), (-5096,
    -425, -2872), (2128, 3400, -4279)), 2, 3, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0019 : BasePool := (.leaf ⟨((-353, 5800, -796), (-1720,
    -865, -5540), (-5596, -100, 1753)), 2, 3, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0020 : BasePool := (.node gPool2p59_pool59_part_0018
    gPool2p59_pool59_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0021 : BasePool := (.node gPool2p59_pool59_part_0017
    gPool2p59_pool59_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0022 : BasePool := (.leaf ⟨((-4513, -584, 3700), (-2216,
    5087, -1900), (-3020, -2860, -4135)), 4, 1, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0023 : BasePool := (.leaf ⟨((-2585, -3332, -4076),
    (-5180,
    799, 2632), (-940, 4760, -3295)), 1, 5, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0024 : BasePool := (.node gPool2p59_pool59_part_0022
    gPool2p59_pool59_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0025 : BasePool := (.leaf ⟨((-4865, -3200, 700), (2480,
    -4417, -2956), (2140, -2156, 5017)), 1, 5, 16,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0026 : BasePool := (.leaf ⟨((2585, -5236, -548), (-4340,
    -2465, 3080), (-2980, -952, -4961)), 2, 5, 2,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0027 : BasePool := (.node gPool2p59_pool59_part_0025
    gPool2p59_pool59_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0028 : BasePool := (.node gPool2p59_pool59_part_0024
    gPool2p59_pool59_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0029 : BasePool := (.node gPool2p59_pool59_part_0021
    gPool2p59_pool59_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0030 : BasePool := (.node gPool2p59_pool59_part_0014
    gPool2p59_pool59_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0031 : BasePool := (.leaf ⟨((5815, -656, -392), (560,
    5705,
    -1240), (520,
    1192, 5719)), 1, 6, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0032 : BasePool := (.leaf ⟨((1207, 1360, 5576), (5680,
    535,
    -1360), (-824, 5680,
    -1207)), 2, 2, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0033 : BasePool := (.node gPool2p59_pool59_part_0031
    gPool2p59_pool59_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0034 : BasePool := (.leaf ⟨((2329, -2380, -4828), (-2828,
    3935, -3304), (4580,
    3640, 415)), 4, 2, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0035 : BasePool := (.leaf ⟨((-5449, -2032, -760), (-80,
    -1865, 5560), (-2168, 5176,
    1705)), 1, 1, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0036 : BasePool := (.node gPool2p59_pool59_part_0034
    gPool2p59_pool59_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0037 : BasePool := (.node gPool2p59_pool59_part_0033
    gPool2p59_pool59_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0038 : BasePool := (.leaf ⟨((-2657, 5224, 220), (-5176,
    -2593, -940),
    (-740, -620, 5785)), 1, 1, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0039 : BasePool := (.leaf ⟨((-2537, -3440, -4016), (4720,
    535, -3440), (2384,
    -4720, 2537)), 1, 2, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0040 : BasePool := (.node gPool2p59_pool59_part_0038
    gPool2p59_pool59_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0041 : BasePool := (.leaf ⟨((-4505, -2060, -3140), (2516,
    1985, -4912),
    (2788, -5120, -641)), 1, 2, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0042 : BasePool := (.leaf ⟨((-2177, -2240, -4964), (5360,
    65, -2380), (964,
    -5420, 2023)), 1, 3, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0043 : BasePool := (.node gPool2p59_pool59_part_0041
    gPool2p59_pool59_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0044 : BasePool := (.node gPool2p59_pool59_part_0040
    gPool2p59_pool59_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0045 : BasePool := (.node gPool2p59_pool59_part_0037
    gPool2p59_pool59_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0046 : BasePool := (.leaf ⟨((2465, 4340, 3080), (5236,
    -2585, -548), (952, 2980, -4961)), 1, 3, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0047 : BasePool := (.leaf ⟨((985, -5660, -1180), (-3356,
    415,
    -4792), (4708, 1480, -3169)), 2, 3, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0048 : BasePool := (.node gPool2p59_pool59_part_0046
    gPool2p59_pool59_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0049 : BasePool := (.leaf ⟨((1375, 2356, 5192), (5260,
    -2585, -220), (2200, 4708, -2719)), 2, 6, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0050 : BasePool := (.leaf ⟨((4735, -380, 3440), (2140,
    4903,
    -2404), (-2720, 3196, 4097)), 2, 6, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0051 : BasePool := (.node gPool2p59_pool59_part_0049
    gPool2p59_pool59_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0052 : BasePool := (.node gPool2p59_pool59_part_0048
    gPool2p59_pool59_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0053 : BasePool := (.leaf ⟨((1535, 4480, 3460),
    (-3248, -2239, 4340), (4636, -3052, 1895)), 4, 1, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0054 : BasePool := (.leaf ⟨((-193, -5780, 976), (3020,
    -935, -4940), (5024, 340, 3007)), 4, 2, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0055 : BasePool := (.node gPool2p59_pool59_part_0053
    gPool2p59_pool59_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0056 : BasePool := (.leaf ⟨((3943, 4340, -124), (-4340,
    3935, -280), (-124, 280, 5857)), 4, 3, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0057 : BasePool := (.leaf ⟨((985, 5780, 140), (-4340,
    833,
    -3856),
    (-3820, 544, 4417)), 4, 5, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0058 : BasePool := (.node gPool2p59_pool59_part_0056
    gPool2p59_pool59_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0059 : BasePool := (.node gPool2p59_pool59_part_0055
    gPool2p59_pool59_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0060 : BasePool := (.node gPool2p59_pool59_part_0052
    gPool2p59_pool59_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0061 : BasePool := (.node gPool2p59_pool59_part_0045
    gPool2p59_pool59_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0062 : BasePool := (.node gPool2p59_pool59_part_0030
    gPool2p59_pool59_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0063 : BasePool := (.leaf ⟨((1225,
    -5416, -1888), (1240, 2135, -5320), (5600, 712, 1591)), 4, 5, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0064 : BasePool := (.leaf ⟨((-935, -5764,
    548), (3740, -1025, -4400), (4420, -352, 3839)), 4, 5, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0065 : BasePool := (.node gPool2p59_pool59_part_0063
    gPool2p59_pool59_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0066 : BasePool := (.leaf ⟨((-4505,
    -3748, 236), (-3740, 4511, 248), (-340, 40, -5855)), 4, 5, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0067 : BasePool := (.leaf ⟨((-3815, -1540,
    -4180), (-3740, 4097, 1904), (2420, 3904, -3647)), 4, 6, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0068 : BasePool := (.node gPool2p59_pool59_part_0066
    gPool2p59_pool59_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0069 : BasePool := (.node gPool2p59_pool59_part_0065
    gPool2p59_pool59_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0070 : BasePool := (.leaf ⟨((5479, 1972, 700), (1580,
    -5185,
    2240), (1372, -1904, -5375)), 1, 1, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0071 : BasePool := (.leaf ⟨((-425,
    5752, -1064), (-3400, -1111, -4648), (-4760, 280, 3415)), 1, 5, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0072 : BasePool := (.node gPool2p59_pool59_part_0070
    gPool2p59_pool59_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0073 : BasePool := (.leaf ⟨((4097, 2720, 3196), (80,
    4415,
    -3860), (-4196, 2740, 3047)), 2, 2, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0074 : BasePool := (.leaf ⟨((-3479,
    128, -4720), (3200, 4375, -2240), (3472, -3904, -2665)), 4, 1, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0075 : BasePool := (.node gPool2p59_pool59_part_0073
    gPool2p59_pool59_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0076 : BasePool := (.node gPool2p59_pool59_part_0072
    gPool2p59_pool59_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0077 : BasePool := (.node gPool2p59_pool59_part_0069
    gPool2p59_pool59_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0078 : BasePool := (.leaf ⟨((-1601, 3532, 4400), (-340,
    4505, -3740), (-5632, -1276, -1025)), 2, 1, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0079 : BasePool := (.leaf ⟨((1375, 5644, 808), (5260,
    -935,
    -2420), (-2200, 1292, -5281)), 1, 6, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0080 : BasePool := (.node gPool2p59_pool59_part_0078
    gPool2p59_pool59_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0081 : BasePool := (.leaf ⟨((-407, -560, -5824), (560,
    -5815, 520), (-5824, -520, 457)), 2, 3, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0082 : BasePool := (.leaf ⟨((3295, -3608, 3244), (4840,
    2719, -1892), (-340, 3740, 4505)), 1, 6, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0083 : BasePool := (.node gPool2p59_pool59_part_0081
    gPool2p59_pool59_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0084 : BasePool := (.node gPool2p59_pool59_part_0080
    gPool2p59_pool59_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0085 : BasePool := (.leaf ⟨((3415, 280, 4760), (-280,
    -5833,
    544), (4760, -544, -3383)), 2, 6, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0086 : BasePool := (.leaf ⟨((4639, 3460, 952), (1148,
    -2905,
    4964), (3400, -3740, -2975)), 1, 2, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0087 : BasePool := (.node gPool2p59_pool59_part_0085
    gPool2p59_pool59_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0088 : BasePool := (.leaf ⟨((1759, 280, -5588), (4088,
    3935,
    1484), (3820, -4340, 985)), 1, 2, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0089 : BasePool := (.leaf ⟨((2623, 5236, -320), (4436,
    -2023, 3260), (2800, -1700, -4865)), 1, 4, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0090 : BasePool := (.node gPool2p59_pool59_part_0088
    gPool2p59_pool59_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0091 : BasePool := (.node gPool2p59_pool59_part_0087
    gPool2p59_pool59_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0092 : BasePool := (.node gPool2p59_pool59_part_0084
    gPool2p59_pool59_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0093 : BasePool := (.node gPool2p59_pool59_part_0077
    gPool2p59_pool59_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0094 : BasePool := (.leaf ⟨((-2465, 5320, -140), (952,
    289,
    -5780), (-5236, -2452, -985)),
    1, 4, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0095 : BasePool := (.leaf ⟨((-457, 5624, 1600), (-2824,
    1193, -5000), (-5120, -1160, 2615)), 2, 1,
    15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0096 : BasePool := (.node gPool2p59_pool59_part_0094
    gPool2p59_pool59_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0097 : BasePool := (.leaf ⟨((-1921, -2980, 4672), (5372,
    -2215, 796), (1360, 4540, 3455)), 2, 2,
    18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0098 : BasePool := (.leaf ⟨((-961, 4448, 3700), (-3440,
    -3455, 3260), (4652, -1636, 3175)), 2, 4, 5,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0099 : BasePool := (.node gPool2p59_pool59_part_0097
    gPool2p59_pool59_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0100 : BasePool := (.node gPool2p59_pool59_part_0096
    gPool2p59_pool59_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0101 : BasePool := (.leaf ⟨((-2585, 4420, -2860), (4420,
    3553, 1496), (2860, -1496, -4897)),
    2, 6, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0102 : BasePool := (.leaf ⟨((799, 3332, -4760), (5180,
    -2585, -940), (-2632, -4076, -3295)), 3, 1,
    15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0103 : BasePool := (.node gPool2p59_pool59_part_0101
    gPool2p59_pool59_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0104 : BasePool := (.leaf ⟨((-4385, -760, 3820), (-2776,
    -3425, -3868), (2732, -4700, 2201)), 3,
    2, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0105 : BasePool := (.leaf ⟨((2999, 1768, -4720), (-3560,
    -3145, -3440), (-3568, 4624, -535)), 3, 4, 2,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0106 : BasePool := (.node gPool2p59_pool59_part_0104
    gPool2p59_pool59_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0107 : BasePool := (.node gPool2p59_pool59_part_0103
    gPool2p59_pool59_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0108 : BasePool := (.node gPool2p59_pool59_part_0100
    gPool2p59_pool59_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0109 : BasePool := (.leaf ⟨((-2201, 4868, -2420), (-1060,
    -2945, -4960), (-5332,
    -1424, 1985)), 3, 4, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0110 : BasePool := (.leaf ⟨((-457, -5624, -1600), (2824,
    1193, -5000), (5120, -1160,
    2615)), 3, 4, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0111 : BasePool := (.node gPool2p59_pool59_part_0109
    gPool2p59_pool59_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0112 : BasePool := (.leaf ⟨((3479, 3472, -3200), (4720,
    -2665, 2240), (-128,
    -3904, -4375)), 4, 1, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0113 : BasePool := (.leaf ⟨((-1193, 5624, 1160), (2824,
    -457, 5120), (5000, 1600,
    -2615)), 4, 4, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0114 : BasePool := (.node gPool2p59_pool59_part_0112
    gPool2p59_pool59_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0115 : BasePool := (.node gPool2p59_pool59_part_0111
    gPool2p59_pool59_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0116 : BasePool := (.leaf ⟨((1865, 3272, -4496), (-1480,
    -4279, -3728),
    (-5360, 2320, -535)), 2, 6, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0117 : BasePool := (.leaf ⟨((2999, 4720, -1768), (-3568,
    535, -4624), (-3560,
    3440, 3145)), 3, 2, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0118 : BasePool := (.node gPool2p59_pool59_part_0116
    gPool2p59_pool59_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0119 : BasePool := (.leaf ⟨((-2615, -1160, -5120), (2936,
    -5065, -352),
    (-4352, -2720, 2839)), 1, 2, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0120 : BasePool := (.leaf ⟨((-2615, -5120, 1160), (-1600,
    -457, -5624),
    (5000, -2824, -1193)), 2, 6, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0121 : BasePool := (.node gPool2p59_pool59_part_0119
    gPool2p59_pool59_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0122 : BasePool := (.node gPool2p59_pool59_part_0118
    gPool2p59_pool59_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0123 : BasePool := (.node gPool2p59_pool59_part_0115
    gPool2p59_pool59_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0124 : BasePool := (.node gPool2p59_pool59_part_0108
    gPool2p59_pool59_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0125 : BasePool := (.node gPool2p59_pool59_part_0093
    gPool2p59_pool59_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0126 : BasePool := (.node gPool2p59_pool59_part_0062
    gPool2p59_pool59_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0127 : BasePool := (.leaf ⟨((289, 2452, -5320), (5780,
    -985,
    -140), (-952, -5236, -2465)), 2, 1, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0128 : BasePool := (.leaf ⟨((665,
    -3572, -4604), (4180, 3521, -2128), (4060, -3040, 2945)), 4, 6, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0129 : BasePool := (.node gPool2p59_pool59_part_0127
    gPool2p59_pool59_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0130 : BasePool := (.leaf ⟨((799,
    -4760, 3332), (-2632, -3295, -4076), (5180, -940, -2585)), 2, 2, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0131 : BasePool := (.leaf ⟨((-4993,
    -3076, -80), (-2524, 4007, 3460), (-1760, 2980, -4735)), 2, 4, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0132 : BasePool := (.node gPool2p59_pool59_part_0130
    gPool2p59_pool59_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0133 : BasePool := (.node gPool2p59_pool59_part_0129
    gPool2p59_pool59_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0134 : BasePool := (.leaf ⟨((5325, 2250, 990), (2394,
    -5283,
    -870), (558, 1194, -5715)), 0, 1, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0135 : BasePool := (.leaf ⟨((-3651,
    810, -4518), (4230, 2835, -2910), (1782, -5070, -2349)), 0, 2, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0136 : BasePool := (.node gPool2p59_pool59_part_0134
    gPool2p59_pool59_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0137 : BasePool := (.leaf ⟨((-45,
    5610, 1710), (5178, -765, 2646), (2754, 1530, -4947)), 0, 3, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0138 : BasePool := (.leaf ⟨((-1629, 522,
    -5610), (-3978, 4029, 1530), (3990, 4230, -765)), 0, 4, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0139 : BasePool := (.node gPool2p59_pool59_part_0137
    gPool2p59_pool59_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0140 : BasePool := (.node gPool2p59_pool59_part_0136
    gPool2p59_pool59_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0141 : BasePool := (.node gPool2p59_pool59_part_0133
    gPool2p59_pool59_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0142 : BasePool := (.leaf ⟨((5089, -1148, 2680), (1220,
    5735, 140), (-2648, 436, 5215)), 1, 1, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0143 : BasePool := (.leaf ⟨((5087,
    -1480, 2516), (1480, 5665, 340), (-2516, 340, 5287)), 1, 2, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0144 : BasePool := (.node gPool2p59_pool59_part_0142
    gPool2p59_pool59_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0145 : BasePool := (.leaf ⟨((5695,
    1360, 340), (1376, -5695, -268), (268, 340, -5849)), 1, 3, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0146 : BasePool := (.leaf ⟨((-1831, -5500,
    -892), (4708, -1025, -3344), (2980, -1760, 4735)), 1, 3, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0147 : BasePool := (.node gPool2p59_pool59_part_0145
    gPool2p59_pool59_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0148 : BasePool := (.node gPool2p59_pool59_part_0144
    gPool2p59_pool59_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0149 : BasePool := (.leaf ⟨((-5215, -2380, -1240), (2228,
    -2329, -4900), (1496, -4828, 2975)), 1, 4, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0150 : BasePool := (.leaf ⟨((3391, -1088, 4660), (-1360,
    -5695, -340), (4588, -884, -3545)), 1, 4, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0151 : BasePool := (.node gPool2p59_pool59_part_0149
    gPool2p59_pool59_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0152 : BasePool := (.leaf ⟨((-3607, -4624, 80), (-1424,
    1207, 5560), (-4400, 3400, -1865)), 1, 4, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0153 : BasePool := (.leaf ⟨((799, -3332, -4760), (700,
    4825,
    -3260), (5768, -124, 1055)), 1, 4, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0154 : BasePool := (.node gPool2p59_pool59_part_0152
    gPool2p59_pool59_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0155 : BasePool := (.node gPool2p59_pool59_part_0151
    gPool2p59_pool59_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0156 : BasePool := (.node gPool2p59_pool59_part_0148
    gPool2p59_pool59_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0157 : BasePool := (.node gPool2p59_pool59_part_0141
    gPool2p59_pool59_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0158 : BasePool := (.leaf ⟨((2465, 3080, 4340), (952,
    -4961,
    2980), (5236, -548, -2585)), 1,
    4, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0159 : BasePool := (.leaf ⟨((479, -5528, -1900), (-5000,
    -1375, 2740), (-3028, 1396, -4825)), 3, 1,
    14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0160 : BasePool := (.node gPool2p59_pool59_part_0158
    gPool2p59_pool59_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0161 : BasePool := (.leaf ⟨((1559, 1360, -5488), (-4912,
    3145, -616), (2800, 4760, 1975)), 3, 2,
    2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0162 : BasePool := (.leaf ⟨((-1433, -5380, -1844), (5660,
    -1535, 80), (-556, -1760, 5567)), 3, 2, 8,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0163 : BasePool := (.node gPool2p59_pool59_part_0161
    gPool2p59_pool59_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0164 : BasePool := (.node gPool2p59_pool59_part_0160
    gPool2p59_pool59_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0165 : BasePool := (.leaf ⟨((-1447, 3196, 4700), (-3196,
    3553, -3400), (-4700, -3400, 865)),
    3, 4, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0166 : BasePool := (.leaf ⟨((3127, -136, 4960), (2936,
    4777,
    -1720), (-4000, 3400, 2615)), 3, 4, 3,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0167 : BasePool := (.node gPool2p59_pool59_part_0165
    gPool2p59_pool59_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0168 : BasePool := (.leaf ⟨((-3383, -4456, -1760), (3944,
    -1367, -4120), (2720, -3560, 3785)), 3, 4,
    17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0169 : BasePool := (.leaf ⟨((-665, -3052, -4964), (-5780,
    -289, 952), (-740, 5000, -2975)), 3, 6, 1,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0170 : BasePool := (.node gPool2p59_pool59_part_0168
    gPool2p59_pool59_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0171 : BasePool := (.node gPool2p59_pool59_part_0167
    gPool2p59_pool59_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0172 : BasePool := (.node gPool2p59_pool59_part_0164
    gPool2p59_pool59_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0173 : BasePool := (.leaf ⟨((1375, 5528, 1396), (-5000,
    479,
    3028), (2740, -1900,
    4825)), 3, 6, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0174 : BasePool := (.leaf ⟨((-193, 976, -5780), (5024,
    3007,
    340), (3020, -4940, -935)), 4,
    1, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0175 : BasePool := (.node gPool2p59_pool59_part_0173
    gPool2p59_pool59_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0176 : BasePool := (.leaf ⟨((1255, 5540, 1460), (-388,
    -1409, 5680), (5716, -1312, 65)), 4, 1,
    5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0177 : BasePool := (.leaf ⟨((2273, 964, 5320), (2564,
    -5273,
    -140), (4760, 2380, -2465)), 4, 1, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0178 : BasePool := (.node gPool2p59_pool59_part_0176
    gPool2p59_pool59_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0179 : BasePool := (.node gPool2p59_pool59_part_0175
    gPool2p59_pool59_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0180 : BasePool := (.leaf ⟨((-3145, 1360, -4760), (4912,
    1559, -2800), (616, -5488, -1975)), 4, 4,
    7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0181 : BasePool := (.leaf ⟨((3937, -1060, 4216), (1180,
    5735, 340), (-4184, 620, 4063)), 3, 2, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0182 : BasePool := (.node gPool2p59_pool59_part_0180
    gPool2p59_pool59_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0183 : BasePool := (.leaf ⟨((3041, 3580, 3512), (4988,
    -2585, -1684), (520, 3860, -4385)), 3, 3, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0184 : BasePool := (.leaf ⟨((863, -1160, 5684), (1160,
    5665,
    980), (-5684, 980, 1063)), 3, 2, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0185 : BasePool := (.node gPool2p59_pool59_part_0183
    gPool2p59_pool59_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0186 : BasePool := (.node gPool2p59_pool59_part_0182
    gPool2p59_pool59_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0187 : BasePool := (.node gPool2p59_pool59_part_0179
    gPool2p59_pool59_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0188 : BasePool := (.node gPool2p59_pool59_part_0172
    gPool2p59_pool59_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0189 : BasePool := (.node gPool2p59_pool59_part_0157
    gPool2p59_pool59_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0190 : BasePool := (.leaf ⟨((65, 5120, -2860), (-2992,
    -2431, -4420), (-5044, 1508,
    2585)), 1, 1, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0191 : BasePool := (.leaf ⟨((-1409, 388, 5680), (-5540,
    1255, -1460), (-1312, -5716, 65)),
    1, 1, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0192 : BasePool := (.node gPool2p59_pool59_part_0190
    gPool2p59_pool59_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0193 : BasePool := (.leaf ⟨((2903, -5096, -40), (-3304,
    -1847, -4480), (3880, 2240,
    -3785)), 3, 1, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0194 : BasePool := (.leaf ⟨((-3895, -3160, -3040), (88,
    4009, -4280), (4384, -2888,
    -2615)), 1, 1, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0195 : BasePool := (.node gPool2p59_pool59_part_0193
    gPool2p59_pool59_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0196 : BasePool := (.node gPool2p59_pool59_part_0192
    gPool2p59_pool59_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0197 : BasePool := (.leaf ⟨((1129, -1328, -5600), (-560,
    -5705, 1240),
    (-5728, 296, -1225)), 1, 1, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0198 : BasePool := (.leaf ⟨((-2777, 4564, -2420), (-5164,
    -2527, 1160),
    (-140, 2680, 5215)), 1, 1, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0199 : BasePool := (.node gPool2p59_pool59_part_0197
    gPool2p59_pool59_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0200 : BasePool := (.leaf ⟨((-425, 5800, 760), (5848,
    439,
    -80), (-136,
    752, -5815)), 1, 1, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0201 : BasePool := (.leaf ⟨((5479, 700, 1972), (-1372,
    5375,
    1904), (-1580, -2240,
    5185)), 1, 2, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0202 : BasePool := (.node gPool2p59_pool59_part_0200
    gPool2p59_pool59_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0203 : BasePool := (.node gPool2p59_pool59_part_0199
    gPool2p59_pool59_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0204 : BasePool := (.node gPool2p59_pool59_part_0196
    gPool2p59_pool59_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0205 : BasePool := (.leaf ⟨((-3545, 2524, -3932), (-3460,
    -4735,
    80), (-3140, 2368, 4351)), 1, 6, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0206 : BasePool := (.leaf ⟨((991, 5588, 1480), (5780,
    -935,
    -340),
    (-88, 1516, -5665)), 3, 1, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0207 : BasePool := (.node gPool2p59_pool59_part_0205
    gPool2p59_pool59_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0208 : BasePool := (.leaf ⟨((-1057, 3976, -4180), (1976,
    -3743,
    -4060), (-5420, -2140, -665)), 3, 4, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0209 : BasePool := (.leaf ⟨((2465, 2380, 4760), (4340,
    2137,
    -3316),
    (-3080, 4916, -863)), 3, 6, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0210 : BasePool := (.node gPool2p59_pool59_part_0208
    gPool2p59_pool59_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0211 : BasePool := (.node gPool2p59_pool59_part_0207
    gPool2p59_pool59_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0212 : BasePool := (.leaf ⟨((5281, -2420, 808), (1292,
    935,
    -5644), (2200, 5260, 1375)), 1, 2, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0213 : BasePool := (.leaf ⟨((-737, -2216, 5380), (-3784,
    -3937,
    -2140), (4420, -3740, -935)), 1, 1, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0214 : BasePool := (.node gPool2p59_pool59_part_0212
    gPool2p59_pool59_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0215 : BasePool := (.leaf ⟨((2329, -2828, -4580), (2380,
    -3935, 3640), (-4828, -3304, -415)), 1, 1, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0216 : BasePool := (.leaf ⟨((-3329, -1220, 4672), (-4828,
    935, -3196), (-80, -5660, -1535)), 1, 3, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0217 : BasePool := (.node gPool2p59_pool59_part_0215
    gPool2p59_pool59_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0218 : BasePool := (.node gPool2p59_pool59_part_0214
    gPool2p59_pool59_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0219 : BasePool := (.node gPool2p59_pool59_part_0211
    gPool2p59_pool59_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0220 : BasePool := (.node gPool2p59_pool59_part_0204
    gPool2p59_pool59_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0221 : BasePool := (.leaf ⟨((3127, 136, -4960), (-2936,
    4777, -1720), (4000, 3400, 2615)), 2, 1, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0222 : BasePool := (.leaf ⟨((1631,
    -3592, -4340), (3400, -2975, 3740), (-4492, -3556, 1255)), 2, 1, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0223 : BasePool := (.node gPool2p59_pool59_part_0221
    gPool2p59_pool59_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0224 : BasePool := (.leaf ⟨((2201, -5332, 1060), (-2420,
    -1985, -4960), (4868, 1424, -2945)), 2, 1, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0225 : BasePool := (.leaf ⟨((2999, -4720, 1768), (3568,
    535,
    -4624), (3560, 3440, 3145)), 2, 3, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0226 : BasePool := (.node gPool2p59_pool59_part_0224
    gPool2p59_pool59_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0227 : BasePool := (.node gPool2p59_pool59_part_0223
    gPool2p59_pool59_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0228 : BasePool := (.leaf ⟨((5087, 1480, 2516), (-1480,
    5665, -340), (-2516, -340, 5287)), 3, 2, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0229 : BasePool := (.leaf ⟨((-457, 1600, 5624), (5120,
    -2615, 1160), (2824, 5000, -1193)), 3, 2, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0230 : BasePool := (.node gPool2p59_pool59_part_0228
    gPool2p59_pool59_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0231 : BasePool := (.leaf ⟨((833, 1360, -5644), (2240,
    5185,
    1580), (5356, -2380, 217)), 3, 3, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0232 : BasePool := (.leaf ⟨((1825,
    2900, -4760), (3052, -4711, -1700), (-4664, -1948, -2975)), 3, 4, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0233 : BasePool := (.node gPool2p59_pool59_part_0231
    gPool2p59_pool59_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0234 : BasePool := (.node gPool2p59_pool59_part_0230
    gPool2p59_pool59_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0235 : BasePool := (.node gPool2p59_pool59_part_0227
    gPool2p59_pool59_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0236 : BasePool := (.leaf ⟨((3161, 52, 4940), (4940, -95,
    -3160), (52, 5864, -95)), 3, 4, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0237 : BasePool := (.leaf ⟨((2335, -3196, -4328), (-3460,
    -4505, 1460), (-4120, 1972, -3679)), 3, 5, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0238 : BasePool := (.node gPool2p59_pool59_part_0236
    gPool2p59_pool59_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0239 : BasePool := (.leaf ⟨((-2403, -2646, -4650), (2250,
    4125, -3510), (4854, -3222, -675)), 0, 4, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0240 : BasePool := (.leaf ⟨((5855, -340, -40), (172,
    2329,
    5380), (-296, -5372, 2335)), 1, 4, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0241 : BasePool := (.node gPool2p59_pool59_part_0239
    gPool2p59_pool59_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0242 : BasePool := (.node gPool2p59_pool59_part_0238
    gPool2p59_pool59_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0243 : BasePool := (.leaf ⟨((1895, -340, 5540), (-5548,
    -289, 1880), (164, -5848, -415)), 1, 1, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0244 : BasePool := (.leaf ⟨((863, 1160, 5684), (-1160,
    5665,
    -980), (-5684, -980, 1063)), 1, 2, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0245 : BasePool := (.node gPool2p59_pool59_part_0243
    gPool2p59_pool59_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0246 : BasePool := (.leaf ⟨((359, 5812, -700), (5420,
    -65,
    2240), (2212, -784, -5375)), 3, 1, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0247 : BasePool := (.leaf ⟨((2585, 1820, 4940), (2860,
    4135,
    -3020), (-4420, 3740, 935)), 1, 0, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0248 : BasePool := (.node gPool2p59_pool59_part_0246
    gPool2p59_pool59_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0249 : BasePool := (.node gPool2p59_pool59_part_0245
    gPool2p59_pool59_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0250 : BasePool := (.node gPool2p59_pool59_part_0242
    gPool2p59_pool59_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0251 : BasePool := (.node gPool2p59_pool59_part_0235
    gPool2p59_pool59_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0252 : BasePool := (.node gPool2p59_pool59_part_0220
    gPool2p59_pool59_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0253 : BasePool := (.node gPool2p59_pool59_part_0189
    gPool2p59_pool59_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0254 : BasePool := (.node gPool2p59_pool59_part_0126
    gPool2p59_pool59_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0255 : BasePool := (.leaf ⟨((2925, 1302, -4914), (-3990,
    -2925, -3150),
    (-3150, 4914, -573)), 0, 5, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0256 : BasePool := (.leaf ⟨((-257, 5840, -476), (-5600,
    -385, -1700), (-1724,
    380, 5593)), 3, 2, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0257 : BasePool := (.node gPool2p59_pool59_part_0255
    gPool2p59_pool59_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0258 : BasePool := (.leaf ⟨((-1631, -4492, 3400), (4340,
    1255, 3740), (-3592,
    3556, 2975)), 3, 4, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0259 : BasePool := (.leaf ⟨((2903, 5096, -40), (3304,
    -1847,
    4480), (3880, -2240,
    -3785)), 1, 4, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0260 : BasePool := (.node gPool2p59_pool59_part_0258
    gPool2p59_pool59_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0261 : BasePool := (.node gPool2p59_pool59_part_0257
    gPool2p59_pool59_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0262 : BasePool := (.leaf ⟨((1825, 3052, -4664), (2900,
    -4711, -1948),
    (-4760, -1700, -2975)), 1, 5, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0263 : BasePool := (.leaf ⟨((-45, -5610, -1710), (-5178,
    -765, 2646),
    (-2754, 1530, -4947)), 0, 2, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0264 : BasePool := (.node gPool2p59_pool59_part_0262
    gPool2p59_pool59_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0265 : BasePool := (.leaf ⟨((5735, 4, -1228), (-1060,
    -2945,
    -4960),
    (-620, 5072, -2879)), 3, 5, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0266 : BasePool := (.leaf ⟨((3047, -4196, -2740), (3196,
    4097, -2720), (3860,
    -80, 4415)), 3, 4, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0267 : BasePool := (.node gPool2p59_pool59_part_0265
    gPool2p59_pool59_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0268 : BasePool := (.node gPool2p59_pool59_part_0264
    gPool2p59_pool59_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0269 : BasePool := (.node gPool2p59_pool59_part_0261
    gPool2p59_pool59_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0270 : BasePool := (.leaf ⟨((1129, 1328, -5600), (560,
    -5705,
    -1240), (-5728, -296, -1225)), 3, 4, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0271 : BasePool := (.leaf ⟨((5757, 774, -810), (-810,
    5805,
    -210),
    (774, 318, 5805)), 0, 4, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0272 : BasePool := (.node gPool2p59_pool59_part_0270
    gPool2p59_pool59_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0273 : BasePool := (.leaf ⟨((4249, -1700, -3668), (3932,
    2975, 3176),
    (940, -4760, 3295)), 1, 2, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0274 : BasePool := (.leaf ⟨((2615, -136, -5248), (-5240,
    -425, -2600), (-320,
    5848, -311)), 1, 5, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0275 : BasePool := (.node gPool2p59_pool59_part_0273
    gPool2p59_pool59_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0276 : BasePool := (.node gPool2p59_pool59_part_0272
    gPool2p59_pool59_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0277 : BasePool := (.leaf ⟨((1985, 5120, 2060), (-1040,
    2497, -5204),
    (-5420, 1396, 1753)), 1, 5, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0278 : BasePool := (.leaf ⟨((-2719, -1892, -4840),
    (-3740,
    4505, 340), (3608,
    3244, -3295)), 3, 1, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0279 : BasePool := (.node gPool2p59_pool59_part_0277
    gPool2p59_pool59_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0280 : BasePool := (.leaf ⟨((3839, -548, 4400), (-4420,
    -935, 3740), (352,
    -5764, -1025)), 3, 1, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0281 : BasePool := (.leaf ⟨((-2585, -2980, -4340), (5180,
    -2303, -1504), (-940,
    -4496, 3647)), 3, 5, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0282 : BasePool := (.node gPool2p59_pool59_part_0280
    gPool2p59_pool59_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0283 : BasePool := (.node gPool2p59_pool59_part_0279
    gPool2p59_pool59_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0284 : BasePool := (.node gPool2p59_pool59_part_0276
    gPool2p59_pool59_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0285 : BasePool := (.node gPool2p59_pool59_part_0269
    gPool2p59_pool59_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0286 : BasePool := (.leaf ⟨((3145, -784, 4888),
    (1360, 5705, 40), (-4760, 1112, 3241)), 3, 5, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0287 : BasePool := (.leaf ⟨((-5209, 2212, 1540), (-1820,
    -415, -5560), (-1988, -5416, 1055)), 4, 4, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0288 : BasePool := (.node gPool2p59_pool59_part_0286
    gPool2p59_pool59_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0289 : BasePool := (.leaf ⟨((2975, 4216, 2788),
    (-1240, 3745, -4340), (-4900, 1612, 2791)), 4, 5, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0290 : BasePool := (.leaf ⟨((935, -1292, 5644), (2420,
    5281, 808), (-5260, 2200, 1375)), 4, 5, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0291 : BasePool := (.node gPool2p59_pool59_part_0289
    gPool2p59_pool59_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0292 : BasePool := (.node gPool2p59_pool59_part_0288
    gPool2p59_pool59_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0293 : BasePool := (.leaf ⟨((535, -2320, 5360),
    (5360, -1943, -1376), (2320, 5024, 1943)), 4, 6, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0294 : BasePool := (.leaf ⟨((1255, -1460, -5540),
    (1228, -5471, 1720), (-5596, -1528, -865)), 1, 1, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0295 : BasePool := (.node gPool2p59_pool59_part_0293
    gPool2p59_pool59_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0296 : BasePool := (.leaf ⟨((-2465, 1624,
    5068), (-4760, 1825, -2900), (-2380, -5332, 551)), 1, 6, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0297 : BasePool := (.leaf ⟨((2945, -1424, 4868),
    (4960, 1985, -2420), (-1060, 5332, 2201)), 3, 5, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0298 : BasePool := (.node gPool2p59_pool59_part_0296
    gPool2p59_pool59_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0299 : BasePool := (.node gPool2p59_pool59_part_0295
    gPool2p59_pool59_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0300 : BasePool := (.node gPool2p59_pool59_part_0292
    gPool2p59_pool59_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0301 : BasePool := (.leaf ⟨((-3785, -4120, -1760), (3560,
    -1367, -4456), (2720, -3944, 3383)), 3, 5, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0302 : BasePool := (.leaf ⟨((-535, 2896, -5072), (1360,
    5015, 2720), (5680, -928, -1129)), 4, 5, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0303 : BasePool := (.node gPool2p59_pool59_part_0301
    gPool2p59_pool59_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0304 : BasePool := (.leaf ⟨((3745, 2728, -3596), (1240,
    3871, 4228), (4340, -3460, 1895)), 1, 5, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0305 : BasePool := (.leaf ⟨((665,
    5780, 740), (2140, -935, 5380), (5420, -340, -2215)), 1, 0, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0306 : BasePool := (.node gPool2p59_pool59_part_0304
    gPool2p59_pool59_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0307 : BasePool := (.node gPool2p59_pool59_part_0303
    gPool2p59_pool59_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0308 : BasePool := (.leaf ⟨((3895, -4352, -536), (2560,
    2839, -4448), (3560, 2720, 3785)), 1, 5, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0309 : BasePool := (.leaf ⟨((1225,
    5416, 1888), (-1240, 2135, -5320), (-5600, 712, 1591)), 1, 5, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0310 : BasePool := (.node gPool2p59_pool59_part_0308
    gPool2p59_pool59_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0311 : BasePool := (.leaf ⟨((89,
    -1900, -5548), (5548, 1825, -536), (1900, -5240, 1825)), 1, 2, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0312 : BasePool := (.leaf ⟨((1375, -2356,
    -5192), (-5260, -2585, -220), (-2200, 4708, -2719)), 3, 6, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0313 : BasePool := (.node gPool2p59_pool59_part_0311
    gPool2p59_pool59_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0314 : BasePool := (.node gPool2p59_pool59_part_0310
    gPool2p59_pool59_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0315 : BasePool := (.node gPool2p59_pool59_part_0307
    gPool2p59_pool59_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0316 : BasePool := (.node gPool2p59_pool59_part_0300
    gPool2p59_pool59_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0317 : BasePool := (.node gPool2p59_pool59_part_0285
    gPool2p59_pool59_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0318 : BasePool := (.leaf ⟨((3175, 4916, 388), (2740,
    -1375,
    -5000), (-4100, 2888, -3041)), 3, 5,
    6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0319 : BasePool := (.leaf ⟨((-833, 544, -5780), (3856,
    4417,
    -140), (4340, -3820, -985)), 1, 4, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0320 : BasePool := (.node gPool2p59_pool59_part_0318
    gPool2p59_pool59_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0321 : BasePool := (.leaf ⟨((2791, 1612, 4900), (-4340,
    3745, 1240), (-2788, -4216, 2975)), 1, 4, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0322 : BasePool := (.leaf ⟨((-3815, 1540, 4180), (3740,
    4097, 1904), (-2420, 3904, -3647)), 1, 6, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0323 : BasePool := (.node gPool2p59_pool59_part_0321
    gPool2p59_pool59_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0324 : BasePool := (.node gPool2p59_pool59_part_0320
    gPool2p59_pool59_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0325 : BasePool := (.leaf ⟨((65, -4576, 3668), (5360,
    1535,
    1820), (-2380, 3332, 4199)), 1, 6, 12,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0326 : BasePool := (.leaf ⟨((1055, 4760, -3260), (-1496,
    -2975, -4828), (-5572, 1700, 679)), 2, 2, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0327 : BasePool := (.node gPool2p59_pool59_part_0325
    gPool2p59_pool59_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0328 : BasePool := (.leaf ⟨((-863, 4084, -4120), (3916,
    -2663, -3460), (-4280, -3260, -2335)), 2, 4, 12,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0329 : BasePool := (.leaf ⟨((-4385, 1684, 3512), (3860,
    2585, 3580), (-520, 4988, -3041)), 2, 5, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0330 : BasePool := (.node gPool2p59_pool59_part_0328
    gPool2p59_pool59_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0331 : BasePool := (.node gPool2p59_pool59_part_0327
    gPool2p59_pool59_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0332 : BasePool := (.node gPool2p59_pool59_part_0324
    gPool2p59_pool59_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0333 : BasePool := (.leaf ⟨((2975, -2788, 4216), (-1700,
    -5159, -2212), (4760, -100,
    -3425)), 2, 5, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0334 : BasePool := (.leaf ⟨((-4415, 532, 3824), (2380,
    -4199, 3332), (3040, 4060, 2945)),
    2, 6, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0335 : BasePool := (.node gPool2p59_pool59_part_0333
    gPool2p59_pool59_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0336 : BasePool := (.leaf ⟨((-3391, 3712, 3020), (4720,
    1985, 2860), (788, 4084, -4135)),
    3, 1, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0337 : BasePool := (.leaf ⟨((-5015, 80, 3040), (2992,
    -919,
    4960), (544, 5792, 745)), 3, 1, 18,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0338 : BasePool := (.node gPool2p59_pool59_part_0336
    gPool2p59_pool59_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0339 : BasePool := (.node gPool2p59_pool59_part_0335
    gPool2p59_pool59_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0340 : BasePool := (.leaf ⟨((-385, -5852, -64), (380,
    -89,
    5852), (-5840, 380, 385)), 3, 6,
    7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0341 : BasePool := (.leaf ⟨((1895, 164, -5548), (5540,
    -415,
    1880), (-340, -5848, -289)), 1, 5, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0342 : BasePool := (.node gPool2p59_pool59_part_0340
    gPool2p59_pool59_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0343 : BasePool := (.leaf ⟨((665, 4604, 3572), (-4060,
    2945,
    -3040), (-4180, -2128, 3521)), 1, 5, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0344 : BasePool := (.leaf ⟨((3745, -2728, -3596), (-1240,
    3871, -4228), (4340, 3460, 1895)), 3, 6, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0345 : BasePool := (.node gPool2p59_pool59_part_0343
    gPool2p59_pool59_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0346 : BasePool := (.node gPool2p59_pool59_part_0342
    gPool2p59_pool59_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0347 : BasePool := (.node gPool2p59_pool59_part_0339
    gPool2p59_pool59_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0348 : BasePool := (.node gPool2p59_pool59_part_0332
    gPool2p59_pool59_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0349 : BasePool := (.leaf ⟨((5087, -2216, -1900), (-584,
    -4513, 3700), (-2860, -3020,
    -4135)), 3, 4, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0350 : BasePool := (.leaf ⟨((89, 1900, -5548), (-5548,
    1825,
    536), (1900, 5240, 1825)),
    3, 2, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0351 : BasePool := (.node gPool2p59_pool59_part_0349
    gPool2p59_pool59_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0352 : BasePool := (.leaf ⟨((-3671, 1480, -4328), (-2872,
    -5065, 704), (-3560, 2560,
    3895)), 1, 2, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0353 : BasePool := (.leaf ⟨((-535, -2896, -5072), (-1360,
    5015, -2720), (5680, 928,
    -1129)), 2, 6, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0354 : BasePool := (.node gPool2p59_pool59_part_0352
    gPool2p59_pool59_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0355 : BasePool := (.node gPool2p59_pool59_part_0351
    gPool2p59_pool59_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0356 : BasePool := (.leaf ⟨((3479, -3472, 3200), (-4720,
    -2665, 2240),
    (128, -3904, -4375)), 1, 4, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0357 : BasePool := (.leaf ⟨((3145, -3248, -3736), (-1360,
    3689, -4352),
    (4760, 3200, 1225)), 2, 6, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0358 : BasePool := (.node gPool2p59_pool59_part_0356
    gPool2p59_pool59_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0359 : BasePool := (.leaf ⟨((-425, -3400, -4760), (-2872,
    4279,
    -2800), (5096, 2128, -1975)), 3, 1, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0360 : BasePool := (.leaf ⟨((1485, 3234, 4662), (3570,
    3213,
    -3366),
    (-4410, 3690, -1155)), 0, 5, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0361 : BasePool := (.node gPool2p59_pool59_part_0359
    gPool2p59_pool59_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0362 : BasePool := (.node gPool2p59_pool59_part_0358
    gPool2p59_pool59_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0363 : BasePool := (.node gPool2p59_pool59_part_0355
    gPool2p59_pool59_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0364 : BasePool := (.leaf ⟨((-1895, 3460, -4340),
    (-4636, 1535, 3248), (3052, 4480, 2239)), 1, 3, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0365 : BasePool := (.leaf ⟨((289, 5320, -2452), (-952,
    2465, 5236), (5780, 140, 985)), 2, 3, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0366 : BasePool := (.node gPool2p59_pool59_part_0364
    gPool2p59_pool59_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0367 : BasePool := (.leaf ⟨((4169, 3608, -2000), (-4120,
    3785, -1760), (208, 2656, 5225)), 2, 4, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0368 : BasePool := (.leaf ⟨((-1313, 2284, 5240), (-5716,
    -487,
    -1220), (-40, -5380, 2335)), 2, 4, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0369 : BasePool := (.node gPool2p59_pool59_part_0367
    gPool2p59_pool59_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0370 : BasePool := (.node gPool2p59_pool59_part_0366
    gPool2p59_pool59_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0371 : BasePool := (.leaf ⟨((3145, 616, -4912),
    (-4760, 1975, -2800), (1360, 5488, 1559)), 2, 5, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0372 : BasePool := (.leaf ⟨((-5017, 2140, 2156), (700,
    4865, -3200), (-2956, -2480, -4417)), 3, 3, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0373 : BasePool := (.node gPool2p59_pool59_part_0371
    gPool2p59_pool59_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0374 : BasePool := (.leaf ⟨((4351, -2368, -3140),
    (80, 4735, -3460), (3932, 2524, 3545)), 3, 4, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0375 : BasePool := (.leaf ⟨((-4199, 3332, 2380), (-4060,
    -2945, -3040), (-532, -3824, 4415)), 3, 4, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0376 : BasePool := (.node gPool2p59_pool59_part_0374
    gPool2p59_pool59_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0377 : BasePool := (.node gPool2p59_pool59_part_0373
    gPool2p59_pool59_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0378 : BasePool := (.node gPool2p59_pool59_part_0370
    gPool2p59_pool59_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0379 : BasePool := (.node gPool2p59_pool59_part_0363
    gPool2p59_pool59_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0380 : BasePool := (.node gPool2p59_pool59_part_0348
    gPool2p59_pool59_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0381 : BasePool := (.node gPool2p59_pool59_part_0317
    gPool2p59_pool59_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0382 : BasePool := (.leaf ⟨((4895, -2492, -2056), (1540,
    5081, -2492), (2840, 1540, 4895)), 3, 5, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0383 : BasePool := (.leaf ⟨((4735, 380, -3440), (-2140,
    4903, -2404), (2720, 3196, 4097)), 3, 6, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0384 : BasePool := (.node gPool2p59_pool59_part_0382
    gPool2p59_pool59_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0385 : BasePool := (.leaf ⟨((-4135, 2860, 3020), (-1900,
    -5087, 2216), (3700, 584, 4513)), 3, 6, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0386 : BasePool := (.leaf ⟨((-2975, -5032, 476), (-3400,
    2401, 4132), (-3740, 1820, -4135)), 4, 6, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0387 : BasePool := (.node gPool2p59_pool59_part_0385
    gPool2p59_pool59_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0388 : BasePool := (.node gPool2p59_pool59_part_0384
    gPool2p59_pool59_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0389 : BasePool := (.leaf ⟨((-4639, 452, -3560), (-3580,
    -985, 4540), (-248, 5764, 1055)), 2, 4, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0390 : BasePool := (.leaf ⟨((-2335, -40, 5380), (-296,
    -5855, -172), (5372, -340, 2329)), 2, 3, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0391 : BasePool := (.node gPool2p59_pool59_part_0389
    gPool2p59_pool59_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0392 : BasePool := (.leaf ⟨((-3905, 2156, -3808), (4340,
    1255, -3740), (-560, -5308, -2431)), 4, 6, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0393 : BasePool := (.leaf ⟨((3295, 3244, -3608), (-340,
    4505, 3740), (4840, -1892, 2719)), 1, 5, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0394 : BasePool := (.node gPool2p59_pool59_part_0392
    gPool2p59_pool59_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0395 : BasePool := (.node gPool2p59_pool59_part_0391
    gPool2p59_pool59_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0396 : BasePool := (.node gPool2p59_pool59_part_0388
    gPool2p59_pool59_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0397 : BasePool := (.leaf ⟨((985, 5764, -452), (4540,
    -1055,
    -3560), (-3580, 248, -4639)),
    1, 6, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0398 : BasePool := (.leaf ⟨((3937, -4216, 1060), (-4184,
    -4063, -620), (1180, -340, -5735)), 3, 4,
    3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0399 : BasePool := (.node gPool2p59_pool59_part_0397
    gPool2p59_pool59_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0400 : BasePool := (.leaf ⟨((5159, -1700, -2212), (-2788,
    -2975, -4216), (100, 4760, -3425)), 3,
    3, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0401 : BasePool := (.leaf ⟨((4063, 340, 4216), (-2516,
    -4505, 2788), (3400, -3740, -2975)), 1, 3, 0,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0402 : BasePool := (.node gPool2p59_pool59_part_0400
    gPool2p59_pool59_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0403 : BasePool := (.node gPool2p59_pool59_part_0399
    gPool2p59_pool59_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0404 : BasePool := (.leaf ⟨((-5527, 1664, 1040), (-1664,
    -2327, -5120), (-1040, -5120,
    2665)), 1, 1, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0405 : BasePool := (.leaf ⟨((-1921, -1360, -5372), (-128,
    5695, -1396), (5540, -340,
    -1895)), 2, 3, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0406 : BasePool := (.node gPool2p59_pool59_part_0404
    gPool2p59_pool59_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0407 : BasePool := (.leaf ⟨((-865, -3400, -4700), (-3560,
    4063, -2284), (4580,
    2516, -2663)), 2, 6, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0408 : BasePool := (.leaf ⟨((-4385, 2776, 2732), (760,
    -3425, 4700), (3820, 3868,
    2201)), 2, 6, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0409 : BasePool := (.node gPool2p59_pool59_part_0407
    gPool2p59_pool59_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0410 : BasePool := (.node gPool2p59_pool59_part_0406
    gPool2p59_pool59_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0411 : BasePool := (.node gPool2p59_pool59_part_0403
    gPool2p59_pool59_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0412 : BasePool := (.node gPool2p59_pool59_part_0396
    gPool2p59_pool59_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0413 : BasePool := (.leaf ⟨((-4583, 3356, 1460), (-3644,
    -3967, -2320), (-340, -2720, 5185)), 4, 1, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0414 : BasePool := (.leaf ⟨((4169, -3608, -2000), (4120,
    3785, 1760), (208, -2656, 5225)), 4, 1, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0415 : BasePool := (.node gPool2p59_pool59_part_0413
    gPool2p59_pool59_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0416 : BasePool := (.leaf ⟨((1759, -280, 5588), (-4088,
    3935, 1484), (-3820, -4340, 985)), 4, 3, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0417 : BasePool := (.leaf ⟨((-65, -2380, 5360), (5420,
    2023,
    964), (-2240, 4964, 2177)), 4, 5, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0418 : BasePool := (.node gPool2p59_pool59_part_0416
    gPool2p59_pool59_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0419 : BasePool := (.node gPool2p59_pool59_part_0415
    gPool2p59_pool59_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0420 : BasePool := (.leaf ⟨((2615, -2888, -4384),
    (-4280, -4009, 88), (-3040, 3160, -3895)), 3, 5, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0421 : BasePool := (.leaf ⟨((1869, 3690, 4158), (5130,
    -2835, 210), (2142, 3570, -4131)), 0, 3, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0422 : BasePool := (.node gPool2p59_pool59_part_0420
    gPool2p59_pool59_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0423 : BasePool := (.leaf ⟨((-4639, -452, -3560), (3580,
    -985, -4540), (-248, -5764, 1055)), 4, 1, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0424 : BasePool := (.leaf ⟨((5479, 1372, -1580), (-700,
    5375,
    2240), (1972, -1904, 5185)), 1, 1, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0425 : BasePool := (.node gPool2p59_pool59_part_0423
    gPool2p59_pool59_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0426 : BasePool := (.node gPool2p59_pool59_part_0422
    gPool2p59_pool59_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0427 : BasePool := (.node gPool2p59_pool59_part_0419
    gPool2p59_pool59_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0428 : BasePool := (.leaf ⟨((2431, 5308, 560),
    (3740, -1255, -4340), (-3808, 2156, -3905)), 2, 1, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0429 : BasePool := (.leaf ⟨((-1943, -3040, 4624),
    (-4000, -2615, -3400), (3824, -4280, -1207)), 3, 3, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0430 : BasePool := (.node gPool2p59_pool59_part_0428
    gPool2p59_pool59_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0431 : BasePool := (.leaf ⟨((2327, -1664,
    -5120), (1664, 5527, -1040), (5120, -1040, 2665)), 4, 1, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0432 : BasePool := (.leaf ⟨((5407, -1724,
    1480), (-1276, 857, 5660), (-1880, -5540, 415)), 1, 1, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0433 : BasePool := (.node gPool2p59_pool59_part_0431
    gPool2p59_pool59_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0434 : BasePool := (.node gPool2p59_pool59_part_0430
    gPool2p59_pool59_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0435 : BasePool := (.leaf ⟨((-3967, 3644, -2320), (-3356,
    -4583, -1460), (-2720, 340, 5185)), 1, 1, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0436 : BasePool := (.leaf ⟨((3097, 1900, -4604), (-3820,
    4385, -760), (3196, 3400, 3553)), 1, 2, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0437 : BasePool := (.node gPool2p59_pool59_part_0435
    gPool2p59_pool59_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0438 : BasePool := (.leaf ⟨((865, -5540, 1720), (-5596,
    -1255, -1228), (1528, -1460, -5471)), 1, 2, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0439 : BasePool := (.leaf ⟨((5159, -2212, 1700), (100,
    -3425, -4760), (2788, 4216, -2975)), 1, 4, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0440 : BasePool := (.node gPool2p59_pool59_part_0438
    gPool2p59_pool59_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0441 : BasePool := (.node gPool2p59_pool59_part_0437
    gPool2p59_pool59_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0442 : BasePool := (.node gPool2p59_pool59_part_0434
    gPool2p59_pool59_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0443 : BasePool := (.node gPool2p59_pool59_part_0427
    gPool2p59_pool59_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0444 : BasePool := (.node gPool2p59_pool59_part_0412
    gPool2p59_pool59_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0445 : BasePool := (.leaf ⟨((2111, 752, 5420), (2720,
    -5185,
    -340), (4748, 2636,
    -2215)), 1, 4, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0446 : BasePool := (.leaf ⟨((-4385, 3796, -872), (-340,
    935,
    5780), (3880, 4372, -479)),
    1, 5, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0447 : BasePool := (.node gPool2p59_pool59_part_0445
    gPool2p59_pool59_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0448 : BasePool := (.leaf ⟨((985, -452, 5764), (-3580,
    -4639, 248), (4540, -3560, -1055)),
    1, 5, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0449 : BasePool := (.leaf ⟨((-73, 536, -5840), (-5864,
    73,
    80), (80, 5840, 535)), 2, 1, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0450 : BasePool := (.node gPool2p59_pool59_part_0448
    gPool2p59_pool59_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0451 : BasePool := (.node gPool2p59_pool59_part_0447
    gPool2p59_pool59_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0452 : BasePool := (.leaf ⟨((2497, 1396, 5120), (5204,
    -1753, -2060), (1040, 5420, -1985)), 2, 1,
    14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0453 : BasePool := (.leaf ⟨((2135, -2680, -4760), (3512,
    -3241, 3400), (-4184, -4088, 425)), 2, 4, 4,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0454 : BasePool := (.node gPool2p59_pool59_part_0452
    gPool2p59_pool59_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0455 : BasePool := (.leaf ⟨((-4385, 1900, -3400), (-340,
    -5287, -2516), (-3880, -1684, 4063)), 2, 5,
    1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0456 : BasePool := (.leaf ⟨((-4057, 3124, -2860), (-3476,
    -193, 4720), (2420, 4960, 1985)), 3, 1, 8,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0457 : BasePool := (.node gPool2p59_pool59_part_0455
    gPool2p59_pool59_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0458 : BasePool := (.node gPool2p59_pool59_part_0454
    gPool2p59_pool59_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0459 : BasePool := (.node gPool2p59_pool59_part_0451
    gPool2p59_pool59_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0460 : BasePool := (.leaf ⟨((2839, 4352, -2720), (-2560,
    3895, 3560), (4448, -536,
    3785)), 3, 1, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0461 : BasePool := (.leaf ⟨((-863, -4084, 4120), (-3916,
    -2663, -3460), (4280, -3260,
    -2335)), 3, 1, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0462 : BasePool := (.node gPool2p59_pool59_part_0460
    gPool2p59_pool59_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0463 : BasePool := (.leaf ⟨((-4225, 4000, 740), (2032,
    1151,
    5380), (3524, 4132,
    -2215)), 3, 1, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0464 : BasePool := (.leaf ⟨((-4993, 2800, -1276), (3040,
    4865, -1220), (476, -1700,
    -5593)), 3, 3, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0465 : BasePool := (.node gPool2p59_pool59_part_0463
    gPool2p59_pool59_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0466 : BasePool := (.node gPool2p59_pool59_part_0462
    gPool2p59_pool59_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0467 : BasePool := (.leaf ⟨((-3145, 1360, 4760), (-3248,
    3689, -3200),
    (-3736, -4352, -1225)), 3, 4, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0468 : BasePool := (.leaf ⟨((1375, 4916, -2888), (-2740,
    3175, 4100),
    (5000, 388, 3041)), 3, 6, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0469 : BasePool := (.node gPool2p59_pool59_part_0467
    gPool2p59_pool59_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0470 : BasePool := (.leaf ⟨((5081, 1708, 2380), (-2380,
    5185, 1360),
    (-1708, -2144, 5185)), 4, 1, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0471 : BasePool := (.leaf ⟨((-385, -380, -5840), (5852,
    -89,
    -380), (-64,
    -5852, 385)), 4, 1, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0472 : BasePool := (.node gPool2p59_pool59_part_0470
    gPool2p59_pool59_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0473 : BasePool := (.node gPool2p59_pool59_part_0469
    gPool2p59_pool59_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0474 : BasePool := (.node gPool2p59_pool59_part_0466
    gPool2p59_pool59_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0475 : BasePool := (.node gPool2p59_pool59_part_0459
    gPool2p59_pool59_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0476 : BasePool := (.leaf ⟨((-2177, 2240, 4964),
    (-5360, 65, -2380), (-964, -5420, 2023)), 4, 2, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0477 : BasePool := (.leaf ⟨((3935, 2380, 3640), (-2380,
    5287, -884), (-3640, -884, 4513)), 4, 5, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0478 : BasePool := (.node gPool2p59_pool59_part_0476
    gPool2p59_pool59_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0479 : BasePool := (.leaf ⟨((5215, 1496, 2228), (-1240,
    -2975, 4900), (2380, -4828, -2329)), 4, 5, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0480 : BasePool := (.leaf ⟨((-1955, -5198, -1886), (3910,
    115,
    -4370), (3910, -2714, 3427)), 1, 6, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0481 : BasePool := (.node gPool2p59_pool59_part_0479
    gPool2p59_pool59_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0482 : BasePool := (.node gPool2p59_pool59_part_0478
    gPool2p59_pool59_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0483 : BasePool := (.leaf ⟨((5665, -1160, 980),
    (1160, 863, -5684), (980, 5684, 1063)), 2, 6, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0484 : BasePool := (.leaf ⟨((5287, 2060, 1484), (-2380,
    5215, 1240), (-884, -1720, 5537)), 4, 3, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0485 : BasePool := (.node gPool2p59_pool59_part_0483
    gPool2p59_pool59_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0486 : BasePool := (.leaf ⟨((-3895, -3040, -3160),
    (-4384, 2615, 2888), (-88, 4280, -4009)), 1, 2, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0487 : BasePool := (.leaf ⟨((-2431, 1508, 5120), (-4420,
    2585, -2860), (-2992, -5044, 65)), 1, 4, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0488 : BasePool := (.node gPool2p59_pool59_part_0486
    gPool2p59_pool59_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0489 : BasePool := (.node gPool2p59_pool59_part_0485
    gPool2p59_pool59_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0490 : BasePool := (.node gPool2p59_pool59_part_0482
    gPool2p59_pool59_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0491 : BasePool := (.leaf ⟨((1225, 1888,
    5416), (-5600, 1591, 712), (-1240, -5320, 2135)), 1, 6, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0492 : BasePool := (.leaf ⟨((-1591, 5600, 712),
    (-1888, -1225, 5416), (5320, 1240, 2135)), 2, 2, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0493 : BasePool := (.node gPool2p59_pool59_part_0491
    gPool2p59_pool59_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0494 : BasePool := (.leaf ⟨((2273, -2936,
    -4540), (-536, -5023, 2980), (-5380, -740, -2215)), 3, 1, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0495 : BasePool := (.leaf ⟨((2849, 2968,
    -4180), (2840, -4895, -1540), (-4268, -1276, -3815)), 3, 4, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0496 : BasePool := (.node gPool2p59_pool59_part_0494
    gPool2p59_pool59_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0497 : BasePool := (.node gPool2p59_pool59_part_0493
    gPool2p59_pool59_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0498 : BasePool := (.leaf ⟨((1895, -4340, 3460), (-3596,
    -3745, -2728), (4228, -1240, -3871)), 4, 2, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0499 : BasePool := (.leaf ⟨((5503, 896, 1820), (-1904,
    4097,
    3740), (-700, -4100, 4135)), 4, 4, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0500 : BasePool := (.node gPool2p59_pool59_part_0498
    gPool2p59_pool59_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0501 : BasePool := (.leaf ⟨((535, -3568, -4624), (4720,
    2999, -1768), (3440, -3560, 3145)), 4, 5, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0502 : BasePool := (.leaf ⟨((-3169, 4708, -1480), (-1180,
    985, 5660), (4792, 3356, 415)), 3, 1, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0503 : BasePool := (.node gPool2p59_pool59_part_0501
    gPool2p59_pool59_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0504 : BasePool := (.node gPool2p59_pool59_part_0500
    gPool2p59_pool59_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0505 : BasePool := (.node gPool2p59_pool59_part_0497
    gPool2p59_pool59_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0506 : BasePool := (.node gPool2p59_pool59_part_0490
    gPool2p59_pool59_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0507 : BasePool := (.node gPool2p59_pool59_part_0475
    gPool2p59_pool59_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0508 : BasePool := (.node gPool2p59_pool59_part_0444
    gPool2p59_pool59_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0509 : BasePool := (.node gPool2p59_pool59_part_0381
    gPool2p59_pool59_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59_part_0510 : BasePool := (.node gPool2p59_pool59_part_0254
    gPool2p59_pool59_part_0509)

/-- Generated certificate root. -/
noncomputable def pool59 : BasePool := gPool2p59_pool59_part_0510

theorem pool59_ok : poolValid 17 23 dirs17 dirs23 pool59 = true := by
  decide +kernel

end Sun273568.Quad.Geo2
