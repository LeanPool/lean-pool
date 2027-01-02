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
noncomputable abbrev gPool2p59_pool59Part0000 : BasePool := (.leaf ⟨((5215, -2228, 1496), (-2380,
    -2329, 4828), (-1240, -4900, -2975)), 2, 5, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0001 : BasePool := (.leaf ⟨((-665, 5620, -1540), (5780,
    833,
    544), (740, -1456, -5633)), 2, 5, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0002 : BasePool := (.node gPool2p59_pool59Part0000
    gPool2p59_pool59Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0003 : BasePool := (.leaf ⟨((-865, -5464, 1948), (-3560,
    -1055,
    -4540), (4580, -1852, -3161)), 2, 5, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0004 : BasePool := (.leaf ⟨((-217, 5644, -1580), (-5356,
    -833,
    -2240), (-2380, 1360, 5185)), 4, 1, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0005 : BasePool := (.node gPool2p59_pool59Part0003
    gPool2p59_pool59Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0006 : BasePool := (.node gPool2p59_pool59Part0002
    gPool2p59_pool59Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0007 : BasePool := (.leaf ⟨((3895, -3040, -3160),
    (-1312, -4841, 3040), (-4184, -1312, -3895)), 4, 1, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0008 : BasePool := (.leaf ⟨((799, 4760, 3332), (-5768,
    1055, -124), (-700, -3260, 4825)), 4, 2, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0009 : BasePool := (.node gPool2p59_pool59Part0007
    gPool2p59_pool59Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0010 : BasePool := (.leaf ⟨((-2135, 5000, -2200),
    (-5320, -1367, 2056), (1240, 2744, 5033)), 4, 6, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0011 : BasePool := (.leaf ⟨((-415, -5560, -1820),
    (-5416, 1055, -1988), (2212, 1540, -5209)), 2, 2, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0012 : BasePool := (.node gPool2p59_pool59Part0010
    gPool2p59_pool59Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0013 : BasePool := (.node gPool2p59_pool59Part0009
    gPool2p59_pool59Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0014 : BasePool := (.node gPool2p59_pool59Part0006
    gPool2p59_pool59Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0015 : BasePool := (.leaf ⟨((-2061, -5490, 102), (5310,
    -1965, 1530), (-1398, 630, 5661)), 0, 2, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0016 : BasePool := (.leaf ⟨((1537,
    -3580, -4384), (-5660, -985, -1180), (-16, 4540, -3713)), 4, 2, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0017 : BasePool := (.node gPool2p59_pool59Part0015
    gPool2p59_pool59Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0018 : BasePool := (.leaf ⟨((1975, -4760, -2800), (-5096,
    -425, -2872), (2128, 3400, -4279)), 2, 3, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0019 : BasePool := (.leaf ⟨((-353, 5800, -796), (-1720,
    -865, -5540), (-5596, -100, 1753)), 2, 3, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0020 : BasePool := (.node gPool2p59_pool59Part0018
    gPool2p59_pool59Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0021 : BasePool := (.node gPool2p59_pool59Part0017
    gPool2p59_pool59Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0022 : BasePool := (.leaf ⟨((-4513, -584, 3700), (-2216,
    5087, -1900), (-3020, -2860, -4135)), 4, 1, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0023 : BasePool := (.leaf ⟨((-2585, -3332, -4076),
    (-5180,
    799, 2632), (-940, 4760, -3295)), 1, 5, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0024 : BasePool := (.node gPool2p59_pool59Part0022
    gPool2p59_pool59Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0025 : BasePool := (.leaf ⟨((-4865, -3200, 700), (2480,
    -4417, -2956), (2140, -2156, 5017)), 1, 5, 16,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0026 : BasePool := (.leaf ⟨((2585, -5236, -548), (-4340,
    -2465, 3080), (-2980, -952, -4961)), 2, 5, 2,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0027 : BasePool := (.node gPool2p59_pool59Part0025
    gPool2p59_pool59Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0028 : BasePool := (.node gPool2p59_pool59Part0024
    gPool2p59_pool59Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0029 : BasePool := (.node gPool2p59_pool59Part0021
    gPool2p59_pool59Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0030 : BasePool := (.node gPool2p59_pool59Part0014
    gPool2p59_pool59Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0031 : BasePool := (.leaf ⟨((5815, -656, -392), (560,
    5705,
    -1240), (520,
    1192, 5719)), 1, 6, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0032 : BasePool := (.leaf ⟨((1207, 1360, 5576), (5680,
    535,
    -1360), (-824, 5680,
    -1207)), 2, 2, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0033 : BasePool := (.node gPool2p59_pool59Part0031
    gPool2p59_pool59Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0034 : BasePool := (.leaf ⟨((2329, -2380, -4828), (-2828,
    3935, -3304), (4580,
    3640, 415)), 4, 2, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0035 : BasePool := (.leaf ⟨((-5449, -2032, -760), (-80,
    -1865, 5560), (-2168, 5176,
    1705)), 1, 1, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0036 : BasePool := (.node gPool2p59_pool59Part0034
    gPool2p59_pool59Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0037 : BasePool := (.node gPool2p59_pool59Part0033
    gPool2p59_pool59Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0038 : BasePool := (.leaf ⟨((-2657, 5224, 220), (-5176,
    -2593, -940),
    (-740, -620, 5785)), 1, 1, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0039 : BasePool := (.leaf ⟨((-2537, -3440, -4016), (4720,
    535, -3440), (2384,
    -4720, 2537)), 1, 2, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0040 : BasePool := (.node gPool2p59_pool59Part0038
    gPool2p59_pool59Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0041 : BasePool := (.leaf ⟨((-4505, -2060, -3140), (2516,
    1985, -4912),
    (2788, -5120, -641)), 1, 2, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0042 : BasePool := (.leaf ⟨((-2177, -2240, -4964), (5360,
    65, -2380), (964,
    -5420, 2023)), 1, 3, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0043 : BasePool := (.node gPool2p59_pool59Part0041
    gPool2p59_pool59Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0044 : BasePool := (.node gPool2p59_pool59Part0040
    gPool2p59_pool59Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0045 : BasePool := (.node gPool2p59_pool59Part0037
    gPool2p59_pool59Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0046 : BasePool := (.leaf ⟨((2465, 4340, 3080), (5236,
    -2585, -548), (952, 2980, -4961)), 1, 3, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0047 : BasePool := (.leaf ⟨((985, -5660, -1180), (-3356,
    415,
    -4792), (4708, 1480, -3169)), 2, 3, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0048 : BasePool := (.node gPool2p59_pool59Part0046
    gPool2p59_pool59Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0049 : BasePool := (.leaf ⟨((1375, 2356, 5192), (5260,
    -2585, -220), (2200, 4708, -2719)), 2, 6, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0050 : BasePool := (.leaf ⟨((4735, -380, 3440), (2140,
    4903,
    -2404), (-2720, 3196, 4097)), 2, 6, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0051 : BasePool := (.node gPool2p59_pool59Part0049
    gPool2p59_pool59Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0052 : BasePool := (.node gPool2p59_pool59Part0048
    gPool2p59_pool59Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0053 : BasePool := (.leaf ⟨((1535, 4480, 3460),
    (-3248, -2239, 4340), (4636, -3052, 1895)), 4, 1, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0054 : BasePool := (.leaf ⟨((-193, -5780, 976), (3020,
    -935, -4940), (5024, 340, 3007)), 4, 2, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0055 : BasePool := (.node gPool2p59_pool59Part0053
    gPool2p59_pool59Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0056 : BasePool := (.leaf ⟨((3943, 4340, -124), (-4340,
    3935, -280), (-124, 280, 5857)), 4, 3, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0057 : BasePool := (.leaf ⟨((985, 5780, 140), (-4340,
    833,
    -3856),
    (-3820, 544, 4417)), 4, 5, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0058 : BasePool := (.node gPool2p59_pool59Part0056
    gPool2p59_pool59Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0059 : BasePool := (.node gPool2p59_pool59Part0055
    gPool2p59_pool59Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0060 : BasePool := (.node gPool2p59_pool59Part0052
    gPool2p59_pool59Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0061 : BasePool := (.node gPool2p59_pool59Part0045
    gPool2p59_pool59Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0062 : BasePool := (.node gPool2p59_pool59Part0030
    gPool2p59_pool59Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0063 : BasePool := (.leaf ⟨((1225,
    -5416, -1888), (1240, 2135, -5320), (5600, 712, 1591)), 4, 5, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0064 : BasePool := (.leaf ⟨((-935, -5764,
    548), (3740, -1025, -4400), (4420, -352, 3839)), 4, 5, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0065 : BasePool := (.node gPool2p59_pool59Part0063
    gPool2p59_pool59Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0066 : BasePool := (.leaf ⟨((-4505,
    -3748, 236), (-3740, 4511, 248), (-340, 40, -5855)), 4, 5, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0067 : BasePool := (.leaf ⟨((-3815, -1540,
    -4180), (-3740, 4097, 1904), (2420, 3904, -3647)), 4, 6, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0068 : BasePool := (.node gPool2p59_pool59Part0066
    gPool2p59_pool59Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0069 : BasePool := (.node gPool2p59_pool59Part0065
    gPool2p59_pool59Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0070 : BasePool := (.leaf ⟨((5479, 1972, 700), (1580,
    -5185,
    2240), (1372, -1904, -5375)), 1, 1, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0071 : BasePool := (.leaf ⟨((-425,
    5752, -1064), (-3400, -1111, -4648), (-4760, 280, 3415)), 1, 5, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0072 : BasePool := (.node gPool2p59_pool59Part0070
    gPool2p59_pool59Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0073 : BasePool := (.leaf ⟨((4097, 2720, 3196), (80,
    4415,
    -3860), (-4196, 2740, 3047)), 2, 2, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0074 : BasePool := (.leaf ⟨((-3479,
    128, -4720), (3200, 4375, -2240), (3472, -3904, -2665)), 4, 1, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0075 : BasePool := (.node gPool2p59_pool59Part0073
    gPool2p59_pool59Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0076 : BasePool := (.node gPool2p59_pool59Part0072
    gPool2p59_pool59Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0077 : BasePool := (.node gPool2p59_pool59Part0069
    gPool2p59_pool59Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0078 : BasePool := (.leaf ⟨((-1601, 3532, 4400), (-340,
    4505, -3740), (-5632, -1276, -1025)), 2, 1, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0079 : BasePool := (.leaf ⟨((1375, 5644, 808), (5260,
    -935,
    -2420), (-2200, 1292, -5281)), 1, 6, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0080 : BasePool := (.node gPool2p59_pool59Part0078
    gPool2p59_pool59Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0081 : BasePool := (.leaf ⟨((-407, -560, -5824), (560,
    -5815, 520), (-5824, -520, 457)), 2, 3, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0082 : BasePool := (.leaf ⟨((3295, -3608, 3244), (4840,
    2719, -1892), (-340, 3740, 4505)), 1, 6, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0083 : BasePool := (.node gPool2p59_pool59Part0081
    gPool2p59_pool59Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0084 : BasePool := (.node gPool2p59_pool59Part0080
    gPool2p59_pool59Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0085 : BasePool := (.leaf ⟨((3415, 280, 4760), (-280,
    -5833,
    544), (4760, -544, -3383)), 2, 6, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0086 : BasePool := (.leaf ⟨((4639, 3460, 952), (1148,
    -2905,
    4964), (3400, -3740, -2975)), 1, 2, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0087 : BasePool := (.node gPool2p59_pool59Part0085
    gPool2p59_pool59Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0088 : BasePool := (.leaf ⟨((1759, 280, -5588), (4088,
    3935,
    1484), (3820, -4340, 985)), 1, 2, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0089 : BasePool := (.leaf ⟨((2623, 5236, -320), (4436,
    -2023, 3260), (2800, -1700, -4865)), 1, 4, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0090 : BasePool := (.node gPool2p59_pool59Part0088
    gPool2p59_pool59Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0091 : BasePool := (.node gPool2p59_pool59Part0087
    gPool2p59_pool59Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0092 : BasePool := (.node gPool2p59_pool59Part0084
    gPool2p59_pool59Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0093 : BasePool := (.node gPool2p59_pool59Part0077
    gPool2p59_pool59Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0094 : BasePool := (.leaf ⟨((-2465, 5320, -140), (952,
    289,
    -5780), (-5236, -2452, -985)),
    1, 4, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0095 : BasePool := (.leaf ⟨((-457, 5624, 1600), (-2824,
    1193, -5000), (-5120, -1160, 2615)), 2, 1,
    15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0096 : BasePool := (.node gPool2p59_pool59Part0094
    gPool2p59_pool59Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0097 : BasePool := (.leaf ⟨((-1921, -2980, 4672), (5372,
    -2215, 796), (1360, 4540, 3455)), 2, 2,
    18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0098 : BasePool := (.leaf ⟨((-961, 4448, 3700), (-3440,
    -3455, 3260), (4652, -1636, 3175)), 2, 4, 5,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0099 : BasePool := (.node gPool2p59_pool59Part0097
    gPool2p59_pool59Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0100 : BasePool := (.node gPool2p59_pool59Part0096
    gPool2p59_pool59Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0101 : BasePool := (.leaf ⟨((-2585, 4420, -2860), (4420,
    3553, 1496), (2860, -1496, -4897)),
    2, 6, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0102 : BasePool := (.leaf ⟨((799, 3332, -4760), (5180,
    -2585, -940), (-2632, -4076, -3295)), 3, 1,
    15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0103 : BasePool := (.node gPool2p59_pool59Part0101
    gPool2p59_pool59Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0104 : BasePool := (.leaf ⟨((-4385, -760, 3820), (-2776,
    -3425, -3868), (2732, -4700, 2201)), 3,
    2, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0105 : BasePool := (.leaf ⟨((2999, 1768, -4720), (-3560,
    -3145, -3440), (-3568, 4624, -535)), 3, 4, 2,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0106 : BasePool := (.node gPool2p59_pool59Part0104
    gPool2p59_pool59Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0107 : BasePool := (.node gPool2p59_pool59Part0103
    gPool2p59_pool59Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0108 : BasePool := (.node gPool2p59_pool59Part0100
    gPool2p59_pool59Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0109 : BasePool := (.leaf ⟨((-2201, 4868, -2420), (-1060,
    -2945, -4960), (-5332,
    -1424, 1985)), 3, 4, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0110 : BasePool := (.leaf ⟨((-457, -5624, -1600), (2824,
    1193, -5000), (5120, -1160,
    2615)), 3, 4, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0111 : BasePool := (.node gPool2p59_pool59Part0109
    gPool2p59_pool59Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0112 : BasePool := (.leaf ⟨((3479, 3472, -3200), (4720,
    -2665, 2240), (-128,
    -3904, -4375)), 4, 1, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0113 : BasePool := (.leaf ⟨((-1193, 5624, 1160), (2824,
    -457, 5120), (5000, 1600,
    -2615)), 4, 4, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0114 : BasePool := (.node gPool2p59_pool59Part0112
    gPool2p59_pool59Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0115 : BasePool := (.node gPool2p59_pool59Part0111
    gPool2p59_pool59Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0116 : BasePool := (.leaf ⟨((1865, 3272, -4496), (-1480,
    -4279, -3728),
    (-5360, 2320, -535)), 2, 6, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0117 : BasePool := (.leaf ⟨((2999, 4720, -1768), (-3568,
    535, -4624), (-3560,
    3440, 3145)), 3, 2, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0118 : BasePool := (.node gPool2p59_pool59Part0116
    gPool2p59_pool59Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0119 : BasePool := (.leaf ⟨((-2615, -1160, -5120), (2936,
    -5065, -352),
    (-4352, -2720, 2839)), 1, 2, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0120 : BasePool := (.leaf ⟨((-2615, -5120, 1160), (-1600,
    -457, -5624),
    (5000, -2824, -1193)), 2, 6, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0121 : BasePool := (.node gPool2p59_pool59Part0119
    gPool2p59_pool59Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0122 : BasePool := (.node gPool2p59_pool59Part0118
    gPool2p59_pool59Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0123 : BasePool := (.node gPool2p59_pool59Part0115
    gPool2p59_pool59Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0124 : BasePool := (.node gPool2p59_pool59Part0108
    gPool2p59_pool59Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0125 : BasePool := (.node gPool2p59_pool59Part0093
    gPool2p59_pool59Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0126 : BasePool := (.node gPool2p59_pool59Part0062
    gPool2p59_pool59Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0127 : BasePool := (.leaf ⟨((289, 2452, -5320), (5780,
    -985,
    -140), (-952, -5236, -2465)), 2, 1, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0128 : BasePool := (.leaf ⟨((665,
    -3572, -4604), (4180, 3521, -2128), (4060, -3040, 2945)), 4, 6, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0129 : BasePool := (.node gPool2p59_pool59Part0127
    gPool2p59_pool59Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0130 : BasePool := (.leaf ⟨((799,
    -4760, 3332), (-2632, -3295, -4076), (5180, -940, -2585)), 2, 2, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0131 : BasePool := (.leaf ⟨((-4993,
    -3076, -80), (-2524, 4007, 3460), (-1760, 2980, -4735)), 2, 4, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0132 : BasePool := (.node gPool2p59_pool59Part0130
    gPool2p59_pool59Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0133 : BasePool := (.node gPool2p59_pool59Part0129
    gPool2p59_pool59Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0134 : BasePool := (.leaf ⟨((5325, 2250, 990), (2394,
    -5283,
    -870), (558, 1194, -5715)), 0, 1, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0135 : BasePool := (.leaf ⟨((-3651,
    810, -4518), (4230, 2835, -2910), (1782, -5070, -2349)), 0, 2, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0136 : BasePool := (.node gPool2p59_pool59Part0134
    gPool2p59_pool59Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0137 : BasePool := (.leaf ⟨((-45,
    5610, 1710), (5178, -765, 2646), (2754, 1530, -4947)), 0, 3, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0138 : BasePool := (.leaf ⟨((-1629, 522,
    -5610), (-3978, 4029, 1530), (3990, 4230, -765)), 0, 4, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0139 : BasePool := (.node gPool2p59_pool59Part0137
    gPool2p59_pool59Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0140 : BasePool := (.node gPool2p59_pool59Part0136
    gPool2p59_pool59Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0141 : BasePool := (.node gPool2p59_pool59Part0133
    gPool2p59_pool59Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0142 : BasePool := (.leaf ⟨((5089, -1148, 2680), (1220,
    5735, 140), (-2648, 436, 5215)), 1, 1, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0143 : BasePool := (.leaf ⟨((5087,
    -1480, 2516), (1480, 5665, 340), (-2516, 340, 5287)), 1, 2, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0144 : BasePool := (.node gPool2p59_pool59Part0142
    gPool2p59_pool59Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0145 : BasePool := (.leaf ⟨((5695,
    1360, 340), (1376, -5695, -268), (268, 340, -5849)), 1, 3, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0146 : BasePool := (.leaf ⟨((-1831, -5500,
    -892), (4708, -1025, -3344), (2980, -1760, 4735)), 1, 3, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0147 : BasePool := (.node gPool2p59_pool59Part0145
    gPool2p59_pool59Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0148 : BasePool := (.node gPool2p59_pool59Part0144
    gPool2p59_pool59Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0149 : BasePool := (.leaf ⟨((-5215, -2380, -1240), (2228,
    -2329, -4900), (1496, -4828, 2975)), 1, 4, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0150 : BasePool := (.leaf ⟨((3391, -1088, 4660), (-1360,
    -5695, -340), (4588, -884, -3545)), 1, 4, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0151 : BasePool := (.node gPool2p59_pool59Part0149
    gPool2p59_pool59Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0152 : BasePool := (.leaf ⟨((-3607, -4624, 80), (-1424,
    1207, 5560), (-4400, 3400, -1865)), 1, 4, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0153 : BasePool := (.leaf ⟨((799, -3332, -4760), (700,
    4825,
    -3260), (5768, -124, 1055)), 1, 4, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0154 : BasePool := (.node gPool2p59_pool59Part0152
    gPool2p59_pool59Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0155 : BasePool := (.node gPool2p59_pool59Part0151
    gPool2p59_pool59Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0156 : BasePool := (.node gPool2p59_pool59Part0148
    gPool2p59_pool59Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0157 : BasePool := (.node gPool2p59_pool59Part0141
    gPool2p59_pool59Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0158 : BasePool := (.leaf ⟨((2465, 3080, 4340), (952,
    -4961,
    2980), (5236, -548, -2585)), 1,
    4, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0159 : BasePool := (.leaf ⟨((479, -5528, -1900), (-5000,
    -1375, 2740), (-3028, 1396, -4825)), 3, 1,
    14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0160 : BasePool := (.node gPool2p59_pool59Part0158
    gPool2p59_pool59Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0161 : BasePool := (.leaf ⟨((1559, 1360, -5488), (-4912,
    3145, -616), (2800, 4760, 1975)), 3, 2,
    2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0162 : BasePool := (.leaf ⟨((-1433, -5380, -1844), (5660,
    -1535, 80), (-556, -1760, 5567)), 3, 2, 8,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0163 : BasePool := (.node gPool2p59_pool59Part0161
    gPool2p59_pool59Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0164 : BasePool := (.node gPool2p59_pool59Part0160
    gPool2p59_pool59Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0165 : BasePool := (.leaf ⟨((-1447, 3196, 4700), (-3196,
    3553, -3400), (-4700, -3400, 865)),
    3, 4, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0166 : BasePool := (.leaf ⟨((3127, -136, 4960), (2936,
    4777,
    -1720), (-4000, 3400, 2615)), 3, 4, 3,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0167 : BasePool := (.node gPool2p59_pool59Part0165
    gPool2p59_pool59Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0168 : BasePool := (.leaf ⟨((-3383, -4456, -1760), (3944,
    -1367, -4120), (2720, -3560, 3785)), 3, 4,
    17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0169 : BasePool := (.leaf ⟨((-665, -3052, -4964), (-5780,
    -289, 952), (-740, 5000, -2975)), 3, 6, 1,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0170 : BasePool := (.node gPool2p59_pool59Part0168
    gPool2p59_pool59Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0171 : BasePool := (.node gPool2p59_pool59Part0167
    gPool2p59_pool59Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0172 : BasePool := (.node gPool2p59_pool59Part0164
    gPool2p59_pool59Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0173 : BasePool := (.leaf ⟨((1375, 5528, 1396), (-5000,
    479,
    3028), (2740, -1900,
    4825)), 3, 6, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0174 : BasePool := (.leaf ⟨((-193, 976, -5780), (5024,
    3007,
    340), (3020, -4940, -935)), 4,
    1, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0175 : BasePool := (.node gPool2p59_pool59Part0173
    gPool2p59_pool59Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0176 : BasePool := (.leaf ⟨((1255, 5540, 1460), (-388,
    -1409, 5680), (5716, -1312, 65)), 4, 1,
    5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0177 : BasePool := (.leaf ⟨((2273, 964, 5320), (2564,
    -5273,
    -140), (4760, 2380, -2465)), 4, 1, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0178 : BasePool := (.node gPool2p59_pool59Part0176
    gPool2p59_pool59Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0179 : BasePool := (.node gPool2p59_pool59Part0175
    gPool2p59_pool59Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0180 : BasePool := (.leaf ⟨((-3145, 1360, -4760), (4912,
    1559, -2800), (616, -5488, -1975)), 4, 4,
    7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0181 : BasePool := (.leaf ⟨((3937, -1060, 4216), (1180,
    5735, 340), (-4184, 620, 4063)), 3, 2, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0182 : BasePool := (.node gPool2p59_pool59Part0180
    gPool2p59_pool59Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0183 : BasePool := (.leaf ⟨((3041, 3580, 3512), (4988,
    -2585, -1684), (520, 3860, -4385)), 3, 3, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0184 : BasePool := (.leaf ⟨((863, -1160, 5684), (1160,
    5665,
    980), (-5684, 980, 1063)), 3, 2, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0185 : BasePool := (.node gPool2p59_pool59Part0183
    gPool2p59_pool59Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0186 : BasePool := (.node gPool2p59_pool59Part0182
    gPool2p59_pool59Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0187 : BasePool := (.node gPool2p59_pool59Part0179
    gPool2p59_pool59Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0188 : BasePool := (.node gPool2p59_pool59Part0172
    gPool2p59_pool59Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0189 : BasePool := (.node gPool2p59_pool59Part0157
    gPool2p59_pool59Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0190 : BasePool := (.leaf ⟨((65, 5120, -2860), (-2992,
    -2431, -4420), (-5044, 1508,
    2585)), 1, 1, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0191 : BasePool := (.leaf ⟨((-1409, 388, 5680), (-5540,
    1255, -1460), (-1312, -5716, 65)),
    1, 1, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0192 : BasePool := (.node gPool2p59_pool59Part0190
    gPool2p59_pool59Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0193 : BasePool := (.leaf ⟨((2903, -5096, -40), (-3304,
    -1847, -4480), (3880, 2240,
    -3785)), 3, 1, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0194 : BasePool := (.leaf ⟨((-3895, -3160, -3040), (88,
    4009, -4280), (4384, -2888,
    -2615)), 1, 1, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0195 : BasePool := (.node gPool2p59_pool59Part0193
    gPool2p59_pool59Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0196 : BasePool := (.node gPool2p59_pool59Part0192
    gPool2p59_pool59Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0197 : BasePool := (.leaf ⟨((1129, -1328, -5600), (-560,
    -5705, 1240),
    (-5728, 296, -1225)), 1, 1, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0198 : BasePool := (.leaf ⟨((-2777, 4564, -2420), (-5164,
    -2527, 1160),
    (-140, 2680, 5215)), 1, 1, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0199 : BasePool := (.node gPool2p59_pool59Part0197
    gPool2p59_pool59Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0200 : BasePool := (.leaf ⟨((-425, 5800, 760), (5848,
    439,
    -80), (-136,
    752, -5815)), 1, 1, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0201 : BasePool := (.leaf ⟨((5479, 700, 1972), (-1372,
    5375,
    1904), (-1580, -2240,
    5185)), 1, 2, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0202 : BasePool := (.node gPool2p59_pool59Part0200
    gPool2p59_pool59Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0203 : BasePool := (.node gPool2p59_pool59Part0199
    gPool2p59_pool59Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0204 : BasePool := (.node gPool2p59_pool59Part0196
    gPool2p59_pool59Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0205 : BasePool := (.leaf ⟨((-3545, 2524, -3932), (-3460,
    -4735,
    80), (-3140, 2368, 4351)), 1, 6, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0206 : BasePool := (.leaf ⟨((991, 5588, 1480), (5780,
    -935,
    -340),
    (-88, 1516, -5665)), 3, 1, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0207 : BasePool := (.node gPool2p59_pool59Part0205
    gPool2p59_pool59Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0208 : BasePool := (.leaf ⟨((-1057, 3976, -4180), (1976,
    -3743,
    -4060), (-5420, -2140, -665)), 3, 4, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0209 : BasePool := (.leaf ⟨((2465, 2380, 4760), (4340,
    2137,
    -3316),
    (-3080, 4916, -863)), 3, 6, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0210 : BasePool := (.node gPool2p59_pool59Part0208
    gPool2p59_pool59Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0211 : BasePool := (.node gPool2p59_pool59Part0207
    gPool2p59_pool59Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0212 : BasePool := (.leaf ⟨((5281, -2420, 808), (1292,
    935,
    -5644), (2200, 5260, 1375)), 1, 2, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0213 : BasePool := (.leaf ⟨((-737, -2216, 5380), (-3784,
    -3937,
    -2140), (4420, -3740, -935)), 1, 1, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0214 : BasePool := (.node gPool2p59_pool59Part0212
    gPool2p59_pool59Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0215 : BasePool := (.leaf ⟨((2329, -2828, -4580), (2380,
    -3935, 3640), (-4828, -3304, -415)), 1, 1, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0216 : BasePool := (.leaf ⟨((-3329, -1220, 4672), (-4828,
    935, -3196), (-80, -5660, -1535)), 1, 3, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0217 : BasePool := (.node gPool2p59_pool59Part0215
    gPool2p59_pool59Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0218 : BasePool := (.node gPool2p59_pool59Part0214
    gPool2p59_pool59Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0219 : BasePool := (.node gPool2p59_pool59Part0211
    gPool2p59_pool59Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0220 : BasePool := (.node gPool2p59_pool59Part0204
    gPool2p59_pool59Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0221 : BasePool := (.leaf ⟨((3127, 136, -4960), (-2936,
    4777, -1720), (4000, 3400, 2615)), 2, 1, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0222 : BasePool := (.leaf ⟨((1631,
    -3592, -4340), (3400, -2975, 3740), (-4492, -3556, 1255)), 2, 1, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0223 : BasePool := (.node gPool2p59_pool59Part0221
    gPool2p59_pool59Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0224 : BasePool := (.leaf ⟨((2201, -5332, 1060), (-2420,
    -1985, -4960), (4868, 1424, -2945)), 2, 1, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0225 : BasePool := (.leaf ⟨((2999, -4720, 1768), (3568,
    535,
    -4624), (3560, 3440, 3145)), 2, 3, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0226 : BasePool := (.node gPool2p59_pool59Part0224
    gPool2p59_pool59Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0227 : BasePool := (.node gPool2p59_pool59Part0223
    gPool2p59_pool59Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0228 : BasePool := (.leaf ⟨((5087, 1480, 2516), (-1480,
    5665, -340), (-2516, -340, 5287)), 3, 2, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0229 : BasePool := (.leaf ⟨((-457, 1600, 5624), (5120,
    -2615, 1160), (2824, 5000, -1193)), 3, 2, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0230 : BasePool := (.node gPool2p59_pool59Part0228
    gPool2p59_pool59Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0231 : BasePool := (.leaf ⟨((833, 1360, -5644), (2240,
    5185,
    1580), (5356, -2380, 217)), 3, 3, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0232 : BasePool := (.leaf ⟨((1825,
    2900, -4760), (3052, -4711, -1700), (-4664, -1948, -2975)), 3, 4, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0233 : BasePool := (.node gPool2p59_pool59Part0231
    gPool2p59_pool59Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0234 : BasePool := (.node gPool2p59_pool59Part0230
    gPool2p59_pool59Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0235 : BasePool := (.node gPool2p59_pool59Part0227
    gPool2p59_pool59Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0236 : BasePool := (.leaf ⟨((3161, 52, 4940), (4940, -95,
    -3160), (52, 5864, -95)), 3, 4, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0237 : BasePool := (.leaf ⟨((2335, -3196, -4328), (-3460,
    -4505, 1460), (-4120, 1972, -3679)), 3, 5, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0238 : BasePool := (.node gPool2p59_pool59Part0236
    gPool2p59_pool59Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0239 : BasePool := (.leaf ⟨((-2403, -2646, -4650), (2250,
    4125, -3510), (4854, -3222, -675)), 0, 4, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0240 : BasePool := (.leaf ⟨((5855, -340, -40), (172,
    2329,
    5380), (-296, -5372, 2335)), 1, 4, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0241 : BasePool := (.node gPool2p59_pool59Part0239
    gPool2p59_pool59Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0242 : BasePool := (.node gPool2p59_pool59Part0238
    gPool2p59_pool59Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0243 : BasePool := (.leaf ⟨((1895, -340, 5540), (-5548,
    -289, 1880), (164, -5848, -415)), 1, 1, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0244 : BasePool := (.leaf ⟨((863, 1160, 5684), (-1160,
    5665,
    -980), (-5684, -980, 1063)), 1, 2, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0245 : BasePool := (.node gPool2p59_pool59Part0243
    gPool2p59_pool59Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0246 : BasePool := (.leaf ⟨((359, 5812, -700), (5420,
    -65,
    2240), (2212, -784, -5375)), 3, 1, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0247 : BasePool := (.leaf ⟨((2585, 1820, 4940), (2860,
    4135,
    -3020), (-4420, 3740, 935)), 1, 0, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0248 : BasePool := (.node gPool2p59_pool59Part0246
    gPool2p59_pool59Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0249 : BasePool := (.node gPool2p59_pool59Part0245
    gPool2p59_pool59Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0250 : BasePool := (.node gPool2p59_pool59Part0242
    gPool2p59_pool59Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0251 : BasePool := (.node gPool2p59_pool59Part0235
    gPool2p59_pool59Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0252 : BasePool := (.node gPool2p59_pool59Part0220
    gPool2p59_pool59Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0253 : BasePool := (.node gPool2p59_pool59Part0189
    gPool2p59_pool59Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0254 : BasePool := (.node gPool2p59_pool59Part0126
    gPool2p59_pool59Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0255 : BasePool := (.leaf ⟨((2925, 1302, -4914), (-3990,
    -2925, -3150),
    (-3150, 4914, -573)), 0, 5, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0256 : BasePool := (.leaf ⟨((-257, 5840, -476), (-5600,
    -385, -1700), (-1724,
    380, 5593)), 3, 2, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0257 : BasePool := (.node gPool2p59_pool59Part0255
    gPool2p59_pool59Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0258 : BasePool := (.leaf ⟨((-1631, -4492, 3400), (4340,
    1255, 3740), (-3592,
    3556, 2975)), 3, 4, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0259 : BasePool := (.leaf ⟨((2903, 5096, -40), (3304,
    -1847,
    4480), (3880, -2240,
    -3785)), 1, 4, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0260 : BasePool := (.node gPool2p59_pool59Part0258
    gPool2p59_pool59Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0261 : BasePool := (.node gPool2p59_pool59Part0257
    gPool2p59_pool59Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0262 : BasePool := (.leaf ⟨((1825, 3052, -4664), (2900,
    -4711, -1948),
    (-4760, -1700, -2975)), 1, 5, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0263 : BasePool := (.leaf ⟨((-45, -5610, -1710), (-5178,
    -765, 2646),
    (-2754, 1530, -4947)), 0, 2, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0264 : BasePool := (.node gPool2p59_pool59Part0262
    gPool2p59_pool59Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0265 : BasePool := (.leaf ⟨((5735, 4, -1228), (-1060,
    -2945,
    -4960),
    (-620, 5072, -2879)), 3, 5, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0266 : BasePool := (.leaf ⟨((3047, -4196, -2740), (3196,
    4097, -2720), (3860,
    -80, 4415)), 3, 4, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0267 : BasePool := (.node gPool2p59_pool59Part0265
    gPool2p59_pool59Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0268 : BasePool := (.node gPool2p59_pool59Part0264
    gPool2p59_pool59Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0269 : BasePool := (.node gPool2p59_pool59Part0261
    gPool2p59_pool59Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0270 : BasePool := (.leaf ⟨((1129, 1328, -5600), (560,
    -5705,
    -1240), (-5728, -296, -1225)), 3, 4, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0271 : BasePool := (.leaf ⟨((5757, 774, -810), (-810,
    5805,
    -210),
    (774, 318, 5805)), 0, 4, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0272 : BasePool := (.node gPool2p59_pool59Part0270
    gPool2p59_pool59Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0273 : BasePool := (.leaf ⟨((4249, -1700, -3668), (3932,
    2975, 3176),
    (940, -4760, 3295)), 1, 2, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0274 : BasePool := (.leaf ⟨((2615, -136, -5248), (-5240,
    -425, -2600), (-320,
    5848, -311)), 1, 5, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0275 : BasePool := (.node gPool2p59_pool59Part0273
    gPool2p59_pool59Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0276 : BasePool := (.node gPool2p59_pool59Part0272
    gPool2p59_pool59Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0277 : BasePool := (.leaf ⟨((1985, 5120, 2060), (-1040,
    2497, -5204),
    (-5420, 1396, 1753)), 1, 5, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0278 : BasePool := (.leaf ⟨((-2719, -1892, -4840),
    (-3740,
    4505, 340), (3608,
    3244, -3295)), 3, 1, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0279 : BasePool := (.node gPool2p59_pool59Part0277
    gPool2p59_pool59Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0280 : BasePool := (.leaf ⟨((3839, -548, 4400), (-4420,
    -935, 3740), (352,
    -5764, -1025)), 3, 1, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0281 : BasePool := (.leaf ⟨((-2585, -2980, -4340), (5180,
    -2303, -1504), (-940,
    -4496, 3647)), 3, 5, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0282 : BasePool := (.node gPool2p59_pool59Part0280
    gPool2p59_pool59Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0283 : BasePool := (.node gPool2p59_pool59Part0279
    gPool2p59_pool59Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0284 : BasePool := (.node gPool2p59_pool59Part0276
    gPool2p59_pool59Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0285 : BasePool := (.node gPool2p59_pool59Part0269
    gPool2p59_pool59Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0286 : BasePool := (.leaf ⟨((3145, -784, 4888),
    (1360, 5705, 40), (-4760, 1112, 3241)), 3, 5, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0287 : BasePool := (.leaf ⟨((-5209, 2212, 1540), (-1820,
    -415, -5560), (-1988, -5416, 1055)), 4, 4, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0288 : BasePool := (.node gPool2p59_pool59Part0286
    gPool2p59_pool59Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0289 : BasePool := (.leaf ⟨((2975, 4216, 2788),
    (-1240, 3745, -4340), (-4900, 1612, 2791)), 4, 5, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0290 : BasePool := (.leaf ⟨((935, -1292, 5644), (2420,
    5281, 808), (-5260, 2200, 1375)), 4, 5, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0291 : BasePool := (.node gPool2p59_pool59Part0289
    gPool2p59_pool59Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0292 : BasePool := (.node gPool2p59_pool59Part0288
    gPool2p59_pool59Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0293 : BasePool := (.leaf ⟨((535, -2320, 5360),
    (5360, -1943, -1376), (2320, 5024, 1943)), 4, 6, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0294 : BasePool := (.leaf ⟨((1255, -1460, -5540),
    (1228, -5471, 1720), (-5596, -1528, -865)), 1, 1, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0295 : BasePool := (.node gPool2p59_pool59Part0293
    gPool2p59_pool59Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0296 : BasePool := (.leaf ⟨((-2465, 1624,
    5068), (-4760, 1825, -2900), (-2380, -5332, 551)), 1, 6, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0297 : BasePool := (.leaf ⟨((2945, -1424, 4868),
    (4960, 1985, -2420), (-1060, 5332, 2201)), 3, 5, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0298 : BasePool := (.node gPool2p59_pool59Part0296
    gPool2p59_pool59Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0299 : BasePool := (.node gPool2p59_pool59Part0295
    gPool2p59_pool59Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0300 : BasePool := (.node gPool2p59_pool59Part0292
    gPool2p59_pool59Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0301 : BasePool := (.leaf ⟨((-3785, -4120, -1760), (3560,
    -1367, -4456), (2720, -3944, 3383)), 3, 5, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0302 : BasePool := (.leaf ⟨((-535, 2896, -5072), (1360,
    5015, 2720), (5680, -928, -1129)), 4, 5, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0303 : BasePool := (.node gPool2p59_pool59Part0301
    gPool2p59_pool59Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0304 : BasePool := (.leaf ⟨((3745, 2728, -3596), (1240,
    3871, 4228), (4340, -3460, 1895)), 1, 5, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0305 : BasePool := (.leaf ⟨((665,
    5780, 740), (2140, -935, 5380), (5420, -340, -2215)), 1, 0, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0306 : BasePool := (.node gPool2p59_pool59Part0304
    gPool2p59_pool59Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0307 : BasePool := (.node gPool2p59_pool59Part0303
    gPool2p59_pool59Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0308 : BasePool := (.leaf ⟨((3895, -4352, -536), (2560,
    2839, -4448), (3560, 2720, 3785)), 1, 5, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0309 : BasePool := (.leaf ⟨((1225,
    5416, 1888), (-1240, 2135, -5320), (-5600, 712, 1591)), 1, 5, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0310 : BasePool := (.node gPool2p59_pool59Part0308
    gPool2p59_pool59Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0311 : BasePool := (.leaf ⟨((89,
    -1900, -5548), (5548, 1825, -536), (1900, -5240, 1825)), 1, 2, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0312 : BasePool := (.leaf ⟨((1375, -2356,
    -5192), (-5260, -2585, -220), (-2200, 4708, -2719)), 3, 6, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0313 : BasePool := (.node gPool2p59_pool59Part0311
    gPool2p59_pool59Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0314 : BasePool := (.node gPool2p59_pool59Part0310
    gPool2p59_pool59Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0315 : BasePool := (.node gPool2p59_pool59Part0307
    gPool2p59_pool59Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0316 : BasePool := (.node gPool2p59_pool59Part0300
    gPool2p59_pool59Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0317 : BasePool := (.node gPool2p59_pool59Part0285
    gPool2p59_pool59Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0318 : BasePool := (.leaf ⟨((3175, 4916, 388), (2740,
    -1375,
    -5000), (-4100, 2888, -3041)), 3, 5,
    6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0319 : BasePool := (.leaf ⟨((-833, 544, -5780), (3856,
    4417,
    -140), (4340, -3820, -985)), 1, 4, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0320 : BasePool := (.node gPool2p59_pool59Part0318
    gPool2p59_pool59Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0321 : BasePool := (.leaf ⟨((2791, 1612, 4900), (-4340,
    3745, 1240), (-2788, -4216, 2975)), 1, 4, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0322 : BasePool := (.leaf ⟨((-3815, 1540, 4180), (3740,
    4097, 1904), (-2420, 3904, -3647)), 1, 6, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0323 : BasePool := (.node gPool2p59_pool59Part0321
    gPool2p59_pool59Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0324 : BasePool := (.node gPool2p59_pool59Part0320
    gPool2p59_pool59Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0325 : BasePool := (.leaf ⟨((65, -4576, 3668), (5360,
    1535,
    1820), (-2380, 3332, 4199)), 1, 6, 12,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0326 : BasePool := (.leaf ⟨((1055, 4760, -3260), (-1496,
    -2975, -4828), (-5572, 1700, 679)), 2, 2, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0327 : BasePool := (.node gPool2p59_pool59Part0325
    gPool2p59_pool59Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0328 : BasePool := (.leaf ⟨((-863, 4084, -4120), (3916,
    -2663, -3460), (-4280, -3260, -2335)), 2, 4, 12,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0329 : BasePool := (.leaf ⟨((-4385, 1684, 3512), (3860,
    2585, 3580), (-520, 4988, -3041)), 2, 5, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0330 : BasePool := (.node gPool2p59_pool59Part0328
    gPool2p59_pool59Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0331 : BasePool := (.node gPool2p59_pool59Part0327
    gPool2p59_pool59Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0332 : BasePool := (.node gPool2p59_pool59Part0324
    gPool2p59_pool59Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0333 : BasePool := (.leaf ⟨((2975, -2788, 4216), (-1700,
    -5159, -2212), (4760, -100,
    -3425)), 2, 5, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0334 : BasePool := (.leaf ⟨((-4415, 532, 3824), (2380,
    -4199, 3332), (3040, 4060, 2945)),
    2, 6, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0335 : BasePool := (.node gPool2p59_pool59Part0333
    gPool2p59_pool59Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0336 : BasePool := (.leaf ⟨((-3391, 3712, 3020), (4720,
    1985, 2860), (788, 4084, -4135)),
    3, 1, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0337 : BasePool := (.leaf ⟨((-5015, 80, 3040), (2992,
    -919,
    4960), (544, 5792, 745)), 3, 1, 18,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0338 : BasePool := (.node gPool2p59_pool59Part0336
    gPool2p59_pool59Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0339 : BasePool := (.node gPool2p59_pool59Part0335
    gPool2p59_pool59Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0340 : BasePool := (.leaf ⟨((-385, -5852, -64), (380,
    -89,
    5852), (-5840, 380, 385)), 3, 6,
    7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0341 : BasePool := (.leaf ⟨((1895, 164, -5548), (5540,
    -415,
    1880), (-340, -5848, -289)), 1, 5, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0342 : BasePool := (.node gPool2p59_pool59Part0340
    gPool2p59_pool59Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0343 : BasePool := (.leaf ⟨((665, 4604, 3572), (-4060,
    2945,
    -3040), (-4180, -2128, 3521)), 1, 5, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0344 : BasePool := (.leaf ⟨((3745, -2728, -3596), (-1240,
    3871, -4228), (4340, 3460, 1895)), 3, 6, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0345 : BasePool := (.node gPool2p59_pool59Part0343
    gPool2p59_pool59Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0346 : BasePool := (.node gPool2p59_pool59Part0342
    gPool2p59_pool59Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0347 : BasePool := (.node gPool2p59_pool59Part0339
    gPool2p59_pool59Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0348 : BasePool := (.node gPool2p59_pool59Part0332
    gPool2p59_pool59Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0349 : BasePool := (.leaf ⟨((5087, -2216, -1900), (-584,
    -4513, 3700), (-2860, -3020,
    -4135)), 3, 4, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0350 : BasePool := (.leaf ⟨((89, 1900, -5548), (-5548,
    1825,
    536), (1900, 5240, 1825)),
    3, 2, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0351 : BasePool := (.node gPool2p59_pool59Part0349
    gPool2p59_pool59Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0352 : BasePool := (.leaf ⟨((-3671, 1480, -4328), (-2872,
    -5065, 704), (-3560, 2560,
    3895)), 1, 2, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0353 : BasePool := (.leaf ⟨((-535, -2896, -5072), (-1360,
    5015, -2720), (5680, 928,
    -1129)), 2, 6, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0354 : BasePool := (.node gPool2p59_pool59Part0352
    gPool2p59_pool59Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0355 : BasePool := (.node gPool2p59_pool59Part0351
    gPool2p59_pool59Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0356 : BasePool := (.leaf ⟨((3479, -3472, 3200), (-4720,
    -2665, 2240),
    (128, -3904, -4375)), 1, 4, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0357 : BasePool := (.leaf ⟨((3145, -3248, -3736), (-1360,
    3689, -4352),
    (4760, 3200, 1225)), 2, 6, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0358 : BasePool := (.node gPool2p59_pool59Part0356
    gPool2p59_pool59Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0359 : BasePool := (.leaf ⟨((-425, -3400, -4760), (-2872,
    4279,
    -2800), (5096, 2128, -1975)), 3, 1, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0360 : BasePool := (.leaf ⟨((1485, 3234, 4662), (3570,
    3213,
    -3366),
    (-4410, 3690, -1155)), 0, 5, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0361 : BasePool := (.node gPool2p59_pool59Part0359
    gPool2p59_pool59Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0362 : BasePool := (.node gPool2p59_pool59Part0358
    gPool2p59_pool59Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0363 : BasePool := (.node gPool2p59_pool59Part0355
    gPool2p59_pool59Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0364 : BasePool := (.leaf ⟨((-1895, 3460, -4340),
    (-4636, 1535, 3248), (3052, 4480, 2239)), 1, 3, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0365 : BasePool := (.leaf ⟨((289, 5320, -2452), (-952,
    2465, 5236), (5780, 140, 985)), 2, 3, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0366 : BasePool := (.node gPool2p59_pool59Part0364
    gPool2p59_pool59Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0367 : BasePool := (.leaf ⟨((4169, 3608, -2000), (-4120,
    3785, -1760), (208, 2656, 5225)), 2, 4, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0368 : BasePool := (.leaf ⟨((-1313, 2284, 5240), (-5716,
    -487,
    -1220), (-40, -5380, 2335)), 2, 4, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0369 : BasePool := (.node gPool2p59_pool59Part0367
    gPool2p59_pool59Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0370 : BasePool := (.node gPool2p59_pool59Part0366
    gPool2p59_pool59Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0371 : BasePool := (.leaf ⟨((3145, 616, -4912),
    (-4760, 1975, -2800), (1360, 5488, 1559)), 2, 5, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0372 : BasePool := (.leaf ⟨((-5017, 2140, 2156), (700,
    4865, -3200), (-2956, -2480, -4417)), 3, 3, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0373 : BasePool := (.node gPool2p59_pool59Part0371
    gPool2p59_pool59Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0374 : BasePool := (.leaf ⟨((4351, -2368, -3140),
    (80, 4735, -3460), (3932, 2524, 3545)), 3, 4, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0375 : BasePool := (.leaf ⟨((-4199, 3332, 2380), (-4060,
    -2945, -3040), (-532, -3824, 4415)), 3, 4, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0376 : BasePool := (.node gPool2p59_pool59Part0374
    gPool2p59_pool59Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0377 : BasePool := (.node gPool2p59_pool59Part0373
    gPool2p59_pool59Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0378 : BasePool := (.node gPool2p59_pool59Part0370
    gPool2p59_pool59Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0379 : BasePool := (.node gPool2p59_pool59Part0363
    gPool2p59_pool59Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0380 : BasePool := (.node gPool2p59_pool59Part0348
    gPool2p59_pool59Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0381 : BasePool := (.node gPool2p59_pool59Part0317
    gPool2p59_pool59Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0382 : BasePool := (.leaf ⟨((4895, -2492, -2056), (1540,
    5081, -2492), (2840, 1540, 4895)), 3, 5, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0383 : BasePool := (.leaf ⟨((4735, 380, -3440), (-2140,
    4903, -2404), (2720, 3196, 4097)), 3, 6, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0384 : BasePool := (.node gPool2p59_pool59Part0382
    gPool2p59_pool59Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0385 : BasePool := (.leaf ⟨((-4135, 2860, 3020), (-1900,
    -5087, 2216), (3700, 584, 4513)), 3, 6, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0386 : BasePool := (.leaf ⟨((-2975, -5032, 476), (-3400,
    2401, 4132), (-3740, 1820, -4135)), 4, 6, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0387 : BasePool := (.node gPool2p59_pool59Part0385
    gPool2p59_pool59Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0388 : BasePool := (.node gPool2p59_pool59Part0384
    gPool2p59_pool59Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0389 : BasePool := (.leaf ⟨((-4639, 452, -3560), (-3580,
    -985, 4540), (-248, 5764, 1055)), 2, 4, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0390 : BasePool := (.leaf ⟨((-2335, -40, 5380), (-296,
    -5855, -172), (5372, -340, 2329)), 2, 3, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0391 : BasePool := (.node gPool2p59_pool59Part0389
    gPool2p59_pool59Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0392 : BasePool := (.leaf ⟨((-3905, 2156, -3808), (4340,
    1255, -3740), (-560, -5308, -2431)), 4, 6, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0393 : BasePool := (.leaf ⟨((3295, 3244, -3608), (-340,
    4505, 3740), (4840, -1892, 2719)), 1, 5, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0394 : BasePool := (.node gPool2p59_pool59Part0392
    gPool2p59_pool59Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0395 : BasePool := (.node gPool2p59_pool59Part0391
    gPool2p59_pool59Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0396 : BasePool := (.node gPool2p59_pool59Part0388
    gPool2p59_pool59Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0397 : BasePool := (.leaf ⟨((985, 5764, -452), (4540,
    -1055,
    -3560), (-3580, 248, -4639)),
    1, 6, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0398 : BasePool := (.leaf ⟨((3937, -4216, 1060), (-4184,
    -4063, -620), (1180, -340, -5735)), 3, 4,
    3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0399 : BasePool := (.node gPool2p59_pool59Part0397
    gPool2p59_pool59Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0400 : BasePool := (.leaf ⟨((5159, -1700, -2212), (-2788,
    -2975, -4216), (100, 4760, -3425)), 3,
    3, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0401 : BasePool := (.leaf ⟨((4063, 340, 4216), (-2516,
    -4505, 2788), (3400, -3740, -2975)), 1, 3, 0,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0402 : BasePool := (.node gPool2p59_pool59Part0400
    gPool2p59_pool59Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0403 : BasePool := (.node gPool2p59_pool59Part0399
    gPool2p59_pool59Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0404 : BasePool := (.leaf ⟨((-5527, 1664, 1040), (-1664,
    -2327, -5120), (-1040, -5120,
    2665)), 1, 1, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0405 : BasePool := (.leaf ⟨((-1921, -1360, -5372), (-128,
    5695, -1396), (5540, -340,
    -1895)), 2, 3, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0406 : BasePool := (.node gPool2p59_pool59Part0404
    gPool2p59_pool59Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0407 : BasePool := (.leaf ⟨((-865, -3400, -4700), (-3560,
    4063, -2284), (4580,
    2516, -2663)), 2, 6, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0408 : BasePool := (.leaf ⟨((-4385, 2776, 2732), (760,
    -3425, 4700), (3820, 3868,
    2201)), 2, 6, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0409 : BasePool := (.node gPool2p59_pool59Part0407
    gPool2p59_pool59Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0410 : BasePool := (.node gPool2p59_pool59Part0406
    gPool2p59_pool59Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0411 : BasePool := (.node gPool2p59_pool59Part0403
    gPool2p59_pool59Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0412 : BasePool := (.node gPool2p59_pool59Part0396
    gPool2p59_pool59Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0413 : BasePool := (.leaf ⟨((-4583, 3356, 1460), (-3644,
    -3967, -2320), (-340, -2720, 5185)), 4, 1, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0414 : BasePool := (.leaf ⟨((4169, -3608, -2000), (4120,
    3785, 1760), (208, -2656, 5225)), 4, 1, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0415 : BasePool := (.node gPool2p59_pool59Part0413
    gPool2p59_pool59Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0416 : BasePool := (.leaf ⟨((1759, -280, 5588), (-4088,
    3935, 1484), (-3820, -4340, 985)), 4, 3, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0417 : BasePool := (.leaf ⟨((-65, -2380, 5360), (5420,
    2023,
    964), (-2240, 4964, 2177)), 4, 5, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0418 : BasePool := (.node gPool2p59_pool59Part0416
    gPool2p59_pool59Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0419 : BasePool := (.node gPool2p59_pool59Part0415
    gPool2p59_pool59Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0420 : BasePool := (.leaf ⟨((2615, -2888, -4384),
    (-4280, -4009, 88), (-3040, 3160, -3895)), 3, 5, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0421 : BasePool := (.leaf ⟨((1869, 3690, 4158), (5130,
    -2835, 210), (2142, 3570, -4131)), 0, 3, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0422 : BasePool := (.node gPool2p59_pool59Part0420
    gPool2p59_pool59Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0423 : BasePool := (.leaf ⟨((-4639, -452, -3560), (3580,
    -985, -4540), (-248, -5764, 1055)), 4, 1, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0424 : BasePool := (.leaf ⟨((5479, 1372, -1580), (-700,
    5375,
    2240), (1972, -1904, 5185)), 1, 1, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0425 : BasePool := (.node gPool2p59_pool59Part0423
    gPool2p59_pool59Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0426 : BasePool := (.node gPool2p59_pool59Part0422
    gPool2p59_pool59Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0427 : BasePool := (.node gPool2p59_pool59Part0419
    gPool2p59_pool59Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0428 : BasePool := (.leaf ⟨((2431, 5308, 560),
    (3740, -1255, -4340), (-3808, 2156, -3905)), 2, 1, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0429 : BasePool := (.leaf ⟨((-1943, -3040, 4624),
    (-4000, -2615, -3400), (3824, -4280, -1207)), 3, 3, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0430 : BasePool := (.node gPool2p59_pool59Part0428
    gPool2p59_pool59Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0431 : BasePool := (.leaf ⟨((2327, -1664,
    -5120), (1664, 5527, -1040), (5120, -1040, 2665)), 4, 1, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0432 : BasePool := (.leaf ⟨((5407, -1724,
    1480), (-1276, 857, 5660), (-1880, -5540, 415)), 1, 1, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0433 : BasePool := (.node gPool2p59_pool59Part0431
    gPool2p59_pool59Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0434 : BasePool := (.node gPool2p59_pool59Part0430
    gPool2p59_pool59Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0435 : BasePool := (.leaf ⟨((-3967, 3644, -2320), (-3356,
    -4583, -1460), (-2720, 340, 5185)), 1, 1, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0436 : BasePool := (.leaf ⟨((3097, 1900, -4604), (-3820,
    4385, -760), (3196, 3400, 3553)), 1, 2, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0437 : BasePool := (.node gPool2p59_pool59Part0435
    gPool2p59_pool59Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0438 : BasePool := (.leaf ⟨((865, -5540, 1720), (-5596,
    -1255, -1228), (1528, -1460, -5471)), 1, 2, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0439 : BasePool := (.leaf ⟨((5159, -2212, 1700), (100,
    -3425, -4760), (2788, 4216, -2975)), 1, 4, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0440 : BasePool := (.node gPool2p59_pool59Part0438
    gPool2p59_pool59Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0441 : BasePool := (.node gPool2p59_pool59Part0437
    gPool2p59_pool59Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0442 : BasePool := (.node gPool2p59_pool59Part0434
    gPool2p59_pool59Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0443 : BasePool := (.node gPool2p59_pool59Part0427
    gPool2p59_pool59Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0444 : BasePool := (.node gPool2p59_pool59Part0412
    gPool2p59_pool59Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0445 : BasePool := (.leaf ⟨((2111, 752, 5420), (2720,
    -5185,
    -340), (4748, 2636,
    -2215)), 1, 4, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0446 : BasePool := (.leaf ⟨((-4385, 3796, -872), (-340,
    935,
    5780), (3880, 4372, -479)),
    1, 5, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0447 : BasePool := (.node gPool2p59_pool59Part0445
    gPool2p59_pool59Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0448 : BasePool := (.leaf ⟨((985, -452, 5764), (-3580,
    -4639, 248), (4540, -3560, -1055)),
    1, 5, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0449 : BasePool := (.leaf ⟨((-73, 536, -5840), (-5864,
    73,
    80), (80, 5840, 535)), 2, 1, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0450 : BasePool := (.node gPool2p59_pool59Part0448
    gPool2p59_pool59Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0451 : BasePool := (.node gPool2p59_pool59Part0447
    gPool2p59_pool59Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0452 : BasePool := (.leaf ⟨((2497, 1396, 5120), (5204,
    -1753, -2060), (1040, 5420, -1985)), 2, 1,
    14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0453 : BasePool := (.leaf ⟨((2135, -2680, -4760), (3512,
    -3241, 3400), (-4184, -4088, 425)), 2, 4, 4,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0454 : BasePool := (.node gPool2p59_pool59Part0452
    gPool2p59_pool59Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0455 : BasePool := (.leaf ⟨((-4385, 1900, -3400), (-340,
    -5287, -2516), (-3880, -1684, 4063)), 2, 5,
    1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0456 : BasePool := (.leaf ⟨((-4057, 3124, -2860), (-3476,
    -193, 4720), (2420, 4960, 1985)), 3, 1, 8,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0457 : BasePool := (.node gPool2p59_pool59Part0455
    gPool2p59_pool59Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0458 : BasePool := (.node gPool2p59_pool59Part0454
    gPool2p59_pool59Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0459 : BasePool := (.node gPool2p59_pool59Part0451
    gPool2p59_pool59Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0460 : BasePool := (.leaf ⟨((2839, 4352, -2720), (-2560,
    3895, 3560), (4448, -536,
    3785)), 3, 1, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0461 : BasePool := (.leaf ⟨((-863, -4084, 4120), (-3916,
    -2663, -3460), (4280, -3260,
    -2335)), 3, 1, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0462 : BasePool := (.node gPool2p59_pool59Part0460
    gPool2p59_pool59Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0463 : BasePool := (.leaf ⟨((-4225, 4000, 740), (2032,
    1151,
    5380), (3524, 4132,
    -2215)), 3, 1, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0464 : BasePool := (.leaf ⟨((-4993, 2800, -1276), (3040,
    4865, -1220), (476, -1700,
    -5593)), 3, 3, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0465 : BasePool := (.node gPool2p59_pool59Part0463
    gPool2p59_pool59Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0466 : BasePool := (.node gPool2p59_pool59Part0462
    gPool2p59_pool59Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0467 : BasePool := (.leaf ⟨((-3145, 1360, 4760), (-3248,
    3689, -3200),
    (-3736, -4352, -1225)), 3, 4, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0468 : BasePool := (.leaf ⟨((1375, 4916, -2888), (-2740,
    3175, 4100),
    (5000, 388, 3041)), 3, 6, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0469 : BasePool := (.node gPool2p59_pool59Part0467
    gPool2p59_pool59Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0470 : BasePool := (.leaf ⟨((5081, 1708, 2380), (-2380,
    5185, 1360),
    (-1708, -2144, 5185)), 4, 1, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0471 : BasePool := (.leaf ⟨((-385, -380, -5840), (5852,
    -89,
    -380), (-64,
    -5852, 385)), 4, 1, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0472 : BasePool := (.node gPool2p59_pool59Part0470
    gPool2p59_pool59Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0473 : BasePool := (.node gPool2p59_pool59Part0469
    gPool2p59_pool59Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0474 : BasePool := (.node gPool2p59_pool59Part0466
    gPool2p59_pool59Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0475 : BasePool := (.node gPool2p59_pool59Part0459
    gPool2p59_pool59Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0476 : BasePool := (.leaf ⟨((-2177, 2240, 4964),
    (-5360, 65, -2380), (-964, -5420, 2023)), 4, 2, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0477 : BasePool := (.leaf ⟨((3935, 2380, 3640), (-2380,
    5287, -884), (-3640, -884, 4513)), 4, 5, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0478 : BasePool := (.node gPool2p59_pool59Part0476
    gPool2p59_pool59Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0479 : BasePool := (.leaf ⟨((5215, 1496, 2228), (-1240,
    -2975, 4900), (2380, -4828, -2329)), 4, 5, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0480 : BasePool := (.leaf ⟨((-1955, -5198, -1886), (3910,
    115,
    -4370), (3910, -2714, 3427)), 1, 6, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0481 : BasePool := (.node gPool2p59_pool59Part0479
    gPool2p59_pool59Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0482 : BasePool := (.node gPool2p59_pool59Part0478
    gPool2p59_pool59Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0483 : BasePool := (.leaf ⟨((5665, -1160, 980),
    (1160, 863, -5684), (980, 5684, 1063)), 2, 6, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0484 : BasePool := (.leaf ⟨((5287, 2060, 1484), (-2380,
    5215, 1240), (-884, -1720, 5537)), 4, 3, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0485 : BasePool := (.node gPool2p59_pool59Part0483
    gPool2p59_pool59Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0486 : BasePool := (.leaf ⟨((-3895, -3040, -3160),
    (-4384, 2615, 2888), (-88, 4280, -4009)), 1, 2, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0487 : BasePool := (.leaf ⟨((-2431, 1508, 5120), (-4420,
    2585, -2860), (-2992, -5044, 65)), 1, 4, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0488 : BasePool := (.node gPool2p59_pool59Part0486
    gPool2p59_pool59Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0489 : BasePool := (.node gPool2p59_pool59Part0485
    gPool2p59_pool59Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0490 : BasePool := (.node gPool2p59_pool59Part0482
    gPool2p59_pool59Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0491 : BasePool := (.leaf ⟨((1225, 1888,
    5416), (-5600, 1591, 712), (-1240, -5320, 2135)), 1, 6, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0492 : BasePool := (.leaf ⟨((-1591, 5600, 712),
    (-1888, -1225, 5416), (5320, 1240, 2135)), 2, 2, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0493 : BasePool := (.node gPool2p59_pool59Part0491
    gPool2p59_pool59Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0494 : BasePool := (.leaf ⟨((2273, -2936,
    -4540), (-536, -5023, 2980), (-5380, -740, -2215)), 3, 1, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0495 : BasePool := (.leaf ⟨((2849, 2968,
    -4180), (2840, -4895, -1540), (-4268, -1276, -3815)), 3, 4, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0496 : BasePool := (.node gPool2p59_pool59Part0494
    gPool2p59_pool59Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0497 : BasePool := (.node gPool2p59_pool59Part0493
    gPool2p59_pool59Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0498 : BasePool := (.leaf ⟨((1895, -4340, 3460), (-3596,
    -3745, -2728), (4228, -1240, -3871)), 4, 2, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0499 : BasePool := (.leaf ⟨((5503, 896, 1820), (-1904,
    4097,
    3740), (-700, -4100, 4135)), 4, 4, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0500 : BasePool := (.node gPool2p59_pool59Part0498
    gPool2p59_pool59Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0501 : BasePool := (.leaf ⟨((535, -3568, -4624), (4720,
    2999, -1768), (3440, -3560, 3145)), 4, 5, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0502 : BasePool := (.leaf ⟨((-3169, 4708, -1480), (-1180,
    985, 5660), (4792, 3356, 415)), 3, 1, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0503 : BasePool := (.node gPool2p59_pool59Part0501
    gPool2p59_pool59Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0504 : BasePool := (.node gPool2p59_pool59Part0500
    gPool2p59_pool59Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0505 : BasePool := (.node gPool2p59_pool59Part0497
    gPool2p59_pool59Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0506 : BasePool := (.node gPool2p59_pool59Part0490
    gPool2p59_pool59Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0507 : BasePool := (.node gPool2p59_pool59Part0475
    gPool2p59_pool59Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0508 : BasePool := (.node gPool2p59_pool59Part0444
    gPool2p59_pool59Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0509 : BasePool := (.node gPool2p59_pool59Part0381
    gPool2p59_pool59Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p59_pool59Part0510 : BasePool := (.node gPool2p59_pool59Part0254
    gPool2p59_pool59Part0509)

/-- Generated certificate root. -/
noncomputable def pool59 : BasePool := gPool2p59_pool59Part0510

theorem pool59_ok : poolValid 17 23 dirs17 dirs23 pool59 = true := by
  decide +kernel

end Sun273568.Quad.Geo2
