/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable2

/-! # Quad Geo Pool2p52 -/

@[expose] public section

namespace Sun273568.Quad.Geo2
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool52` for the quad geo pool2p52 case. -/
noncomputable abbrev gPool2p52_pool52Part0000 : BasePool := (.leaf ⟨((-2335, 4924, 2168), (3260,
    3175, -3700), (-4280, -268, -4001)), 3, 6, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0001 : BasePool := (.leaf ⟨((-765, 2826, 5082), (-1530,
    -5043, 2574), (5610, -990, 1395)), 0, 6, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0002 : BasePool := (.node gPool2p52_pool52Part0000
    gPool2p52_pool52Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0003 : BasePool := (.leaf ⟨((-5185, -2144, -1708),
    (-1360, 5185, -2380), (2380, -1708, -5081)), 3, 6, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0004 : BasePool := (.leaf ⟨((-765, -5310, -2370),
    (-2142, -1965, 5094), (-5406, 1530, -1683)), 0, 2, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0005 : BasePool := (.node gPool2p52_pool52Part0003
    gPool2p52_pool52Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0006 : BasePool := (.node gPool2p52_pool52Part0002
    gPool2p52_pool52Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0007 : BasePool := (.leaf ⟨((-5715,
    270, 1290), (-270, 5379, -2322), (-1290, -2322, -5229)), 0, 6, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0008 : BasePool := (.leaf ⟨((-2835, -210,
    5130), (3570, 4131, 2142), (-3690, 4158, -1869)), 0, 6, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0009 : BasePool := (.node gPool2p52_pool52Part0007
    gPool2p52_pool52Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0010 : BasePool := (.leaf ⟨((-1825,
    1900, 5240), (2900, -4385, 2600), (4760, 3400, 425)), 3, 0, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0011 : BasePool := (.leaf ⟨((191, 2060,
    5488), (-5012, 2905, -916), (-3040, -4660, 1855)), 2, 2, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0012 : BasePool := (.node gPool2p52_pool52Part0010
    gPool2p52_pool52Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0013 : BasePool := (.node gPool2p52_pool52Part0009
    gPool2p52_pool52Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0014 : BasePool := (.node gPool2p52_pool52Part0006
    gPool2p52_pool52Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0015 : BasePool := (.leaf ⟨((4301, -3082, -2530), (782,
    4301, -3910), (3910, 2530, 3565)), 1, 1, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0016 : BasePool := (.leaf ⟨((-2335, 5380, 40), (3460,
    1535,
    -4480), (-4120, -1760, -3785)), 4, 0, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0017 : BasePool := (.node gPool2p52_pool52Part0015
    gPool2p52_pool52Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0018 : BasePool := (.leaf ⟨((-2335, -5380, -40), (-3460,
    1535, -4480), (4120, -1760, -3785)), 1, 0, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0019 : BasePool := (.leaf ⟨((-1437, -5310, 2034), (-4734,
    -45, -3462), (3150, -2490, -4275)), 0, 2, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0020 : BasePool := (.node gPool2p52_pool52Part0018
    gPool2p52_pool52Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0021 : BasePool := (.node gPool2p52_pool52Part0017
    gPool2p52_pool52Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0022 : BasePool := (.leaf ⟨((-4275, 3882, 1026), (-3990,
    -4275, -450), (450, -1026, 5757)), 0, 5,
    5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0023 : BasePool := (.leaf ⟨((2135, -2680, -4760), (1240,
    5215, -2380), (5320, -140, 2465)), 2, 0, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0024 : BasePool := (.node gPool2p52_pool52Part0022
    gPool2p52_pool52Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0025 : BasePool := (.leaf ⟨((2135, 2680, 4760), (-1240,
    5215, -2380), (-5320, -140, 2465)), 3, 0, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0026 : BasePool := (.leaf ⟨((-2615, 5000, -1600), (-3400,
    -2975, -3740), (-4000, -740, 4225)), 4, 0, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0027 : BasePool := (.node gPool2p52_pool52Part0025
    gPool2p52_pool52Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0028 : BasePool := (.node gPool2p52_pool52Part0024
    gPool2p52_pool52Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0029 : BasePool := (.node gPool2p52_pool52Part0021
    gPool2p52_pool52Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0030 : BasePool := (.node gPool2p52_pool52Part0014
    gPool2p52_pool52Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0031 : BasePool := (.leaf ⟨((4865, -2140, 2480), (-2980,
    -4735, 1760), (1360, -2720,
    -5015)), 1, 0, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0032 : BasePool := (.leaf ⟨((4415, -2740, -2720), (-2380,
    -5185, 1360), (-3040, 80,
    -5015)), 2, 0, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0033 : BasePool := (.node gPool2p52_pool52Part0031
    gPool2p52_pool52Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0034 : BasePool := (.leaf ⟨((2397, -4590, 2754), (-2754,
    -3645, -3678), (4590, 210,
    -3645)), 0, 3, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0035 : BasePool := (.leaf ⟨((2999, -1768, -4720), (3560,
    -3145, 3440), (-3568, -4624,
    -535)), 1, 1, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0036 : BasePool := (.node gPool2p52_pool52Part0034
    gPool2p52_pool52Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0037 : BasePool := (.node gPool2p52_pool52Part0033
    gPool2p52_pool52Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0038 : BasePool := (.leaf ⟨((3241, -1112, -4760), (40,
    -5705, 1360),
    (-4888, -784, -3145)), 1, 1, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0039 : BasePool := (.leaf ⟨((2999, -3568, 3560), (-4720,
    -535, 3440),
    (-1768, -4624, -3145)), 1, 1, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0040 : BasePool := (.node gPool2p52_pool52Part0038
    gPool2p52_pool52Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0041 : BasePool := (.leaf ⟨((-457, 5624, -1600), (-2824,
    1193,
    5000), (5120, 1160, 2615)), 1, 1, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0042 : BasePool := (.leaf ⟨((-1057, -4180, -3976), (5420,
    665, -2140),
    (1976, -4060, 3743)), 1, 2, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0043 : BasePool := (.node gPool2p52_pool52Part0041
    gPool2p52_pool52Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0044 : BasePool := (.node gPool2p52_pool52Part0040
    gPool2p52_pool52Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0045 : BasePool := (.node gPool2p52_pool52Part0037
    gPool2p52_pool52Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0046 : BasePool := (.leaf ⟨((-4447, 3560, -1396),
    (-2600, -4385, -2900), (-2804, -1580, 4903)), 1, 2, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0047 : BasePool := (.leaf ⟨((1255, -3740, -4340),
    (-3556, 2975, -3592), (4492, 3400, -1631)), 1, 3, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0048 : BasePool := (.node gPool2p52_pool52Part0046
    gPool2p52_pool52Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0049 : BasePool := (.leaf ⟨((-5537, 1720, -884),
    (-1240, -5215, -2380), (-1484, -2060, 5287)), 1, 3, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0050 : BasePool := (.leaf ⟨((-3935, 3640, 2380),
    (-3304, -415, -4828), (-2828, -4580, 2329)), 1, 3, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0051 : BasePool := (.node gPool2p52_pool52Part0049
    gPool2p52_pool52Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0052 : BasePool := (.node gPool2p52_pool52Part0048
    gPool2p52_pool52Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0053 : BasePool := (.leaf ⟨((2791,
    4660, 2212), (-5012, 1855, 2416), (1220, -3040, 4865)), 1, 3, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0054 : BasePool := (.leaf ⟨((-2719, -4840,
    1892), (3608, -3295, -3244), (3740, -340, 4505)), 1, 3, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0055 : BasePool := (.node gPool2p52_pool52Part0053
    gPool2p52_pool52Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0056 : BasePool := (.leaf ⟨((1367, 5000,
    2744), (5320, -2135, 1240), (2056, 2200, -5033)), 1, 3, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0057 : BasePool := (.leaf ⟨((4009, -4280, 88),
    (-2888, -2615, 4384), (-3160, -3040, -3895)), 1, 3, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0058 : BasePool := (.node gPool2p52_pool52Part0056
    gPool2p52_pool52Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0059 : BasePool := (.node gPool2p52_pool52Part0055
    gPool2p52_pool52Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0060 : BasePool := (.node gPool2p52_pool52Part0052
    gPool2p52_pool52Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0061 : BasePool := (.node gPool2p52_pool52Part0045
    gPool2p52_pool52Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0062 : BasePool := (.node gPool2p52_pool52Part0030
    gPool2p52_pool52Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0063 : BasePool := (.leaf ⟨((-457, 5120, -2824), (1600,
    -2615, -5000), (-5624, -1160, -1193)), 1, 3, 10,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0064 : BasePool := (.leaf ⟨((3839, 4400, 548), (352,
    -1025,
    5764), (4420, -3740, -935)), 1, 3, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0065 : BasePool := (.node gPool2p52_pool52Part0063
    gPool2p52_pool52Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0066 : BasePool := (.leaf ⟨((4289, -4000, -52), (3952,
    4225,
    964), (-620, -740, 5785)), 1, 3, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0067 : BasePool := (.leaf ⟨((-5087, 2860, -584), (-1900,
    -4135, -3700), (-2216, -3020, 4513)), 1, 3, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0068 : BasePool := (.node gPool2p52_pool52Part0066
    gPool2p52_pool52Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0069 : BasePool := (.node gPool2p52_pool52Part0065
    gPool2p52_pool52Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0070 : BasePool := (.leaf ⟨((-385, -3460, -4720), (4444,
    2905, -2492), (3808, -3740, 2431)), 1, 3,
    15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0071 : BasePool := (.leaf ⟨((-5015, 3040, -80), (544,
    745,
    -5792), (-2992, -4960, -919)), 1, 3, 18,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0072 : BasePool := (.node gPool2p52_pool52Part0070
    gPool2p52_pool52Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0073 : BasePool := (.leaf ⟨((1921, 4828, 2720), (-4100,
    3175, -2740), (-3728, -1004, 4415)), 2, 1,
    15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0074 : BasePool := (.leaf ⟨((-2023, -964, -5420), (-4964,
    -2177, 2240), (-2380, 5360, -65)), 2, 1, 18,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0075 : BasePool := (.node gPool2p52_pool52Part0073
    gPool2p52_pool52Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0076 : BasePool := (.node gPool2p52_pool52Part0072
    gPool2p52_pool52Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0077 : BasePool := (.node gPool2p52_pool52Part0069
    gPool2p52_pool52Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0078 : BasePool := (.leaf ⟨((-193, 5780, 976), (-3020,
    -935,
    4940), (5024, -340,
    3007)), 2, 2, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0079 : BasePool := (.leaf ⟨((353, 3740, 4504), (5660,
    935,
    -1220), (-1496, 4420, -3553)),
    2, 2, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0080 : BasePool := (.node gPool2p52_pool52Part0078
    gPool2p52_pool52Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0081 : BasePool := (.leaf ⟨((1367, -5320, 2056), (5000,
    2135, 2200), (-2744, 1240, 5033)),
    2, 2, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0082 : BasePool := (.leaf ⟨((-359, -5420, -2212), (5812,
    -65, -784), (700, -2240, 5375)), 2, 2, 15,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0083 : BasePool := (.node gPool2p52_pool52Part0081
    gPool2p52_pool52Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0084 : BasePool := (.node gPool2p52_pool52Part0080
    gPool2p52_pool52Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0085 : BasePool := (.leaf ⟨((799, -4760, 3332), (5768,
    1055,
    124), (-700, 3260, 4825)), 2, 2,
    15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0086 : BasePool := (.leaf ⟨((1895, 4340, 3460), (3596,
    -3745, 2728), (4228, 1240, -3871)), 2, 2, 16,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0087 : BasePool := (.node gPool2p52_pool52Part0085
    gPool2p52_pool52Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0088 : BasePool := (.leaf ⟨((-2585, 4708, -2356), (-220,
    -2719, -5192), (-5260, -2200, 1375)), 2, 5,
    11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0089 : BasePool := (.leaf ⟨((425, 5576, 1768), (-760,
    -1705,
    5560), (5800, -632, 599)), 2, 5, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0090 : BasePool := (.node gPool2p52_pool52Part0088
    gPool2p52_pool52Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0091 : BasePool := (.node gPool2p52_pool52Part0087
    gPool2p52_pool52Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0092 : BasePool := (.node gPool2p52_pool52Part0084
    gPool2p52_pool52Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0093 : BasePool := (.node gPool2p52_pool52Part0077
    gPool2p52_pool52Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0094 : BasePool := (.leaf ⟨((-1975, 2800, 4760), (5488,
    1559, 1360), (-616, 4912,
    -3145)), 3, 1, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0095 : BasePool := (.leaf ⟨((-3329, -4672, -1220), (80,
    -1535, 5660), (-4828, 3196, 935)),
    3, 1, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0096 : BasePool := (.node gPool2p52_pool52Part0094
    gPool2p52_pool52Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0097 : BasePool := (.leaf ⟨((65, 2860, 5120), (-5044,
    -2585,
    1508), (2992, -4420, 2431)),
    3, 2, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0098 : BasePool := (.leaf ⟨((1831, -940, -5492), (-1292,
    -5695, 544), (-5420, 1040, -1985)), 3, 2,
    12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0099 : BasePool := (.node gPool2p52_pool52Part0097
    gPool2p52_pool52Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0100 : BasePool := (.node gPool2p52_pool52Part0096
    gPool2p52_pool52Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0101 : BasePool := (.leaf ⟨((2303, -5360, -604), (4480,
    1535, 3460), (-3004, -1820,
    4697)), 3, 3, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0102 : BasePool := (.leaf ⟨((5761, -700, -848), (-1052,
    -4825, -3164), (-320, 3260,
    -4865)), 3, 3, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0103 : BasePool := (.node gPool2p52_pool52Part0101
    gPool2p52_pool52Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0104 : BasePool := (.leaf ⟨((-3905, 4340, -560), (2156,
    1255, -5308), (-3808,
    -3740, -2431)), 3, 3, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0105 : BasePool := (.leaf ⟨((-3521, -4180, 2128), (3572,
    -665, 4604), (-3040, 4060,
    2945)), 3, 3, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0106 : BasePool := (.node gPool2p52_pool52Part0104
    gPool2p52_pool52Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0107 : BasePool := (.node gPool2p52_pool52Part0103
    gPool2p52_pool52Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0108 : BasePool := (.node gPool2p52_pool52Part0100
    gPool2p52_pool52Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0109 : BasePool := (.leaf ⟨((-2215, -5420, 340), (-4748,
    2111,
    2720), (-2636, 752, -5185)), 4, 1, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0110 : BasePool := (.leaf ⟨((1727, 5236, -2000), (236,
    2023,
    5500),
    (5600, -1700, 385)), 4, 1, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0111 : BasePool := (.node gPool2p52_pool52Part0109
    gPool2p52_pool52Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0112 : BasePool := (.leaf ⟨((1055, -3260, -4760), (-5572,
    679, -1700),
    (1496, 4828, -2975)), 4, 1, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0113 : BasePool := (.leaf ⟨((4895, -3140, 760), (1348,
    3239,
    4700), (-2936,
    -3748, 3425)), 4, 1, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0114 : BasePool := (.node gPool2p52_pool52Part0112
    gPool2p52_pool52Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0115 : BasePool := (.node gPool2p52_pool52Part0111
    gPool2p52_pool52Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0116 : BasePool := (.leaf ⟨((1535, 5380, -1760), (1508,
    1369, 5500),
    (5456, -1892, -1025)), 4, 1, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0117 : BasePool := (.leaf ⟨((-385, 4720, 3460), (-3808,
    2431, -3740),
    (-4444, -2492, 2905)), 4, 1, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0118 : BasePool := (.node gPool2p52_pool52Part0116
    gPool2p52_pool52Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0119 : BasePool := (.leaf ⟨((-1753, 5596, 100), (-796,
    -353,
    5800),
    (5540, 1720, 865)), 4, 1, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0120 : BasePool := (.leaf ⟨((-2023, -4964, 2380), (3964,
    -3073, -3040), (3820,
    560, 4415)), 4, 1, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0121 : BasePool := (.node gPool2p52_pool52Part0119
    gPool2p52_pool52Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0122 : BasePool := (.node gPool2p52_pool52Part0118
    gPool2p52_pool52Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0123 : BasePool := (.node gPool2p52_pool52Part0115
    gPool2p52_pool52Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0124 : BasePool := (.node gPool2p52_pool52Part0108
    gPool2p52_pool52Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0125 : BasePool := (.node gPool2p52_pool52Part0093
    gPool2p52_pool52Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0126 : BasePool := (.node gPool2p52_pool52Part0062
    gPool2p52_pool52Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0127 : BasePool := (.leaf ⟨((3713,
    4384, 1180), (16, -1537, 5660), (4540, -3580, -985)), 4, 1, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0128 : BasePool := (.leaf ⟨((5015, -2480,
    -1760), (2992, 4631, 2000), (544, -2608, 5225)), 4, 1, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0129 : BasePool := (.node gPool2p52_pool52Part0127
    gPool2p52_pool52Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0130 : BasePool := (.leaf ⟨((4063, 4184,
    620), (4216, -3937, -1060), (-340, 1180, -5735)), 4, 1, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0131 : BasePool := (.leaf ⟨((-3935, -3640,
    -2380), (3304, -415, -4828), (2828, -4580, 2329)), 4, 2, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0132 : BasePool := (.node gPool2p52_pool52Part0130
    gPool2p52_pool52Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0133 : BasePool := (.node gPool2p52_pool52Part0129
    gPool2p52_pool52Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0134 : BasePool := (.leaf ⟨((2303, -5180, 1504), (2980,
    2585, 4340), (-4496, -940, 3647)), 4, 2, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0135 : BasePool := (.leaf ⟨((-2537, -4720, 2384), (-3440,
    -535, -4720), (4016, -3440, -2537)), 4, 2, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0136 : BasePool := (.node gPool2p52_pool52Part0134
    gPool2p52_pool52Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0137 : BasePool := (.leaf ⟨((3127, -4960, -136), (-4000,
    -2615, 3400), (-2936, -1720, -4777)), 4, 3, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0138 : BasePool := (.leaf ⟨((-473, -340, -5836), (-2740,
    5185, -80), (5164, 2720, -577)), 4, 3, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0139 : BasePool := (.node gPool2p52_pool52Part0137
    gPool2p52_pool52Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0140 : BasePool := (.node gPool2p52_pool52Part0136
    gPool2p52_pool52Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0141 : BasePool := (.node gPool2p52_pool52Part0133
    gPool2p52_pool52Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0142 : BasePool := (.leaf ⟨((4063, -3400, 2516), (3880,
    4385, -340), (-1684, 1900, 5287)), 4, 3, 4,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0143 : BasePool := (.leaf ⟨((-1057, 4180, 3976), (-5420,
    665, -2140), (-1976, -4060, 3743)), 4, 3, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0144 : BasePool := (.node gPool2p52_pool52Part0142
    gPool2p52_pool52Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0145 : BasePool := (.leaf ⟨((865, 3560, 4580), (-5464,
    -1055, 1852), (1948, -4540, 3161)), 4, 3, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0146 : BasePool := (.leaf ⟨((-3905, 560, 4340), (3136,
    4415,
    2252), (-3052, 3820, -3239)), 4, 3, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0147 : BasePool := (.node gPool2p52_pool52Part0145
    gPool2p52_pool52Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0148 : BasePool := (.node gPool2p52_pool52Part0144
    gPool2p52_pool52Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0149 : BasePool := (.leaf ⟨((-2585, -4420, -2860),
    (-4420,
    3553, -1496), (2860, 1496, -4897)), 4, 5, 3,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0150 : BasePool := (.leaf ⟨((985, 5588, 1484), (-3820,
    1759,
    -4088), (-4340, -280, 3935)), 4, 5, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0151 : BasePool := (.node gPool2p52_pool52Part0149
    gPool2p52_pool52Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0152 : BasePool := (.leaf ⟨((535, 4496, 3728), (5360,
    -1865,
    1480), (2320, 3272, -4279)), 4, 5, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0153 : BasePool := (.leaf ⟨((5705, -848, -1064), (-1360,
    -3689, -4352), (-40, 4480, -3785)), 4, 5, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0154 : BasePool := (.node gPool2p52_pool52Part0152
    gPool2p52_pool52Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0155 : BasePool := (.node gPool2p52_pool52Part0151
    gPool2p52_pool52Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0156 : BasePool := (.node gPool2p52_pool52Part0148
    gPool2p52_pool52Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0157 : BasePool := (.node gPool2p52_pool52Part0141
    gPool2p52_pool52Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0158 : BasePool := (.leaf ⟨((2975, 4216, 2788), (4760,
    -3425, 100), (1700, 2212,
    -5159)), 4, 5, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0159 : BasePool := (.leaf ⟨((5815, 520, 560), (392,
    -5719,
    1240), (656, -1192, -5705)), 2,
    1, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0160 : BasePool := (.node gPool2p52_pool52Part0158
    gPool2p52_pool52Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0161 : BasePool := (.leaf ⟨((-4097, -896, 4100), (1904,
    -5503, 700), (3740, 1820, 4135)), 2,
    1, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0162 : BasePool := (.leaf ⟨((-1985, 2060, -5120), (2516,
    -4505, -2788), (-4912, -3140, 641)), 3, 3,
    7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0163 : BasePool := (.node gPool2p52_pool52Part0161
    gPool2p52_pool52Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0164 : BasePool := (.node gPool2p52_pool52Part0160
    gPool2p52_pool52Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0165 : BasePool := (.leaf ⟨((3935, -4340, -280), (1484,
    985,
    5588), (-4088, -3820,
    1759)), 3, 3, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0166 : BasePool := (.leaf ⟨((4135, -1900, 3700), (2860,
    5087, -584), (-3020, 2216, 4513)),
    3, 5, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0167 : BasePool := (.node gPool2p52_pool52Part0165
    gPool2p52_pool52Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0168 : BasePool := (.leaf ⟨((-1055, 3560, 4540), (-4760,
    -3145, 1360), (3260, -3440,
    3455)), 3, 0, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0169 : BasePool := (.leaf ⟨((3545, 340, -4660), (-3140,
    4505, -2060), (3460, 3740, 2905)),
    3, 0, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0170 : BasePool := (.node gPool2p52_pool52Part0168
    gPool2p52_pool52Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0171 : BasePool := (.node gPool2p52_pool52Part0167
    gPool2p52_pool52Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0172 : BasePool := (.node gPool2p52_pool52Part0164
    gPool2p52_pool52Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0173 : BasePool := (.leaf ⟨((-1059, -1530, -5562),
    (-5670,
    -765, 1290),
    (-1062, 5610, -1341)), 0, 2, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0174 : BasePool := (.leaf ⟨((1433, -5660, -556), (5380,
    1535, -1760), (1844,
    -80, 5567)), 3, 2, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0175 : BasePool := (.node gPool2p52_pool52Part0173
    gPool2p52_pool52Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0176 : BasePool := (.leaf ⟨((765, -1290, -5670), (102,
    -5715, 1314), (-5814,
    -270, -723)), 0, 3, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0177 : BasePool := (.leaf ⟨((-665, 4180, 4060), (1540,
    -3815, 4180), (5620, 1540,
    -665)), 1, 0, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0178 : BasePool := (.node gPool2p52_pool52Part0176
    gPool2p52_pool52Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0179 : BasePool := (.node gPool2p52_pool52Part0175
    gPool2p52_pool52Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0180 : BasePool := (.leaf ⟨((1825, -4760, -2900), (4664,
    2975, -1948),
    (3052, -1700, 4711)), 1, 2, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0181 : BasePool := (.leaf ⟨((-3905, -560, -4340), (-3136,
    4415, 2252), (3052,
    3820, -3239)), 1, 2, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0182 : BasePool := (.node gPool2p52_pool52Part0180
    gPool2p52_pool52Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0183 : BasePool := (.leaf ⟨((833, 3200, 4844), (-1360,
    4865,
    -2980), (-5644,
    -700, 1433)), 1, 2, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0184 : BasePool := (.leaf ⟨((-2665, 5120, -1040), (-5120,
    -2327, 1664), (1040, 1664,
    5527)), 2, 5, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0185 : BasePool := (.node gPool2p52_pool52Part0183
    gPool2p52_pool52Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0186 : BasePool := (.node gPool2p52_pool52Part0182
    gPool2p52_pool52Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0187 : BasePool := (.node gPool2p52_pool52Part0179
    gPool2p52_pool52Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0188 : BasePool := (.node gPool2p52_pool52Part0172
    gPool2p52_pool52Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0189 : BasePool := (.node gPool2p52_pool52Part0157
    gPool2p52_pool52Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0190 : BasePool := (.leaf ⟨((4735, -3344, -892),
    (1760, 1025, 5500), (-2980, -4708, 1831)), 2, 5, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0191 : BasePool := (.leaf ⟨((-4505, -236, -3748), (340,
    -5855, -40), (-3740, -248, 4511)), 2, 5, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0192 : BasePool := (.node gPool2p52_pool52Part0190
    gPool2p52_pool52Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0193 : BasePool := (.leaf ⟨((833, -3200, -4844), (1360,
    4865, -2980), (5644, -700, 1433)), 4, 3, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0194 : BasePool := (.leaf ⟨((679, 1700, 5572), (4828,
    2975,
    -1496), (-3260, 4760, -1055)), 3, 2, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0195 : BasePool := (.node gPool2p52_pool52Part0193
    gPool2p52_pool52Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0196 : BasePool := (.node gPool2p52_pool52Part0192
    gPool2p52_pool52Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0197 : BasePool := (.leaf ⟨((4029, 1530, 3978),
    (4230, -765, -3990), (-522, 5610, -1629)), 0, 3, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0198 : BasePool := (.leaf ⟨((935, 3020, -4940), (-5780,
    193, -976), (-340, 5024, 3007)), 2, 5, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0199 : BasePool := (.node gPool2p52_pool52Part0197
    gPool2p52_pool52Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0200 : BasePool := (.leaf ⟨((1825, 4664, 3052), (4760,
    -2975, 1700), (2900, 1948, -4711)), 3, 5, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0201 : BasePool := (.leaf ⟨((935, -3020, 4940), (5780,
    193,
    -976), (340, 5024, 3007)), 3, 5, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0202 : BasePool := (.node gPool2p52_pool52Part0200
    gPool2p52_pool52Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0203 : BasePool := (.node gPool2p52_pool52Part0199
    gPool2p52_pool52Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0204 : BasePool := (.node gPool2p52_pool52Part0196
    gPool2p52_pool52Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0205 : BasePool := (.leaf ⟨((-3679, -1460,
    4328), (1972, 4505, 3196), (-4120, 3460, -2335)), 3, 2, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0206 : BasePool := (.leaf ⟨((415, -5660, -1480),
    (3356, -985, 4708), (-4792, -1180, 3169)), 2, 2, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0207 : BasePool := (.node gPool2p52_pool52Part0205
    gPool2p52_pool52Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0208 : BasePool := (.leaf ⟨((-5185, -2740, -80),
    (2516, -4825, 2188), (-1088, 1900, 5441)), 2, 2, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0209 : BasePool := (.leaf ⟨((-935, 4940, -3020),
    (-5644, -95, 1592), (1292, 3160, 4769)), 3, 3, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0210 : BasePool := (.node gPool2p52_pool52Part0208
    gPool2p52_pool52Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0211 : BasePool := (.node gPool2p52_pool52Part0207
    gPool2p52_pool52Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0212 : BasePool := (.leaf ⟨((4301, 3082,
    2530), (-782, 4301, -3910), (-3910, 2530, 3565)), 4, 4, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0213 : BasePool := (.leaf ⟨((-1437, 5310, -2034),
    (4734, -45, -3462), (-3150, -2490, -4275)), 0, 3, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0214 : BasePool := (.node gPool2p52_pool52Part0212
    gPool2p52_pool52Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0215 : BasePool := (.leaf ⟨((-4275, -3882,
    -1026), (3990, -4275, -450), (-450, -1026, 5757)), 0, 5, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0216 : BasePool := (.leaf ⟨((-2615, -5000, 1600),
    (3400, -2975, -3740), (4000, -740, 4225)), 1, 0, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0217 : BasePool := (.node gPool2p52_pool52Part0215
    gPool2p52_pool52Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0218 : BasePool := (.node gPool2p52_pool52Part0214
    gPool2p52_pool52Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0219 : BasePool := (.node gPool2p52_pool52Part0211
    gPool2p52_pool52Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0220 : BasePool := (.node gPool2p52_pool52Part0204
    gPool2p52_pool52Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0221 : BasePool := (.leaf ⟨((4415, 2740, 2720), (2380,
    -5185, 1360), (3040, 80, -5015)), 3, 0, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0222 : BasePool := (.leaf ⟨((4865, 2140, -2480), (2980,
    -4735, 1760), (-1360, -2720, -5015)), 4, 0, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0223 : BasePool := (.node gPool2p52_pool52Part0221
    gPool2p52_pool52Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0224 : BasePool := (.leaf ⟨((2397, 4590, -2754), (2754,
    -3645, -3678), (-4590, 210, -3645)), 0, 2, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0225 : BasePool := (.leaf ⟨((4063, 3400, -2516), (-3880,
    4385, -340), (1684, 1900, 5287)), 1, 2, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0226 : BasePool := (.node gPool2p52_pool52Part0224
    gPool2p52_pool52Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0227 : BasePool := (.node gPool2p52_pool52Part0223
    gPool2p52_pool52Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0228 : BasePool := (.leaf ⟨((-473, 340, 5836), (2740,
    5185,
    -80), (-5164, 2720, -577)), 1, 2, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0229 : BasePool := (.leaf ⟨((3127, 4960, 136), (4000,
    -2615,
    3400), (2936, -1720, -4777)), 1, 2, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0230 : BasePool := (.node gPool2p52_pool52Part0228
    gPool2p52_pool52Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0231 : BasePool := (.leaf ⟨((865, -3560, -4580), (5464,
    -1055, 1852), (-1948, -4540, 3161)), 1, 2, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0232 : BasePool := (.leaf ⟨((-2537, 4720, -2384), (3440,
    -535, -4720), (-4016, -3440, -2537)), 1, 3, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0233 : BasePool := (.node gPool2p52_pool52Part0231
    gPool2p52_pool52Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0234 : BasePool := (.node gPool2p52_pool52Part0230
    gPool2p52_pool52Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0235 : BasePool := (.node gPool2p52_pool52Part0227
    gPool2p52_pool52Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0236 : BasePool := (.leaf ⟨((2303, 5180, -1504), (-2980,
    2585, 4340), (4496, -940, 3647)), 1, 3,
    10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0237 : BasePool := (.leaf ⟨((1055, 3260, 4760), (5572,
    679,
    -1700), (-1496, 4828, -2975)), 1, 4, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0238 : BasePool := (.node gPool2p52_pool52Part0236
    gPool2p52_pool52Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0239 : BasePool := (.leaf ⟨((1727, -5236, 2000), (-236,
    2023, 5500), (-5600, -1700, 385)), 1, 4, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0240 : BasePool := (.leaf ⟨((-2215, 5420, -340), (4748,
    2111, 2720), (2636, 752, -5185)), 1, 4, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0241 : BasePool := (.node gPool2p52_pool52Part0239
    gPool2p52_pool52Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0242 : BasePool := (.node gPool2p52_pool52Part0238
    gPool2p52_pool52Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0243 : BasePool := (.leaf ⟨((1535, -5380, 1760), (-1508,
    1369, 5500), (-5456, -1892, -1025)), 1, 4, 5,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0244 : BasePool := (.leaf ⟨((4895, 3140, -760), (-1348,
    3239, 4700), (2936, -3748, 3425)), 1, 4, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0245 : BasePool := (.node gPool2p52_pool52Part0243
    gPool2p52_pool52Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0246 : BasePool := (.leaf ⟨((-1753, -5596, -100), (796,
    -353, 5800), (-5540, 1720, 865)), 1, 4, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0247 : BasePool := (.leaf ⟨((-2023, 4964, -2380), (-3964,
    -3073, -3040), (-3820, 560, 4415)), 1, 4, 10,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0248 : BasePool := (.node gPool2p52_pool52Part0246
    gPool2p52_pool52Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0249 : BasePool := (.node gPool2p52_pool52Part0245
    gPool2p52_pool52Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0250 : BasePool := (.node gPool2p52_pool52Part0242
    gPool2p52_pool52Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0251 : BasePool := (.node gPool2p52_pool52Part0235
    gPool2p52_pool52Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0252 : BasePool := (.node gPool2p52_pool52Part0220
    gPool2p52_pool52Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0253 : BasePool := (.node gPool2p52_pool52Part0189
    gPool2p52_pool52Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0254 : BasePool := (.node gPool2p52_pool52Part0126
    gPool2p52_pool52Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0255 : BasePool := (.leaf ⟨((3713, -4384, -1180),
    (-16, -1537, 5660), (-4540, -3580, -985)), 1, 4, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0256 : BasePool := (.leaf ⟨((-385, -4720, -3460),
    (3808, 2431, -3740), (4444, -2492, 2905)), 1, 4, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0257 : BasePool := (.node gPool2p52_pool52Part0255
    gPool2p52_pool52Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0258 : BasePool := (.leaf ⟨((5015, 2480, 1760),
    (-2992, 4631, 2000), (-544, -2608, 5225)), 1, 4, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0259 : BasePool := (.leaf ⟨((4063, -4184, -620),
    (-4216, -3937, -1060), (340, 1180, -5735)), 1, 4, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0260 : BasePool := (.node gPool2p52_pool52Part0258
    gPool2p52_pool52Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0261 : BasePool := (.node gPool2p52_pool52Part0257
    gPool2p52_pool52Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0262 : BasePool := (.leaf ⟨((-2585,
    4420, 2860), (4420, 3553, -1496), (-2860, 1496, -4897)), 1, 5, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0263 : BasePool := (.leaf ⟨((985, -5588,
    -1484), (3820, 1759, -4088), (4340, -280, 3935)), 1, 5, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0264 : BasePool := (.node gPool2p52_pool52Part0262
    gPool2p52_pool52Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0265 : BasePool := (.leaf ⟨((5705, 848,
    1064), (1360, -3689, -4352), (40, 4480, -3785)), 1, 5, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0266 : BasePool := (.leaf ⟨((535, -4496, -3728),
    (-5360, -1865, 1480), (-2320, 3272, -4279)), 1, 5, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0267 : BasePool := (.node gPool2p52_pool52Part0265
    gPool2p52_pool52Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0268 : BasePool := (.node gPool2p52_pool52Part0264
    gPool2p52_pool52Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0269 : BasePool := (.node gPool2p52_pool52Part0261
    gPool2p52_pool52Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0270 : BasePool := (.leaf ⟨((2975, -4216, -2788), (-4760,
    -3425, 100), (-1700, 2212, -5159)), 1, 5, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0271 : BasePool := (.leaf ⟨((-3521, 4180, -2128), (-3572,
    -665, 4604), (3040, 4060, 2945)), 2, 2, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0272 : BasePool := (.node gPool2p52_pool52Part0270
    gPool2p52_pool52Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0273 : BasePool := (.leaf ⟨((-3905, -4340, 560), (-2156,
    1255, -5308), (3808, -3740, -2431)), 2, 2, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0274 : BasePool := (.leaf ⟨((5761, 700, 848), (1052,
    -4825,
    -3164), (320, 3260, -4865)), 2, 2, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0275 : BasePool := (.node gPool2p52_pool52Part0273
    gPool2p52_pool52Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0276 : BasePool := (.node gPool2p52_pool52Part0272
    gPool2p52_pool52Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0277 : BasePool := (.leaf ⟨((2377, -5240, 1136), (5000,
    2615, 1600), (-1936, 320, 5527)), 2, 2, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0278 : BasePool := (.leaf ⟨((2303, 5360, 604), (-4480,
    1535,
    3460), (3004, -1820, 4697)), 2, 2, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0279 : BasePool := (.node gPool2p52_pool52Part0277
    gPool2p52_pool52Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0280 : BasePool := (.leaf ⟨((1831, 940, 5492), (1292,
    -5695,
    544), (5420, 1040, -1985)), 2, 3, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0281 : BasePool := (.leaf ⟨((65,
    -2860, -5120), (5044, -2585, 1508), (-2992, -4420, 2431)), 2, 3, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0282 : BasePool := (.node gPool2p52_pool52Part0280
    gPool2p52_pool52Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0283 : BasePool := (.node gPool2p52_pool52Part0279
    gPool2p52_pool52Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0284 : BasePool := (.node gPool2p52_pool52Part0276
    gPool2p52_pool52Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0285 : BasePool := (.node gPool2p52_pool52Part0269
    gPool2p52_pool52Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0286 : BasePool := (.leaf ⟨((-1975, -2800, -4760),
    (-5488,
    1559, 1360), (616, 4912, -3145)), 2, 4,
    4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0287 : BasePool := (.leaf ⟨((-3329, 4672, 1220), (-80,
    -1535, 5660), (4828, 3196, 935)), 2, 4, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0288 : BasePool := (.node gPool2p52_pool52Part0286
    gPool2p52_pool52Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0289 : BasePool := (.leaf ⟨((-385, 5840, -380), (-5600,
    -257, 1724), (1700, 476, 5593)), 2, 5, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0290 : BasePool := (.leaf ⟨((-193, -5780, -976), (3020,
    -935, 4940), (-5024, -340, 3007)), 3, 3, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0291 : BasePool := (.node gPool2p52_pool52Part0289
    gPool2p52_pool52Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0292 : BasePool := (.node gPool2p52_pool52Part0288
    gPool2p52_pool52Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0293 : BasePool := (.leaf ⟨((353, -3740, -4504), (-5660,
    935, -1220), (1496, 4420, -3553)), 3, 3, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0294 : BasePool := (.leaf ⟨((1895, -4340, -3460), (-3596,
    -3745, 2728), (-4228, 1240, -3871)), 3, 3, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0295 : BasePool := (.node gPool2p52_pool52Part0293
    gPool2p52_pool52Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0296 : BasePool := (.leaf ⟨((-359, 5420, 2212), (-5812,
    -65,
    -784), (-700, -2240, 5375)), 3, 3, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0297 : BasePool := (.leaf ⟨((-2023, 964, 5420), (4964,
    -2177, 2240), (2380, 5360, -65)), 3, 4, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0298 : BasePool := (.node gPool2p52_pool52Part0296
    gPool2p52_pool52Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0299 : BasePool := (.node gPool2p52_pool52Part0295
    gPool2p52_pool52Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0300 : BasePool := (.node gPool2p52_pool52Part0292
    gPool2p52_pool52Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0301 : BasePool := (.leaf ⟨((3175, -4828, -1004), (-4100,
    -1921, -3728), (2740, 2720, -4415)), 3,
    5, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0302 : BasePool := (.leaf ⟨((-65, -5716, 1312), (-1460,
    -1255, -5540), (5680, -388, -1409)), 3, 5, 9,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0303 : BasePool := (.node gPool2p52_pool52Part0301
    gPool2p52_pool52Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0304 : BasePool := (.leaf ⟨((425, -5576, -1768), (760,
    -1705, 5560), (-5800, -632, 599)), 3, 5, 11,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0305 : BasePool := (.leaf ⟨((-5537, -1720, 884), (1240,
    -5215, -2380), (1484, -2060, 5287)), 4, 2, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0306 : BasePool := (.node gPool2p52_pool52Part0304
    gPool2p52_pool52Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0307 : BasePool := (.node gPool2p52_pool52Part0303
    gPool2p52_pool52Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0308 : BasePool := (.leaf ⟨((1255, 3740, 4340), (3556,
    2975,
    -3592), (-4492, 3400, -1631)), 4, 2,
    3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0309 : BasePool := (.leaf ⟨((-2719, 4840, -1892), (-3608,
    -3295, -3244), (-3740, -340, 4505)), 4, 2, 5,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0310 : BasePool := (.node gPool2p52_pool52Part0308
    gPool2p52_pool52Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0311 : BasePool := (.leaf ⟨((2791, -4660, -2212), (5012,
    1855, 2416), (-1220, -3040, 4865)), 4, 2, 8,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0312 : BasePool := (.leaf ⟨((-385, 3460, 4720), (-4444,
    2905, -2492), (-3808, -3740, 2431)), 4, 2, 10,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0313 : BasePool := (.node gPool2p52_pool52Part0311
    gPool2p52_pool52Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0314 : BasePool := (.node gPool2p52_pool52Part0310
    gPool2p52_pool52Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0315 : BasePool := (.node gPool2p52_pool52Part0307
    gPool2p52_pool52Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0316 : BasePool := (.node gPool2p52_pool52Part0300
    gPool2p52_pool52Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0317 : BasePool := (.node gPool2p52_pool52Part0285
    gPool2p52_pool52Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0318 : BasePool := (.leaf ⟨((4289, 4000, 52), (-3952,
    4225,
    964),
    (620, -740, 5785)), 4, 2, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0319 : BasePool := (.leaf ⟨((-5087, -2860, 584), (1900,
    -4135, -3700), (2216,
    -3020, 4513)), 4, 2, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0320 : BasePool := (.node gPool2p52_pool52Part0318
    gPool2p52_pool52Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0321 : BasePool := (.leaf ⟨((3839, -4400, -548), (-352,
    -1025, 5764),
    (-4420, -3740, -935)), 4, 2, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0322 : BasePool := (.leaf ⟨((-457, -5120, 2824), (-1600,
    -2615, -5000),
    (5624, -1160, -1193)), 4, 2, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0323 : BasePool := (.node gPool2p52_pool52Part0321
    gPool2p52_pool52Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0324 : BasePool := (.node gPool2p52_pool52Part0320
    gPool2p52_pool52Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0325 : BasePool := (.leaf ⟨((4009, 4280, -88), (2888,
    -2615,
    4384), (3160, -3040, -3895)), 4, 2, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0326 : BasePool := (.leaf ⟨((1367, -5000, -2744), (-5320,
    -2135,
    1240), (-2056, 2200, -5033)), 4, 2, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0327 : BasePool := (.node gPool2p52_pool52Part0325
    gPool2p52_pool52Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0328 : BasePool := (.leaf ⟨((-5015, -3040, 80), (-544,
    745,
    -5792), (2992, -4960, -919)), 4, 2, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0329 : BasePool := (.leaf ⟨((-4447, -3560, 1396), (2600,
    -4385,
    -2900), (2804, -1580, 4903)), 4, 3, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0330 : BasePool := (.node gPool2p52_pool52Part0328
    gPool2p52_pool52Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0331 : BasePool := (.node gPool2p52_pool52Part0327
    gPool2p52_pool52Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0332 : BasePool := (.node gPool2p52_pool52Part0324
    gPool2p52_pool52Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0333 : BasePool := (.leaf ⟨((3241, 1112,
    4760), (-40, -5705, 1360), (4888, -784, -3145)), 4, 4, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0334 : BasePool := (.leaf ⟨((2999, 1768, 4720),
    (-3560, -3145, 3440), (3568, -4624, -535)), 4, 4, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0335 : BasePool := (.node gPool2p52_pool52Part0333
    gPool2p52_pool52Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0336 : BasePool := (.leaf ⟨((-457, -5624,
    1600), (2824, 1193, 5000), (-5120, 1160, 2615)), 4, 4, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0337 : BasePool := (.leaf ⟨((2999, 3568, -3560),
    (4720, -535, 3440), (1768, -4624, -3145)), 4, 4, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0338 : BasePool := (.node gPool2p52_pool52Part0336
    gPool2p52_pool52Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0339 : BasePool := (.node gPool2p52_pool52Part0335
    gPool2p52_pool52Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0340 : BasePool := (.leaf ⟨((-5209,
    -1540, 2212), (1988, 1055, 5416), (-1820, 5560, -415)), 2, 3, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0341 : BasePool := (.leaf ⟨((2135, 4760,
    2680), (2200, -3383, 4256), (5000, -544, -3017)), 2, 5, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0342 : BasePool := (.node gPool2p52_pool52Part0340
    gPool2p52_pool52Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0343 : BasePool := (.leaf ⟨((4135, 1900,
    -3700), (-2860, 5087, -584), (3020, 2216, 4513)), 2, 5, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0344 : BasePool := (.leaf ⟨((-2201, 4700,
    -2732), (3868, 3425, 2776), (3820, -760, -4385)), 3, 3, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0345 : BasePool := (.node gPool2p52_pool52Part0343
    gPool2p52_pool52Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0346 : BasePool := (.node gPool2p52_pool52Part0342
    gPool2p52_pool52Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0347 : BasePool := (.node gPool2p52_pool52Part0339
    gPool2p52_pool52Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0348 : BasePool := (.node gPool2p52_pool52Part0332
    gPool2p52_pool52Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0349 : BasePool := (.leaf ⟨((-2945, -4960, 1060), (-1424,
    1985, 5332), (-4868, 2420, -2201)), 3, 3, 14,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0350 : BasePool := (.leaf ⟨((-935, -4940, 3020), (5644,
    -95,
    1592), (-1292, 3160, 4769)), 2, 2, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0351 : BasePool := (.node gPool2p52_pool52Part0349
    gPool2p52_pool52Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0352 : BasePool := (.leaf ⟨((5185, -80, -2740), (2720,
    -577,
    5164), (-340, -5836, -473)), 2, 5, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0353 : BasePool := (.leaf ⟨((765, 1290, 5670), (-102,
    -5715,
    1314), (5814, -270, -723)), 0, 2, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0354 : BasePool := (.node gPool2p52_pool52Part0352
    gPool2p52_pool52Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0355 : BasePool := (.node gPool2p52_pool52Part0351
    gPool2p52_pool52Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0356 : BasePool := (.leaf ⟨((1825, -4664, -3052), (-4760,
    -2975, 1700), (-2900, 1948, -4711)), 2, 5, 14,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0357 : BasePool := (.leaf ⟨((415, 5660, 1480), (-3356,
    -985,
    4708), (4792, -1180, 3169)), 3, 3, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0358 : BasePool := (.node gPool2p52_pool52Part0356
    gPool2p52_pool52Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0359 : BasePool := (.leaf ⟨((-5185, 2740, 80), (-2516,
    -4825, 2188), (1088, 1900, 5441)), 3, 3, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0360 : BasePool := (.leaf ⟨((-3679, 1460, -4328), (-1972,
    4505, 3196), (4120, 3460, -2335)), 2, 3, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0361 : BasePool := (.node gPool2p52_pool52Part0359
    gPool2p52_pool52Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0362 : BasePool := (.node gPool2p52_pool52Part0358
    gPool2p52_pool52Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0363 : BasePool := (.node gPool2p52_pool52Part0355
    gPool2p52_pool52Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0364 : BasePool := (.leaf ⟨((-1865, 4400, 3400), (80,
    3607,
    -4624), (-5560, -1424, -1207)),
    3, 5, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0365 : BasePool := (.leaf ⟨((-665, -4180, -4060), (-1540,
    -3815, 4180), (-5620, 1540, -665)), 4, 0,
    14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0366 : BasePool := (.node gPool2p52_pool52Part0364
    gPool2p52_pool52Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0367 : BasePool := (.leaf ⟨((-1059, 1530, 5562), (5670,
    -765, 1290), (1062, 5610, -1341)), 0, 3,
    2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0368 : BasePool := (.leaf ⟨((1433, 5660, 556), (-5380,
    1535,
    -1760), (-1844, -80, 5567)), 2, 3, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0369 : BasePool := (.node gPool2p52_pool52Part0367
    gPool2p52_pool52Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0370 : BasePool := (.node gPool2p52_pool52Part0366
    gPool2p52_pool52Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0371 : BasePool := (.leaf ⟨((4735, 3344, 892), (-1760,
    1025,
    5500), (2980, -4708, 1831)), 3, 5, 16,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0372 : BasePool := (.leaf ⟨((-4505, 236, 3748), (-340,
    -5855, -40), (3740, -248, 4511)), 3, 5, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0373 : BasePool := (.node gPool2p52_pool52Part0371
    gPool2p52_pool52Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0374 : BasePool := (.leaf ⟨((1825, 4760, 2900), (-4664,
    2975, -1948), (-3052, -1700, 4711)), 4, 3, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0375 : BasePool := (.leaf ⟨((-1055, -3560, -4540), (4760,
    -3145, 1360), (-3260, -3440, 3455)), 2, 0, 15,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0376 : BasePool := (.node gPool2p52_pool52Part0374
    gPool2p52_pool52Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0377 : BasePool := (.node gPool2p52_pool52Part0373
    gPool2p52_pool52Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0378 : BasePool := (.node gPool2p52_pool52Part0370
    gPool2p52_pool52Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0379 : BasePool := (.node gPool2p52_pool52Part0363
    gPool2p52_pool52Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0380 : BasePool := (.node gPool2p52_pool52Part0348
    gPool2p52_pool52Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0381 : BasePool := (.node gPool2p52_pool52Part0317
    gPool2p52_pool52Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0382 : BasePool := (.leaf ⟨((4029, -1530, -3978), (-4230,
    -765, -3990), (522, 5610, -1629)), 0, 2, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0383 : BasePool := (.leaf ⟨((679, -1700, -5572), (-4828,
    2975,
    -1496), (3260, 4760, -1055)), 2, 3, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0384 : BasePool := (.node gPool2p52_pool52Part0382
    gPool2p52_pool52Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0385 : BasePool := (.leaf ⟨((3545, -340, 4660), (3140,
    4505,
    -2060), (-3460, 3740, 2905)), 2, 0, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0386 : BasePool := (.leaf ⟨((3935, 4340, 280), (-1484,
    985,
    5588),
    (4088, -3820, 1759)), 2, 2, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0387 : BasePool := (.node gPool2p52_pool52Part0385
    gPool2p52_pool52Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0388 : BasePool := (.node gPool2p52_pool52Part0384
    gPool2p52_pool52Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0389 : BasePool := (.leaf ⟨((4135, 2860, 3020), (4084,
    -1985, -3712), (-788, 4720, -3391)), 2, 3, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0390 : BasePool := (.leaf ⟨((-3241, -3512, -3400), (2680,
    2135, -4760), (4088, -4184, 425)), 3, 4, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0391 : BasePool := (.node gPool2p52_pool52Part0389
    gPool2p52_pool52Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0392 : BasePool := (.leaf ⟨((-1985, -2060, 5120), (-2516,
    -4505, -2788), (4912, -3140, 641)), 2, 2, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0393 : BasePool := (.leaf ⟨((-5569, -908, -1600), (-340,
    -4505,
    3740), (-1808, 3644, 4225)), 3, 4, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0394 : BasePool := (.node gPool2p52_pool52Part0392
    gPool2p52_pool52Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0395 : BasePool := (.node gPool2p52_pool52Part0391
    gPool2p52_pool52Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0396 : BasePool := (.node gPool2p52_pool52Part0388
    gPool2p52_pool52Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0397 : BasePool := (.leaf ⟨((5815, -520,
    -560), (-392, -5719, 1240), (-656, -1192, -5705)), 3, 4, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0398 : BasePool := (.leaf ⟨((-4097, 896, -4100),
    (-1904, -5503, 700), (-3740, 1820, 4135)), 3, 4, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0399 : BasePool := (.node gPool2p52_pool52Part0397
    gPool2p52_pool52Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0400 : BasePool := (.leaf ⟨((415, -5848, -164),
    (-1880, -289, 5548), (-5540, -340, -1895)), 3, 5, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0401 : BasePool := (.leaf ⟨((935, -3196, 4828), (4420,
    3553, 1496), (-3740, 3400, 2975)), 2, 6, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0402 : BasePool := (.node gPool2p52_pool52Part0400
    gPool2p52_pool52Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0403 : BasePool := (.node gPool2p52_pool52Part0399
    gPool2p52_pool52Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0404 : BasePool := (.leaf ⟨((4097, 1904, -3740),
    (2720, -5185, 340), (-3196, -1972, -4505)), 2, 4, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0405 : BasePool := (.leaf ⟨((4275, -3462, 2034),
    (-2490, 45, 5310), (-3150, -4734, -1437)), 0, 5, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0406 : BasePool := (.node gPool2p52_pool52Part0404
    gPool2p52_pool52Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0407 : BasePool := (.leaf ⟨((3843, 4410, 426),
    (-1926, 1155, 5418), (3990, -3690, 2205)), 0, 3, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0408 : BasePool := (.leaf ⟨((2733, -5094, -990),
    (-4230, -2835, 2910), (-3006, -642, -4995)), 0, 4, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0409 : BasePool := (.node gPool2p52_pool52Part0407
    gPool2p52_pool52Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0410 : BasePool := (.node gPool2p52_pool52Part0406
    gPool2p52_pool52Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0411 : BasePool := (.node gPool2p52_pool52Part0403
    gPool2p52_pool52Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0412 : BasePool := (.node gPool2p52_pool52Part0396
    gPool2p52_pool52Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0413 : BasePool := (.leaf ⟨((-4275, -4014, 102), (-450,
    627,
    5814), (-3990, 4230, -765)), 0, 6, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0414 : BasePool := (.leaf ⟨((-45, 1998, -5514), (5310,
    2355,
    810), (2490, -4986, -1827)), 0, 6, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0415 : BasePool := (.node gPool2p52_pool52Part0413
    gPool2p52_pool52Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0416 : BasePool := (.leaf ⟨((1375, 2200, -5260), (-5192,
    2719, -220), (2356, 4708, 2585)), 2, 1, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0417 : BasePool := (.leaf ⟨((511,
    -5252, -2560), (-1820, -2585, 4940), (-5552, 364, -1855)), 2, 1, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0418 : BasePool := (.node gPool2p52_pool52Part0416
    gPool2p52_pool52Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0419 : BasePool := (.node gPool2p52_pool52Part0415
    gPool2p52_pool52Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0420 : BasePool := (.leaf ⟨((4063, 1684, -3880), (-2516,
    5287, -340), (3400, 1900, 4385)), 2, 1, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0421 : BasePool := (.leaf ⟨((-1753, -100, 5596), (-5540,
    865, -1720), (-796, -5800, -353)), 2, 2, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0422 : BasePool := (.node gPool2p52_pool52Part0420
    gPool2p52_pool52Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0423 : BasePool := (.leaf ⟨((2399, -4660, 2632), (5068,
    2905, 524), (-1720, 2060, 5215)), 2, 2, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0424 : BasePool := (.leaf ⟨((425,
    5240, -2600), (5576, 425, 1768), (1768, -2600, -4951)), 2, 2, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0425 : BasePool := (.node gPool2p52_pool52Part0423
    gPool2p52_pool52Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0426 : BasePool := (.node gPool2p52_pool52Part0422
    gPool2p52_pool52Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0427 : BasePool := (.node gPool2p52_pool52Part0419
    gPool2p52_pool52Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0428 : BasePool := (.leaf ⟨((-2431, -2992, 4420), (5120,
    65,
    2860), (-1508, 5044, 2585)), 2, 4, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0429 : BasePool := (.leaf ⟨((-935, -3020, 4940), (1292,
    4769, 3160), (-5644, 1592, -95)), 2, 4, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0430 : BasePool := (.node gPool2p52_pool52Part0428
    gPool2p52_pool52Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0431 : BasePool := (.leaf ⟨((-4135, 4100, 700), (-3740,
    -4097, 1904), (1820, 896, 5503)), 2, 5, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0432 : BasePool := (.leaf ⟨((4895,
    2936, 1348), (760, -3425, 4700), (3140, -3748, -3239)), 2, 5, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0433 : BasePool := (.node gPool2p52_pool52Part0431
    gPool2p52_pool52Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0434 : BasePool := (.node gPool2p52_pool52Part0430
    gPool2p52_pool52Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0435 : BasePool := (.leaf ⟨((-2585, 5260, -220), (-3860,
    -1727, 4064), (3580, 1936, 4223)), 2, 5, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0436 : BasePool := (.leaf ⟨((1985, -3712, 4084), (-4720,
    -3391, -788), (2860, -3020, -4135)), 2, 5, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0437 : BasePool := (.node gPool2p52_pool52Part0435
    gPool2p52_pool52Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0438 : BasePool := (.leaf ⟨((-3785, -536, 4448), (-3560,
    3895, -2560), (-2720, -4352, -2839)), 2, 6, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0439 : BasePool := (.leaf ⟨((-4151, -2368, 3400), (3200,
    1225, 4760), (-2632, 5224, 425)), 3, 1, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0440 : BasePool := (.node gPool2p52_pool52Part0438
    gPool2p52_pool52Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0441 : BasePool := (.node gPool2p52_pool52Part0437
    gPool2p52_pool52Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0442 : BasePool := (.node gPool2p52_pool52Part0434
    gPool2p52_pool52Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0443 : BasePool := (.node gPool2p52_pool52Part0427
    gPool2p52_pool52Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0444 : BasePool := (.node gPool2p52_pool52Part0412
    gPool2p52_pool52Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0445 : BasePool := (.leaf ⟨((-4169, -2992, -2840),
    (-1040,
    -3145, 4840),
    (-3992, 3944, 1705)), 3, 1, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0446 : BasePool := (.leaf ⟨((-2849, -5032, -980), (-5000,
    2975, -740), (1132,
    476, -5735)), 3, 1, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0447 : BasePool := (.node gPool2p52_pool52Part0445
    gPool2p52_pool52Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0448 : BasePool := (.leaf ⟨((1535, 4480, -3460), (-3248,
    -2239, -4340),
    (-4636, 3052, 1895)), 3, 1, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0449 : BasePool := (.leaf ⟨((833, 5644, -1360), (4844,
    -1433, -2980), (-3200,
    -700, -4865)), 3, 1, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0450 : BasePool := (.node gPool2p52_pool52Part0448
    gPool2p52_pool52Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0451 : BasePool := (.node gPool2p52_pool52Part0447
    gPool2p52_pool52Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0452 : BasePool := (.leaf ⟨((-425, -5800, 760), (1768,
    599,
    5560),
    (-5576, 632, 1705)), 3, 1, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0453 : BasePool := (.leaf ⟨((-2975, -3400, -3740), (952,
    -4639, 3460), (-4964,
    1148, 2905)), 3, 1, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0454 : BasePool := (.node gPool2p52_pool52Part0452
    gPool2p52_pool52Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0455 : BasePool := (.leaf ⟨((2945, 4060, -3040), (-4604,
    665, -3572), (-2128,
    4180, 3521)), 3, 2, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0456 : BasePool := (.leaf ⟨((-745, -5792, -544), (4960,
    -919, 2992), (-3040, -80,
    5015)), 3, 6, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0457 : BasePool := (.node gPool2p52_pool52Part0455
    gPool2p52_pool52Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0458 : BasePool := (.node gPool2p52_pool52Part0454
    gPool2p52_pool52Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0459 : BasePool := (.node gPool2p52_pool52Part0451
    gPool2p52_pool52Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0460 : BasePool := (.leaf ⟨((4385, 3820, -760), (-1900,
    3097, 4604),
    (3400, -3196, 3553)), 3, 6, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0461 : BasePool := (.leaf ⟨((1985, -5120, 2060), (1040,
    2497, 5204), (-5420,
    -1396, 1753)), 3, 6, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0462 : BasePool := (.node gPool2p52_pool52Part0460
    gPool2p52_pool52Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0463 : BasePool := (.leaf ⟨((-2335, 5176, -1468), (-5240,
    -1825, 1900),
    (1220, 2068, 5351)), 3, 6, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0464 : BasePool := (.leaf ⟨((-2177, -2240, 4964), (5360,
    65,
    2380), (-964,
    5420, 2023)), 2, 2, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0465 : BasePool := (.node gPool2p52_pool52Part0463
    gPool2p52_pool52Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0466 : BasePool := (.node gPool2p52_pool52Part0462
    gPool2p52_pool52Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0467 : BasePool := (.leaf ⟨((-985, -4540, 3580), (5764,
    -1055, 248),
    (452, 3560, 4639)), 2, 3, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0468 : BasePool := (.leaf ⟨((-2335, -4924, -2168),
    (-3260,
    3175, -3700),
    (4280, -268, -4001)), 2, 6, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0469 : BasePool := (.node gPool2p52_pool52Part0467
    gPool2p52_pool52Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0470 : BasePool := (.leaf ⟨((2881, -3820, -3392), (5108,
    2215,
    1844), (80, -3860, 4415)), 3, 2, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0471 : BasePool := (.leaf ⟨((-1535, -4576, -3332), (5360,
    -65, -2380),
    (1820, -3668, 4199)), 3, 6, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0472 : BasePool := (.node gPool2p52_pool52Part0470
    gPool2p52_pool52Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0473 : BasePool := (.node gPool2p52_pool52Part0469
    gPool2p52_pool52Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0474 : BasePool := (.node gPool2p52_pool52Part0466
    gPool2p52_pool52Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0475 : BasePool := (.node gPool2p52_pool52Part0459
    gPool2p52_pool52Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0476 : BasePool := (.leaf ⟨((5695, -884,
    1088), (340, -3545, -4660), (1360, 4588, -3391)), 2, 5, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0477 : BasePool := (.leaf ⟨((-765, -2826,
    -5082), (1530, -5043, 2574), (-5610, -990, 1395)), 0, 6, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0478 : BasePool := (.node gPool2p52_pool52Part0476
    gPool2p52_pool52Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0479 : BasePool := (.leaf ⟨((-5185,
    2144, 1708), (1360, 5185, -2380), (-2380, -1708, -5081)), 2, 6, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0480 : BasePool := (.leaf ⟨((2465, 5320,
    140), (-4760, 2135, 2680), (2380, -1240, 5215)), 3, 0, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0481 : BasePool := (.node gPool2p52_pool52Part0479
    gPool2p52_pool52Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0482 : BasePool := (.node gPool2p52_pool52Part0478
    gPool2p52_pool52Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0483 : BasePool := (.leaf ⟨((-2637, -3570, -3834),
    (-4434,
    -765, 3762), (-2790, 4590, -2355)), 0, 3, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0484 : BasePool := (.leaf ⟨((3219, 4410, 2142), (-4410,
    1485, 3570), (2142, -3570, 4131)), 0, 2, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0485 : BasePool := (.node gPool2p52_pool52Part0483
    gPool2p52_pool52Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0486 : BasePool := (.leaf ⟨((-425, 760, -5800), (136,
    5815,
    752), (5848, -80, -439)), 2, 3, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0487 : BasePool := (.leaf ⟨((985,
    3820, 4340), (140, -4417, 3856), (5780, -544, -833)), 2, 6, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0488 : BasePool := (.node gPool2p52_pool52Part0486
    gPool2p52_pool52Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0489 : BasePool := (.node gPool2p52_pool52Part0485
    gPool2p52_pool52Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0490 : BasePool := (.node gPool2p52_pool52Part0482
    gPool2p52_pool52Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0491 : BasePool := (.leaf ⟨((-2249, 5120, 1768), (-2432,
    -2665, 4624), (4840, 1040, 3145)), 3, 2, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0492 : BasePool := (.leaf ⟨((985, -2452, 5236), (-5780,
    -289, 952), (-140, -5320, -2465)), 3, 6, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0493 : BasePool := (.node gPool2p52_pool52Part0491
    gPool2p52_pool52Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0494 : BasePool := (.leaf ⟨((-1535, 3248, 4636), (-4480,
    2239, -3052), (-3460, -4340, 1895)), 3, 6, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0495 : BasePool := (.leaf ⟨((1251, -3570, 4482), (-5730,
    -765, 990), (-18, -4590, -3651)), 0, 3, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0496 : BasePool := (.node gPool2p52_pool52Part0494
    gPool2p52_pool52Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0497 : BasePool := (.node gPool2p52_pool52Part0493
    gPool2p52_pool52Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0498 : BasePool := (.leaf ⟨((4505, 1972, -3196), (-1460,
    -3679, -4328), (-3460, 4120, -2335)), 3, 6, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0499 : BasePool := (.leaf ⟨((2835, 5094, -642), (4230,
    -2733, -3006), (-2910, 990, -4995)), 0, 6, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0500 : BasePool := (.node gPool2p52_pool52Part0498
    gPool2p52_pool52Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0501 : BasePool := (.leaf ⟨((2615, 4960, -1720), (4000,
    -3127, -2936), (-3400, 136, -4777)), 3, 5, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0502 : BasePool := (.leaf ⟨((3967, 2720, -3356), (2320,
    -5185, -1460), (-3644, -340, -4583)), 3, 3, 2,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0503 : BasePool := (.node gPool2p52_pool52Part0501
    gPool2p52_pool52Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0504 : BasePool := (.node gPool2p52_pool52Part0500
    gPool2p52_pool52Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0505 : BasePool := (.node gPool2p52_pool52Part0497
    gPool2p52_pool52Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0506 : BasePool := (.node gPool2p52_pool52Part0490
    gPool2p52_pool52Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0507 : BasePool := (.node gPool2p52_pool52Part0475
    gPool2p52_pool52Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0508 : BasePool := (.node gPool2p52_pool52Part0444
    gPool2p52_pool52Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0509 : BasePool := (.node gPool2p52_pool52Part0381
    gPool2p52_pool52Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p52_pool52Part0510 : BasePool := (.node gPool2p52_pool52Part0254
    gPool2p52_pool52Part0509)

/-- Generated certificate root. -/
noncomputable def pool52 : BasePool := gPool2p52_pool52Part0510

theorem pool52_ok : poolValid 17 23 dirs17 dirs23 pool52 = true := by
  decide +kernel

end Sun273568.Quad.Geo2
