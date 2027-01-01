/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable2

/-! # Quad Geo Pool2p38 -/

@[expose] public section

namespace Sun273568.Quad.Geo2
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool38` for the quad geo pool2p38 case. -/
noncomputable abbrev gPool2p38_pool38_part_0000 : BasePool := (.leaf ⟨((3367, -4444, 1820), (1444,
    -1183, -5560), (4580, 3640, 415)), 4, 1, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0001 : BasePool := (.leaf ⟨((4513, 3020, 2216), (-3700,
    4135,
    1900), (-584, -2860, 5087)), 4, 3, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0002 : BasePool := (.node gPool2p38_pool38_part_0000
    gPool2p38_pool38_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0003 : BasePool := (.leaf ⟨((-3145, -2992, -3944), (1360,
    -5015, 2720), (-4760, 544, 3383)), 2, 6, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0004 : BasePool := (.leaf ⟨((991, -88, -5780), (1480,
    -5665,
    340), (-5588, -1516, -935)), 3, 4, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0005 : BasePool := (.node gPool2p38_pool38_part_0003
    gPool2p38_pool38_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0006 : BasePool := (.node gPool2p38_pool38_part_0002
    gPool2p38_pool38_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0007 : BasePool := (.leaf ⟨((5405, 1610, 1610), (2254,
    -3197, -4370), (-322, 4646, -3565)), 1, 4, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0008 : BasePool := (.leaf ⟨((2945, -3040, 4060), (2128,
    -3521,
    -4180), (4604, 3572, -665)), 2, 1, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0009 : BasePool := (.node gPool2p38_pool38_part_0007
    gPool2p38_pool38_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0010 : BasePool := (.leaf ⟨((4735, 2140, 2720), (-3196,
    935,
    4828), (1328, -5380, 1921)), 2, 3, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0011 : BasePool := (.leaf ⟨((-3145, 2992, 3944), (-1360,
    -5015, 2720),
    (4760, 544, 3383)), 3, 6, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0012 : BasePool := (.node gPool2p38_pool38_part_0010
    gPool2p38_pool38_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0013 : BasePool := (.node gPool2p38_pool38_part_0009
    gPool2p38_pool38_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0014 : BasePool := (.node gPool2p38_pool38_part_0006
    gPool2p38_pool38_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0015 : BasePool := (.leaf ⟨((-1207, 4624, -3400), (1360,
    -3145, -4760), (-5576, -1768, -425)), 3, 1, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0016 : BasePool := (.leaf ⟨((-935, -340, 5780), (-1220,
    5735,
    140), (-5660, -1180, -985)), 4, 0, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0017 : BasePool := (.node gPool2p38_pool38_part_0015
    gPool2p38_pool38_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0018 : BasePool := (.leaf ⟨((1535, 4480, -3460), (1760,
    -3785,
    -4120), (-5380, 40, -2335)), 3, 0, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0019 : BasePool := (.leaf ⟨((5015, 1360, 2720), (2480,
    -4865, -2140),
    (1760, 2980, -4735)), 3, 0, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0020 : BasePool := (.node gPool2p38_pool38_part_0018
    gPool2p38_pool38_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0021 : BasePool := (.node gPool2p38_pool38_part_0017
    gPool2p38_pool38_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0022 : BasePool := (.leaf ⟨((-1895, -3460, 4340), (-340,
    -4505, -3740), (5540, -1460, 1255)), 4, 0, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0023 : BasePool := (.leaf ⟨((-4995, 2538, 1734), (2790,
    2355,
    4590), (1290, 4734, -3213)), 0, 5, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0024 : BasePool := (.node gPool2p38_pool38_part_0022
    gPool2p38_pool38_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0025 : BasePool := (.leaf ⟨((-45, 5178, -2754), (-5610,
    765,
    1530), (1710, 2646, 4947)), 0, 6, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0026 : BasePool := (.leaf ⟨((-3651, 18, 4590), (-4482,
    1251,
    -3570),
    (-990, -5730, -765)), 0, 4, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0027 : BasePool := (.node gPool2p38_pool38_part_0025
    gPool2p38_pool38_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0028 : BasePool := (.node gPool2p38_pool38_part_0024
    gPool2p38_pool38_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0029 : BasePool := (.node gPool2p38_pool38_part_0021
    gPool2p38_pool38_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0030 : BasePool := (.node gPool2p38_pool38_part_0014
    gPool2p38_pool38_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0031 : BasePool := (.leaf ⟨((-4125, 1638,
    -3834), (3510, 4275, -1950), (2250, -3666, -3987)), 0, 6, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0032 : BasePool := (.leaf ⟨((1225, 1240,
    -5600), (-296, -5705, -1328), (-5728, 560, -1129)), 1, 2, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0033 : BasePool := (.node gPool2p38_pool38_part_0031
    gPool2p38_pool38_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0034 : BasePool := (.leaf ⟨((3047,
    3860, -3196), (-2740, 4415, 2720), (4196, 80, 4097)), 1, 3, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0035 : BasePool := (.leaf ⟨((1727, 2000,
    -5236), (5600, -385, 1700), (236, -5500, -2023)), 1, 3, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0036 : BasePool := (.node gPool2p38_pool38_part_0034
    gPool2p38_pool38_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0037 : BasePool := (.node gPool2p38_pool38_part_0033
    gPool2p38_pool38_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0038 : BasePool := (.leaf ⟨((4169, 2000, 3608), (-208,
    5225,
    -2656), (-4120, 1760, 3785)), 1, 3, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0039 : BasePool := (.leaf ⟨((2273, -4540, 2936), (-5380,
    -2215, 740), (536, -2980, -5023)), 1, 3, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0040 : BasePool := (.node gPool2p38_pool38_part_0038
    gPool2p38_pool38_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0041 : BasePool := (.leaf ⟨((287, 4100, 4184), (700,
    4135,
    -4100), (-5816, 700, -287)), 1, 3, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0042 : BasePool := (.leaf ⟨((-2975, -2408, 4444), (3400,
    -4769, -308), (3740, 2420, 3815)), 1, 6, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0043 : BasePool := (.node gPool2p38_pool38_part_0041
    gPool2p38_pool38_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0044 : BasePool := (.node gPool2p38_pool38_part_0040
    gPool2p38_pool38_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0045 : BasePool := (.node gPool2p38_pool38_part_0037
    gPool2p38_pool38_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0046 : BasePool := (.leaf ⟨((-2215, -5420, -340), (-4748,
    2111, -2720), (2636, -752, -5185)), 3, 1,
    1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0047 : BasePool := (.leaf ⟨((-2945, -4060, 3040), (3332,
    -4199, -2380), (3824, 532, 4415)), 3, 1, 6,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0048 : BasePool := (.node gPool2p38_pool38_part_0046
    gPool2p38_pool38_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0049 : BasePool := (.leaf ⟨((-4583, 1460, -3356), (-340,
    5185, 2720), (3644, 2320, -3967)), 3, 3,
    16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0050 : BasePool := (.leaf ⟨((3785, 3880, 2240), (-40,
    -2903,
    5096), (4480, -3304, -1847)), 3, 5, 7,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0051 : BasePool := (.node gPool2p38_pool38_part_0049
    gPool2p38_pool38_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0052 : BasePool := (.node gPool2p38_pool38_part_0048
    gPool2p38_pool38_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0053 : BasePool := (.leaf ⟨((1985, -2420, -4960), (2860,
    -4057, 3124), (-4720, -3476, -193)),
    3, 5, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0054 : BasePool := (.leaf ⟨((-5185, 1360, -2380), (2240,
    -833, -5356), (-1580, -5644, 217)), 3, 6,
    2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0055 : BasePool := (.node gPool2p38_pool38_part_0053
    gPool2p38_pool38_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0056 : BasePool := (.leaf ⟨((-1985, 2516, 4912), (-2060,
    4505, -3140), (-5120, -2788, -641)), 3,
    6, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0057 : BasePool := (.leaf ⟨((65, -2240, 5420), (-5360,
    2177,
    964), (-2380, -4964, -2023)), 3, 6, 9,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0058 : BasePool := (.node gPool2p38_pool38_part_0056
    gPool2p38_pool38_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0059 : BasePool := (.node gPool2p38_pool38_part_0055
    gPool2p38_pool38_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0060 : BasePool := (.node gPool2p38_pool38_part_0052
    gPool2p38_pool38_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0061 : BasePool := (.node gPool2p38_pool38_part_0045
    gPool2p38_pool38_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0062 : BasePool := (.node gPool2p38_pool38_part_0030
    gPool2p38_pool38_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0063 : BasePool := (.leaf ⟨((3895, -88, 4384), (3160,
    -4009,
    -2888),
    (3040, 4280, -2615)), 3, 6, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0064 : BasePool := (.leaf ⟨((2975, -1700, -4760), (1948,
    -4711, 2900),
    (-4664, -3052, -1825)), 4, 1, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0065 : BasePool := (.node gPool2p38_pool38_part_0063
    gPool2p38_pool38_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0066 : BasePool := (.leaf ⟨((-2201, 2732, 4700), (-3820,
    -4385,
    760), (3868, -2776, 3425)), 4, 1, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0067 : BasePool := (.leaf ⟨((2023, 1700, -5236), (-3260,
    4865, 320),
    (4436, 2800, 2623)), 4, 2, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0068 : BasePool := (.node gPool2p38_pool38_part_0066
    gPool2p38_pool38_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0069 : BasePool := (.node gPool2p38_pool38_part_0065
    gPool2p38_pool38_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0070 : BasePool := (.leaf ⟨((2945, 1060, 4960), (-4,
    -5735,
    1228), (5072, -620, -2879)), 4, 2, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0071 : BasePool := (.leaf ⟨((2377, 4400, -3064), (-5360,
    1865,
    -1480), (-136, 3400, 4777)), 4, 2, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0072 : BasePool := (.node gPool2p38_pool38_part_0070
    gPool2p38_pool38_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0073 : BasePool := (.leaf ⟨((-865, 1720, -5540), (-5800,
    -353, 796), (-100, 5596, 1753)), 4, 5, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0074 : BasePool := (.leaf ⟨((-5015, -544, -2992), (-3040,
    745,
    4960), (-80, 5792, -919)), 4, 5, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0075 : BasePool := (.node gPool2p38_pool38_part_0073
    gPool2p38_pool38_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0076 : BasePool := (.node gPool2p38_pool38_part_0072
    gPool2p38_pool38_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0077 : BasePool := (.node gPool2p38_pool38_part_0069
    gPool2p38_pool38_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0078 : BasePool := (.leaf ⟨((-865, 100, 5800),
    (-100, 5863, -116), (-5800, -116, -863)), 4, 5, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0079 : BasePool := (.leaf ⟨((-1535, 5660, 80), (-5380,
    -1433, -1844), (-1760, -556, 5567)), 4, 5, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0080 : BasePool := (.node gPool2p38_pool38_part_0078
    gPool2p38_pool38_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0081 : BasePool := (.leaf ⟨((-4505, 908, 3644), (-340,
    5569, -1808), (-3740, -1600, -4225)), 4, 5, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0082 : BasePool := (.leaf ⟨((-2975, -3592, -3556),
    (-3400,
    -1631, 4492), (-3740, 4340, -1255)), 4, 5, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0083 : BasePool := (.node gPool2p38_pool38_part_0081
    gPool2p38_pool38_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0084 : BasePool := (.node gPool2p38_pool38_part_0080
    gPool2p38_pool38_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0085 : BasePool := (.leaf ⟨((3059, -4370,
    -2438), (-1610, -3565, 4370), (-4738, -1610, -3059)), 4, 2, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0086 : BasePool := (.leaf ⟨((-3145, 3560,
    3440), (-1768, 2999, -4720), (-4624, -3568, -535)), 1, 4, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0087 : BasePool := (.node gPool2p38_pool38_part_0085
    gPool2p38_pool38_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0088 : BasePool := (.leaf ⟨((5815, 520,
    -560), (520, 457, 5824), (560, -5824, 407)), 1, 6, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0089 : BasePool := (.leaf ⟨((935, -3796, -4372), (340,
    -4385, 3880), (-5780, -872, -479)), 1, 6, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0090 : BasePool := (.node gPool2p38_pool38_part_0088
    gPool2p38_pool38_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0091 : BasePool := (.node gPool2p38_pool38_part_0087
    gPool2p38_pool38_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0092 : BasePool := (.node gPool2p38_pool38_part_0084
    gPool2p38_pool38_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0093 : BasePool := (.node gPool2p38_pool38_part_0077
    gPool2p38_pool38_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0094 : BasePool := (.leaf ⟨((-2335, -5372, 296), (-5380,
    2329, -172), (40, -340, -5855)), 3, 6, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0095 : BasePool := (.leaf ⟨((-935,
    1292, 5644), (340, -5695, 1360), (5780, 544, 833)), 3, 6, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0096 : BasePool := (.node gPool2p38_pool38_part_0094
    gPool2p38_pool38_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0097 : BasePool := (.leaf ⟨((2585,
    -2860, -4420), (5044, -65, 2992), (-1508, -5120, 2431)), 1, 2, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0098 : BasePool := (.leaf ⟨((-4249, -940,
    3932), (3668, -3295, 3176), (1700, 4760, 2975)), 1, 3, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0099 : BasePool := (.node gPool2p38_pool38_part_0097
    gPool2p38_pool38_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0100 : BasePool := (.node gPool2p38_pool38_part_0096
    gPool2p38_pool38_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0101 : BasePool := (.leaf ⟨((-4199, 4060, 532), (-3332,
    -2945, -3824), (-2380, -3040, 4415)), 1, 3, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0102 : BasePool := (.leaf ⟨((-4865, -3040, -1220),
    (-2416,
    1855, 5012), (-2212, 4660, -2791)), 3, 2, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0103 : BasePool := (.node gPool2p38_pool38_part_0101
    gPool2p38_pool38_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0104 : BasePool := (.leaf ⟨((4903, -3196, 380), (2404,
    4097,
    3440), (-2140, -2720, 4735)), 4, 1, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0105 : BasePool := (.leaf ⟨((-3145, -3560, -3440), (1768,
    2999, -4720), (4624, -3568, -535)), 4, 1, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0106 : BasePool := (.node gPool2p38_pool38_part_0104
    gPool2p38_pool38_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0107 : BasePool := (.node gPool2p38_pool38_part_0103
    gPool2p38_pool38_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0108 : BasePool := (.node gPool2p38_pool38_part_0100
    gPool2p38_pool38_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0109 : BasePool := (.leaf ⟨((-2431, 4420, 2992), (-1508,
    2585, -5044), (-5120, -2860, 65)), 4, 2,
    15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0110 : BasePool := (.leaf ⟨((4097, -2720, 3196), (1904,
    5185, 1972), (-3740, -340, 4505)), 4, 2, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0111 : BasePool := (.node gPool2p38_pool38_part_0109
    gPool2p38_pool38_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0112 : BasePool := (.leaf ⟨((989, -5198, 2530), (-598,
    2461,
    5290), (-5750, -1150, -115)), 4, 1, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0113 : BasePool := (.leaf ⟨((4097, 2720, -3196), (-1904,
    5185, 1972), (3740, -340, 4505)), 1, 3, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0114 : BasePool := (.node gPool2p38_pool38_part_0112
    gPool2p38_pool38_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0115 : BasePool := (.node gPool2p38_pool38_part_0111
    gPool2p38_pool38_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0116 : BasePool := (.leaf ⟨((4135, 3020, -2860), (-3740,
    935, -4420), (-1820, 4940, 2585)), 4, 0, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0117 : BasePool := (.leaf ⟨((-4995, -2538, -1734),
    (-2790,
    2355, 4590), (-1290, 4734, -3213)), 0, 5, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0118 : BasePool := (.node gPool2p38_pool38_part_0116
    gPool2p38_pool38_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0119 : BasePool := (.leaf ⟨((1825, 5332, 1624), (2900,
    551,
    -5068), (-4760, 2380, -2465)), 1, 6, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0120 : BasePool := (.leaf ⟨((4735, -2140, 2720), (3196,
    935,
    -4828), (1328, 5380, 1921)), 4, 3, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0121 : BasePool := (.node gPool2p38_pool38_part_0119
    gPool2p38_pool38_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0122 : BasePool := (.node gPool2p38_pool38_part_0118
    gPool2p38_pool38_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0123 : BasePool := (.node gPool2p38_pool38_part_0115
    gPool2p38_pool38_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0124 : BasePool := (.node gPool2p38_pool38_part_0108
    gPool2p38_pool38_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0125 : BasePool := (.node gPool2p38_pool38_part_0093
    gPool2p38_pool38_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0126 : BasePool := (.node gPool2p38_pool38_part_0062
    gPool2p38_pool38_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0127 : BasePool := (.leaf ⟨((-3545, 3932, -2524), (3140,
    4351, 2368),
    (3460, 80, -4735)), 4, 5, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0128 : BasePool := (.leaf ⟨((5015, 2896, 928), (-1360,
    535,
    5680), (2720,
    -5072, 1129)), 4, 5, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0129 : BasePool := (.node gPool2p38_pool38_part_0127
    gPool2p38_pool38_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0130 : BasePool := (.leaf ⟨((3565, 322, 4646), (-1610,
    -5405, 1610), (4370,
    -2254, -3197)), 2, 5, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0131 : BasePool := (.leaf ⟨((4225, 4000, 740), (1600,
    -2615,
    5000), (3740, -3400,
    -2975)), 2, 0, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0132 : BasePool := (.node gPool2p38_pool38_part_0130
    gPool2p38_pool38_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0133 : BasePool := (.node gPool2p38_pool38_part_0129
    gPool2p38_pool38_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0134 : BasePool := (.leaf ⟨((-2665, 5120, -1040), (2240,
    65,
    -5420),
    (-4720, -2860, -1985)), 2, 0, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0135 : BasePool := (.leaf ⟨((865, -1720, -5540), (-3560,
    4265, -1880),
    (4580, 3640, -415)), 3, 0, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0136 : BasePool := (.node gPool2p38_pool38_part_0134
    gPool2p38_pool38_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0137 : BasePool := (.leaf ⟨((-425, -4760, -3400), (760,
    -3425, 4700),
    (-5800, -100, 865)), 2, 0, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0138 : BasePool := (.leaf ⟨((-2945, 1060, -4960), (4060,
    -2945, -3040), (-3040,
    -4960, 745)), 2, 0, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0139 : BasePool := (.node gPool2p38_pool38_part_0137
    gPool2p38_pool38_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0140 : BasePool := (.node gPool2p38_pool38_part_0136
    gPool2p38_pool38_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0141 : BasePool := (.node gPool2p38_pool38_part_0133
    gPool2p38_pool38_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0142 : BasePool := (.leaf ⟨((-4221, -1722, -3690), (1722,
    -5571, 630), (-3690, -630, 4515)), 0, 4, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0143 : BasePool := (.leaf ⟨((2881, -3392, -3820), (-80,
    -4415,
    3860), (-5108, -1844, -2215)), 2, 1, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0144 : BasePool := (.node gPool2p38_pool38_part_0142
    gPool2p38_pool38_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0145 : BasePool := (.leaf ⟨((2585, -2860, 4420), (5044,
    -65, -2992), (1508, 5120, 2431)), 2, 3, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0146 : BasePool := (.leaf ⟨((-1249, -4840, -3068),
    (-4568,
    -1055,
    3524), (-3460, 3140, -3545)), 2, 3, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0147 : BasePool := (.node gPool2p38_pool38_part_0145
    gPool2p38_pool38_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0148 : BasePool := (.node gPool2p38_pool38_part_0144
    gPool2p38_pool38_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0149 : BasePool := (.leaf ⟨((5087, -1900, -2216),
    (2860, 4135, 3020), (584, -3700, 4513)), 2, 3, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0150 : BasePool := (.leaf ⟨((935, -340, -5780), (1516,
    5665, -88), (5588, -1480, 991)), 2, 3, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0151 : BasePool := (.node gPool2p38_pool38_part_0149
    gPool2p38_pool38_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0152 : BasePool := (.leaf ⟨((2431, -560, -5308), (-3808,
    3905, -2156), (3740, 4340, 1255)), 2, 3, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0153 : BasePool := (.leaf ⟨((-3145, -1768, 4624), (-3560,
    -2999,
    -3568), (3440, -4720, 535)), 2, 6, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0154 : BasePool := (.node gPool2p38_pool38_part_0152
    gPool2p38_pool38_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0155 : BasePool := (.node gPool2p38_pool38_part_0151
    gPool2p38_pool38_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0156 : BasePool := (.node gPool2p38_pool38_part_0148
    gPool2p38_pool38_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0157 : BasePool := (.node gPool2p38_pool38_part_0141
    gPool2p38_pool38_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0158 : BasePool := (.leaf ⟨((-457,
    -5576, 1760), (-5176, 1207, 2480), (-2720, -1360, -5015)), 3, 1, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0159 : BasePool := (.leaf ⟨((2977, 4940,
    -1064), (-4940, 2585, -1820), (-1064, 1820, 5473)), 3, 2, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0160 : BasePool := (.node gPool2p38_pool38_part_0158
    gPool2p38_pool38_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0161 : BasePool := (.leaf ⟨((425,
    -4760, -3400), (1064, 3415, -4648), (5752, -280, 1111)), 3, 2, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0162 : BasePool := (.leaf ⟨((5087, 1900,
    2216), (-2860, 4135, 3020), (-584, -3700, 4513)), 3, 2, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0163 : BasePool := (.node gPool2p38_pool38_part_0161
    gPool2p38_pool38_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0164 : BasePool := (.node gPool2p38_pool38_part_0160
    gPool2p38_pool38_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0165 : BasePool := (.leaf ⟨((425,
    -5240, 2600), (-136, -2615, -5248), (5848, 320, -311)), 3, 2, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0166 : BasePool := (.leaf ⟨((415, 5660,
    1480), (-5540, 857, -1724), (-1880, -1276, 5407)), 3, 5, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0167 : BasePool := (.node gPool2p38_pool38_part_0165
    gPool2p38_pool38_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0168 : BasePool := (.leaf ⟨((4301, 782,
    3910), (-3818, -851, 4370), (1150, -5750, -115)), 2, 4, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0169 : BasePool := (.leaf ⟨((415, 3304, -4828),
    (-3640, 3935, 2380), (4580, 2828, 2329)), 2, 5, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0170 : BasePool := (.node gPool2p38_pool38_part_0168
    gPool2p38_pool38_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0171 : BasePool := (.node gPool2p38_pool38_part_0167
    gPool2p38_pool38_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0172 : BasePool := (.node gPool2p38_pool38_part_0164
    gPool2p38_pool38_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0173 : BasePool := (.leaf ⟨((2975,
    -1700, 4760), (-3932, -4249, 940), (3176, -3668, -3295)), 3, 4, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0174 : BasePool := (.leaf ⟨((-4995, -990,
    -2910), (-3006, 2733, 4230), (642, 5094, -2835)), 0, 4, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0175 : BasePool := (.node gPool2p38_pool38_part_0173
    gPool2p38_pool38_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0176 : BasePool := (.leaf ⟨((-487,
    -5716, -1220), (2284, -1313, 5240), (-5380, -40, 2335)), 2, 1, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0177 : BasePool := (.leaf ⟨((-65, -5360,
    -2380), (4576, -1535, 3332), (-3668, -1820, 4199)), 2, 3, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0178 : BasePool := (.node gPool2p38_pool38_part_0176
    gPool2p38_pool38_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0179 : BasePool := (.node gPool2p38_pool38_part_0175
    gPool2p38_pool38_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0180 : BasePool := (.leaf ⟨((-3815, 1540, -4180), (1276,
    -4895, -2968), (-4268, -2840, 2849)), 2, 3, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0181 : BasePool := (.leaf ⟨((425, 5240, -2600), (136,
    -2615,
    -5248), (-5848, 320, -311)), 2, 3, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0182 : BasePool := (.node gPool2p38_pool38_part_0180
    gPool2p38_pool38_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0183 : BasePool := (.leaf ⟨((-3521, 2128, -4180), (-3040,
    2945, 4060), (3572, 4604, -665)), 2, 4, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0184 : BasePool := (.leaf ⟨((-2713, 3484, 3860), (-4316,
    -3937, 520), (2900, -2600, 4385)), 3, 4, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0185 : BasePool := (.node gPool2p38_pool38_part_0183
    gPool2p38_pool38_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0186 : BasePool := (.node gPool2p38_pool38_part_0182
    gPool2p38_pool38_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0187 : BasePool := (.node gPool2p38_pool38_part_0179
    gPool2p38_pool38_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0188 : BasePool := (.node gPool2p38_pool38_part_0172
    gPool2p38_pool38_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0189 : BasePool := (.node gPool2p38_pool38_part_0157
    gPool2p38_pool38_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0190 : BasePool := (.leaf ⟨((-5537, -884, -1720), (-1484,
    5287, 2060), (1240, 2380,
    -5215)), 2, 4, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0191 : BasePool := (.leaf ⟨((2329, 340, -5372), (2380,
    5185,
    1360), (4828, -2720, 1921)),
    1, 3, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0192 : BasePool := (.node gPool2p38_pool38_part_0190
    gPool2p38_pool38_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0193 : BasePool := (.leaf ⟨((-2335, -40, -5380), (4120,
    -3785, -1760), (-3460, -4480,
    1535)), 1, 0, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0194 : BasePool := (.leaf ⟨((865, 100, 5800), (-4700,
    -3425,
    760), (3400, -4760, -425)), 1,
    0, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0195 : BasePool := (.node gPool2p38_pool38_part_0193
    gPool2p38_pool38_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0196 : BasePool := (.node gPool2p38_pool38_part_0192
    gPool2p38_pool38_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0197 : BasePool := (.leaf ⟨((-665, 1540, -5620), (4180,
    -3815, -1540), (-4060, -4180,
    -665)), 2, 0, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0198 : BasePool := (.leaf ⟨((-2215, 3860, 3820), (-2980,
    2585, -4340), (-4540, -3580, 985)),
    2, 0, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0199 : BasePool := (.node gPool2p38_pool38_part_0197
    gPool2p38_pool38_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0200 : BasePool := (.leaf ⟨((-415, 5540, -1880), (4580,
    -865, -3560), (-3640, -1720,
    -4265)), 2, 0, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0201 : BasePool := (.leaf ⟨((-765, 4590, -3570), (-3762,
    2355, 3834), (4434, 2790,
    2637)), 0, 2, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0202 : BasePool := (.node gPool2p38_pool38_part_0200
    gPool2p38_pool38_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0203 : BasePool := (.node gPool2p38_pool38_part_0199
    gPool2p38_pool38_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0204 : BasePool := (.node gPool2p38_pool38_part_0196
    gPool2p38_pool38_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0205 : BasePool := (.leaf ⟨((-45, 1710, 5610), (5742,
    1155,
    -306),
    (-1194, 5490, -1683)), 0, 3, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0206 : BasePool := (.leaf ⟨((4515, -1710, 3330), (-2718,
    -5085, 1074), (2574,
    -2370, -4707)), 0, 3, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0207 : BasePool := (.node gPool2p38_pool38_part_0205
    gPool2p38_pool38_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0208 : BasePool := (.leaf ⟨((5571, -630, 1722), (-630,
    4515,
    3690),
    (-1722, -3690, 4221)), 0, 3, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0209 : BasePool := (.leaf ⟨((-3645, 2754, -3678), (4590,
    2397, -2754),
    (210, -4590, -3645)), 0, 5, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0210 : BasePool := (.node gPool2p38_pool38_part_0208
    gPool2p38_pool38_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0211 : BasePool := (.node gPool2p38_pool38_part_0207
    gPool2p38_pool38_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0212 : BasePool := (.leaf ⟨((765, -102, 5814), (-1290,
    5715,
    270), (-5670, -1314, 723)), 0, 5, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0213 : BasePool := (.leaf ⟨((-1965, -3330, -4410), (4770,
    1341,
    -3138), (2790, -4638, 2259)), 0, 6, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0214 : BasePool := (.node gPool2p38_pool38_part_0212
    gPool2p38_pool38_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0215 : BasePool := (.leaf ⟨((2615, -4000, 3400), (1600,
    4225, 3740), (-5000, -740, 2975)), 2, 0, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0216 : BasePool := (.leaf ⟨((-535, -1360, 5680), (2320,
    5185,
    1460), (-5360, 2380, 65)), 2, 0, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0217 : BasePool := (.node gPool2p38_pool38_part_0215
    gPool2p38_pool38_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0218 : BasePool := (.node gPool2p38_pool38_part_0214
    gPool2p38_pool38_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0219 : BasePool := (.node gPool2p38_pool38_part_0211
    gPool2p38_pool38_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0220 : BasePool := (.node gPool2p38_pool38_part_0204
    gPool2p38_pool38_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0221 : BasePool := (.leaf ⟨((-2637,
    -3570, 3834), (-4434, -765, -3762), (2790, -4590, -2355)), 0, 2, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0222 : BasePool := (.leaf ⟨((1683,
    -3894, 4050), (-5610, -1395, 990), (306, -4158, -4125)), 0, 4, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0223 : BasePool := (.node gPool2p38_pool38_part_0221
    gPool2p38_pool38_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0224 : BasePool := (.leaf ⟨((-765, -1530, 5610), (-4230,
    4029, 522), (-3990, -3978, -1629)), 0, 5, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0225 : BasePool := (.leaf ⟨((2205, -978, -5346), (2910,
    5085, 270), (4590, -2754, 2397)), 0, 6, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0226 : BasePool := (.node gPool2p38_pool38_part_0224
    gPool2p38_pool38_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0227 : BasePool := (.node gPool2p38_pool38_part_0223
    gPool2p38_pool38_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0228 : BasePool := (.leaf ⟨((-675, -1614, -5598), (1950,
    -5373, 1314), (-5490, -1710, 1155)), 0, 6, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0229 : BasePool := (.leaf ⟨((1943, 3824, -4000), (-4624,
    -1207, -3400), (-3040, 4280, 2615)), 1, 1, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0230 : BasePool := (.node gPool2p38_pool38_part_0228
    gPool2p38_pool38_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0231 : BasePool := (.leaf ⟨((5471, -472, 2060), (-760,
    4895,
    3140), (-1972, -3196, 4505)), 1, 1, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0232 : BasePool := (.leaf ⟨((-1481, -5408, 1720), (3040,
    745, 4960), (-4792, 2144, 2615)), 1, 1, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0233 : BasePool := (.node gPool2p38_pool38_part_0231
    gPool2p38_pool38_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0234 : BasePool := (.node gPool2p38_pool38_part_0230
    gPool2p38_pool38_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0235 : BasePool := (.node gPool2p38_pool38_part_0227
    gPool2p38_pool38_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0236 : BasePool := (.leaf ⟨((2975, 1700, 4760), (-4828,
    -679, 3260), (1496, -5572, 1055)),
    1, 1, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0237 : BasePool := (.leaf ⟨((1313, 3860, -4216), (-5420,
    2215, 340), (1816, 3820, 4063)), 1, 2, 1,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0238 : BasePool := (.node gPool2p38_pool38_part_0236
    gPool2p38_pool38_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0239 : BasePool := (.leaf ⟨((-1921, -1360, 5372), (-128,
    5695, 1396), (-5540, 340, -1895)), 1, 2, 2,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0240 : BasePool := (.leaf ⟨((-3391, -1360, -4588),
    (-1088,
    5695, -884), (4660, 340, -3545)), 1, 2, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0241 : BasePool := (.node gPool2p38_pool38_part_0239
    gPool2p38_pool38_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0242 : BasePool := (.node gPool2p38_pool38_part_0238
    gPool2p38_pool38_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0243 : BasePool := (.leaf ⟨((3041, -3580, 3512), (-4988,
    -2585, 1684), (520, -3860, -4385)), 1, 3,
    7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0244 : BasePool := (.leaf ⟨((95, 4940, -3160), (-5644,
    935,
    1292), (1592, 3020, 4769)), 1, 3, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0245 : BasePool := (.node gPool2p38_pool38_part_0243
    gPool2p38_pool38_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0246 : BasePool := (.leaf ⟨((-679, -4828, 3260), (1700,
    2975, 4760), (-5572, 1496, 1055)), 1, 4, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0247 : BasePool := (.leaf ⟨((3295, -4760, 940), (2632,
    799,
    -5180), (4076, 3332, 2585)), 1, 4, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0248 : BasePool := (.node gPool2p38_pool38_part_0246
    gPool2p38_pool38_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0249 : BasePool := (.node gPool2p38_pool38_part_0245
    gPool2p38_pool38_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0250 : BasePool := (.node gPool2p38_pool38_part_0242
    gPool2p38_pool38_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0251 : BasePool := (.node gPool2p38_pool38_part_0235
    gPool2p38_pool38_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0252 : BasePool := (.node gPool2p38_pool38_part_0220
    gPool2p38_pool38_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0253 : BasePool := (.node gPool2p38_pool38_part_0189
    gPool2p38_pool38_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0254 : BasePool := (.node gPool2p38_pool38_part_0126
    gPool2p38_pool38_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0255 : BasePool := (.leaf ⟨((1225, -5600, 1240), (1888,
    1591,
    5320), (-5416, -712, 2135)), 1, 4, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0256 : BasePool := (.leaf ⟨((-2431, -2992, -4420), (5120,
    65, -2860),
    (1508, -5044, 2585)), 1, 4, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0257 : BasePool := (.node gPool2p38_pool38_part_0255
    gPool2p38_pool38_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0258 : BasePool := (.leaf ⟨((4735, -1328, 3196), (-2720,
    1921, 4828),
    (-2140, -5380, 935)), 1, 5, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0259 : BasePool := (.leaf ⟨((-1985, -2516, 4912), (2060,
    4505, 3140), (-5120,
    2788, -641)), 1, 5, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0260 : BasePool := (.node gPool2p38_pool38_part_0258
    gPool2p38_pool38_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0261 : BasePool := (.node gPool2p38_pool38_part_0257
    gPool2p38_pool38_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0262 : BasePool := (.leaf ⟨((2215, -3860, 3820), (-5420,
    -1313,
    1816), (-340, -4216, -4063)), 1, 5, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0263 : BasePool := (.leaf ⟨((-2335, 296, 5372), (40,
    -5855,
    340),
    (5380, 172, 2329)), 1, 6, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0264 : BasePool := (.node gPool2p38_pool38_part_0262
    gPool2p38_pool38_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0265 : BasePool := (.leaf ⟨((985, -1484, -5588), (4340,
    3935, -280),
    (3820, -4088, 1759)), 1, 6, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0266 : BasePool := (.leaf ⟨((865, 1528, 5596), (-1720,
    5471,
    -1228), (-5540,
    -1460, 1255)), 1, 6, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0267 : BasePool := (.node gPool2p38_pool38_part_0265
    gPool2p38_pool38_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0268 : BasePool := (.node gPool2p38_pool38_part_0264
    gPool2p38_pool38_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0269 : BasePool := (.node gPool2p38_pool38_part_0261
    gPool2p38_pool38_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0270 : BasePool := (.leaf ⟨((-4505, 3244, -1892), (340,
    3295, 4840), (3740, 3608, -2719)), 1, 6, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0271 : BasePool := (.leaf ⟨((-2527, 1160, 5164), (-2680,
    -5215,
    -140), (4564, -2420, 2777)), 2, 2, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0272 : BasePool := (.node gPool2p38_pool38_part_0270
    gPool2p38_pool38_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0273 : BasePool := (.leaf ⟨((-2329, -340, -5372), (-172,
    5855,
    -296), (5380, 40, -2335)), 2, 2, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0274 : BasePool := (.leaf ⟨((-1375, -5260, 2200), (5644,
    -935, 1292),
    (-808, 2420, 5281)), 2, 2, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0275 : BasePool := (.node gPool2p38_pool38_part_0273
    gPool2p38_pool38_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0276 : BasePool := (.node gPool2p38_pool38_part_0272
    gPool2p38_pool38_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0277 : BasePool := (.leaf ⟨((3713, -1180, 4384), (-4540,
    -985,
    3580), (16, -5660, -1537)), 2, 2, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0278 : BasePool := (.leaf ⟨((359, -700, 5812), (2212,
    -5375,
    -784),
    (5420, 2240, -65)), 2, 2, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0279 : BasePool := (.node gPool2p38_pool38_part_0277
    gPool2p38_pool38_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0280 : BasePool := (.leaf ⟨((2465, 4340, -3080), (5236,
    -2585, 548),
    (-952, -2980, -4961)), 2, 2, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0281 : BasePool := (.leaf ⟨((-2975, -4760, 1700), (4216,
    -3425, -2212),
    (2788, 100, 5159)), 2, 2, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0282 : BasePool := (.node gPool2p38_pool38_part_0280
    gPool2p38_pool38_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0283 : BasePool := (.node gPool2p38_pool38_part_0279
    gPool2p38_pool38_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0284 : BasePool := (.node gPool2p38_pool38_part_0276
    gPool2p38_pool38_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0285 : BasePool := (.node gPool2p38_pool38_part_0269
    gPool2p38_pool38_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0286 : BasePool := (.leaf ⟨((-4135, 3740,
    -1820), (-476, -2975, -5032), (-4132, -3400, 2401)), 2, 3, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0287 : BasePool := (.leaf ⟨((-767, -5120,
    2756), (5680, -65, 1460), (-1244, 2860, 4967)), 2, 3, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0288 : BasePool := (.node gPool2p38_pool38_part_0286
    gPool2p38_pool38_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0289 : BasePool := (.leaf ⟨((-1847, 4480,
    -3304), (2240, 3785, 3880), (5096, -40, -2903)), 2, 3, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0290 : BasePool := (.leaf ⟨((-4063, -3400,
    -2516), (3560, -865, -4580), (2284, -4700, 2663)), 2, 3, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0291 : BasePool := (.node gPool2p38_pool38_part_0289
    gPool2p38_pool38_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0292 : BasePool := (.node gPool2p38_pool38_part_0288
    gPool2p38_pool38_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0293 : BasePool := (.leaf ⟨((1831, 2980, -4708), (892,
    4735,
    3344), (5500, -1760, 1025)), 2, 3, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0294 : BasePool := (.leaf ⟨((1921,
    -2720, -4828), (-3728, -4415, 1004), (-4100, 2740, -3175)), 2, 3, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0295 : BasePool := (.node gPool2p38_pool38_part_0293
    gPool2p38_pool38_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0296 : BasePool := (.leaf ⟨((1375, 2740, 5000), (1396,
    4825,
    -3028), (-5528, 1900, 479)), 2, 3, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0297 : BasePool := (.leaf ⟨((1255,
    -4340, 3740), (4492, -1631, -3400), (3556, 3592, 2975)), 2, 4, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0298 : BasePool := (.node gPool2p38_pool38_part_0296
    gPool2p38_pool38_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0299 : BasePool := (.node gPool2p38_pool38_part_0295
    gPool2p38_pool38_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0300 : BasePool := (.node gPool2p38_pool38_part_0292
    gPool2p38_pool38_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0301 : BasePool := (.leaf ⟨((-3073, 4964, -560), (3964,
    2023, -3820), (-3040, -2380, -4415)), 2, 4, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0302 : BasePool := (.leaf ⟨((1255, -5540, 1460), (388,
    -1409, -5680), (5716, 1312, 65)), 2, 4, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0303 : BasePool := (.node gPool2p38_pool38_part_0301
    gPool2p38_pool38_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0304 : BasePool := (.leaf ⟨((1193, -2824, -5000), (5624,
    -457, 1600), (-1160, -5120, 2615)), 2, 4, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0305 : BasePool := (.leaf ⟨((-3553, -3196, 3400), (-4604,
    3097, -1900), (-760, -3820, -4385)), 2, 4, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0306 : BasePool := (.node gPool2p38_pool38_part_0304
    gPool2p38_pool38_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0307 : BasePool := (.node gPool2p38_pool38_part_0303
    gPool2p38_pool38_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0308 : BasePool := (.leaf ⟨((2303, -1504, -5180), (4496,
    3647, 940), (2980, -4340, 2585)), 2, 4, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0309 : BasePool := (.leaf ⟨((-3743, 1976, -4060), (3976,
    -1057, -4180), (-2140, -5420, -665)), 4, 1, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0310 : BasePool := (.node gPool2p38_pool38_part_0308
    gPool2p38_pool38_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0311 : BasePool := (.leaf ⟨((4505, -1460, 3460), (1972,
    -3679, -4120), (3196, 4328, -2335)), 4, 1, 17,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0312 : BasePool := (.leaf ⟨((-985, -140, -5780), (-5236,
    -2465, 952), (-2452, 5320, 289)), 4, 2, 1,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0313 : BasePool := (.node gPool2p38_pool38_part_0311
    gPool2p38_pool38_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0314 : BasePool := (.node gPool2p38_pool38_part_0310
    gPool2p38_pool38_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0315 : BasePool := (.node gPool2p38_pool38_part_0307
    gPool2p38_pool38_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0316 : BasePool := (.node gPool2p38_pool38_part_0300
    gPool2p38_pool38_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0317 : BasePool := (.node gPool2p38_pool38_part_0285
    gPool2p38_pool38_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0318 : BasePool := (.leaf ⟨((4415, -560, 3820), (-3136,
    -3905,
    3052), (2252, -4340, -3239)), 4, 2, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0319 : BasePool := (.leaf ⟨((2839, 2720, 4352), (352,
    -5065,
    2936),
    (5120, -1160, -2615)), 4, 2, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0320 : BasePool := (.node gPool2p38_pool38_part_0318
    gPool2p38_pool38_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0321 : BasePool := (.leaf ⟨((-4993, 3040, -476), (-2800,
    -4865,
    -1700), (-1276, -1220, 5593)), 4, 3, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0322 : BasePool := (.leaf ⟨((4375, 2240, 3200), (-3904,
    2665, 3472),
    (-128, -4720, 3479)), 4, 3, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0323 : BasePool := (.node gPool2p38_pool38_part_0321
    gPool2p38_pool38_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0324 : BasePool := (.node gPool2p38_pool38_part_0320
    gPool2p38_pool38_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0325 : BasePool := (.leaf ⟨((-4697, 1820, -3004), (-3460,
    -1535, 4480), (604, 5360, 2303)), 4, 3, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0326 : BasePool := (.leaf ⟨((1433, -5660, 556), (5380,
    1535,
    1760), (-1844, 80, 5567)), 4, 3, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0327 : BasePool := (.node gPool2p38_pool38_part_0325
    gPool2p38_pool38_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0328 : BasePool := (.leaf ⟨((3455, -4448, 1636), (3440,
    961,
    -4652), (3260, 3700, 3175)), 4, 5, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0329 : BasePool := (.leaf ⟨((2215, -4132, 3524), (5380,
    1151, -2032),
    (740, 4000, 4225)), 4, 5, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0330 : BasePool := (.node gPool2p38_pool38_part_0328
    gPool2p38_pool38_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0331 : BasePool := (.node gPool2p38_pool38_part_0327
    gPool2p38_pool38_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0332 : BasePool := (.node gPool2p38_pool38_part_0324
    gPool2p38_pool38_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0333 : BasePool := (.leaf ⟨((-1535, 1820, 5360), (3460,
    4697, -604), (-4480, 3004, -2303)), 4, 5, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0334 : BasePool := (.leaf ⟨((5185, -2740, 80), (-340,
    -473,
    5836), (-2720, -5164, -577)), 4, 5, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0335 : BasePool := (.node gPool2p38_pool38_part_0333
    gPool2p38_pool38_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0336 : BasePool := (.leaf ⟨((-425, 5576, -1768), (5240,
    -425,
    -2600), (-2600, -1768, -4951)), 4, 6, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0337 : BasePool := (.leaf ⟨((-4735, -2816, -2012),
    (-3440,
    3455,
    3260), (-380, 3812, -4441)), 4, 6, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0338 : BasePool := (.node gPool2p38_pool38_part_0336
    gPool2p38_pool38_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0339 : BasePool := (.node gPool2p38_pool38_part_0335
    gPool2p38_pool38_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0340 : BasePool := (.leaf ⟨((985, 3356, -4708),
    (-5660, -415, -1480), (-1180, 4792, 3169)), 4, 6, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0341 : BasePool := (.leaf ⟨((-5185, 1708, -2144),
    (-2380, -5081, 1708), (-1360, 2380, 5185)), 4, 6, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0342 : BasePool := (.node gPool2p38_pool38_part_0340
    gPool2p38_pool38_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0343 : BasePool := (.leaf ⟨((-115, 4370,
    -3910), (-2530, -3565, -3910), (-5290, 1610, 1955)), 1, 0, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0344 : BasePool := (.leaf ⟨((897, 5796, 0),
    (-5796, 897, 0), (0, 0, 5865)), 0, 1, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0345 : BasePool := (.node gPool2p38_pool38_part_0343
    gPool2p38_pool38_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0346 : BasePool := (.node gPool2p38_pool38_part_0342
    gPool2p38_pool38_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0347 : BasePool := (.node gPool2p38_pool38_part_0339
    gPool2p38_pool38_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0348 : BasePool := (.node gPool2p38_pool38_part_0332
    gPool2p38_pool38_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0349 : BasePool := (.leaf ⟨((3105,
    1656, -4692), (2760, -5175, 0), (-4140, -2208, -3519)), 0, 5, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0350 : BasePool := (.leaf ⟨((5405, 1610,
    -1610), (-322, -3565, -4646), (-2254, 4370, -3197)), 2, 2, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0351 : BasePool := (.node gPool2p38_pool38_part_0349
    gPool2p38_pool38_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0352 : BasePool := (.leaf ⟨((-5705,
    1360, -40), (-1360, -5695, 340), (40, 340, 5855)), 2, 0, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0353 : BasePool := (.leaf ⟨((-535, -5680, 1360),
    (5360, 65, 2380), (-2320, 1460, 5185)), 2, 0, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0354 : BasePool := (.node gPool2p38_pool38_part_0352
    gPool2p38_pool38_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0355 : BasePool := (.node gPool2p38_pool38_part_0351
    gPool2p38_pool38_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0356 : BasePool := (.leaf ⟨((2615, 1160,
    -5120), (-1720, -5215, -2060), (-4960, 2420, -1985)), 2, 0, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0357 : BasePool := (.leaf ⟨((-2135, 5000,
    -2200), (2200, -1375, -5260), (-5000, -2740, -1375)), 4, 0, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0358 : BasePool := (.node gPool2p38_pool38_part_0356
    gPool2p38_pool38_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0359 : BasePool := (.leaf ⟨((-1059,
    5562, -1530), (1062, -1341, -5610), (-5670, -1290, -765)), 0, 4, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0360 : BasePool := (.leaf ⟨((-1341,
    -1062, 5610), (-5562, -1059, -1530), (1290, -5670, -765)), 0, 4, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0361 : BasePool := (.node gPool2p38_pool38_part_0359
    gPool2p38_pool38_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0362 : BasePool := (.node gPool2p38_pool38_part_0358
    gPool2p38_pool38_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0363 : BasePool := (.node gPool2p38_pool38_part_0355
    gPool2p38_pool38_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0364 : BasePool := (.leaf ⟨((5085, -1074, 2718), (2370,
    4707, -2574), (-1710, 3330, 4515)), 0, 5, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0365 : BasePool := (.leaf ⟨((2497, 5260, -704), (-340,
    935,
    5780), (5296, -2420, 703)), 1, 2, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0366 : BasePool := (.node gPool2p38_pool38_part_0364
    gPool2p38_pool38_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0367 : BasePool := (.leaf ⟨((2585, -5236, 548), (-4340,
    -2465, -3080), (2980, 952, -4961)), 1, 6, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0368 : BasePool := (.leaf ⟨((-1255, 4340, -3740), (2156,
    3905, 3808), (5308, -560, -2431)), 2, 2, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0369 : BasePool := (.node gPool2p38_pool38_part_0367
    gPool2p38_pool38_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0370 : BasePool := (.node gPool2p38_pool38_part_0366
    gPool2p38_pool38_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0371 : BasePool := (.leaf ⟨((-457, 1760, -5576), (2720,
    5015, 1360), (5176, -2480, -1207)), 2, 2, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0372 : BasePool := (.leaf ⟨((-3415, 4760, 280), (1064,
    425,
    5752), (4648, 3400, -1111)), 2, 2, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0373 : BasePool := (.node gPool2p38_pool38_part_0371
    gPool2p38_pool38_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0374 : BasePool := (.leaf ⟨((4951, 1720, -2632), (632,
    4265,
    3976), (3080, -3640, 3415)), 2, 2, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0375 : BasePool := (.leaf ⟨((-1025,
    -3740, 4400), (5764, -935, 548), (352, 4420, 3839)), 2, 3, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0376 : BasePool := (.node gPool2p38_pool38_part_0374
    gPool2p38_pool38_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0377 : BasePool := (.node gPool2p38_pool38_part_0373
    gPool2p38_pool38_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0378 : BasePool := (.node gPool2p38_pool38_part_0370
    gPool2p38_pool38_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0379 : BasePool := (.node gPool2p38_pool38_part_0363
    gPool2p38_pool38_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0380 : BasePool := (.node gPool2p38_pool38_part_0348
    gPool2p38_pool38_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0381 : BasePool := (.node gPool2p38_pool38_part_0317
    gPool2p38_pool38_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0382 : BasePool := (.leaf ⟨((-193, -4960, 3124), (4720,
    -1985, -2860), (3476, 2420, 4057)),
    2, 3, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0383 : BasePool := (.leaf ⟨((-1825, 5240, 1900), (-5176,
    -2335, 1468), (2068, -1220, 5351)), 2, 3,
    7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0384 : BasePool := (.node gPool2p38_pool38_part_0382
    gPool2p38_pool38_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0385 : BasePool := (.leaf ⟨((4223, -220, -4064), (3580,
    -2585, 3860), (-1936, -5260, -1727)), 2,
    3, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0386 : BasePool := (.leaf ⟨((3295, -4760, -940), (2632,
    799,
    5180), (-4076, -3332, 2585)), 2, 4, 2,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0387 : BasePool := (.node gPool2p38_pool38_part_0385
    gPool2p38_pool38_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0388 : BasePool := (.node gPool2p38_pool38_part_0384
    gPool2p38_pool38_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0389 : BasePool := (.leaf ⟨((-985, 5780, -140), (2452,
    289,
    -5320), (-5236, -952, -2465)),
    2, 4, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0390 : BasePool := (.leaf ⟨((-5473, 1064, -1820), (-1064,
    2977, 4940), (1820, 4940, -2585)), 2, 4,
    10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0391 : BasePool := (.node gPool2p38_pool38_part_0389
    gPool2p38_pool38_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0392 : BasePool := (.leaf ⟨((-1535, -1820, 5360), (3332,
    4199, 2380), (-4576, 3668, -65)), 2, 4,
    16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0393 : BasePool := (.leaf ⟨((2023, -4964, -2380), (-964,
    2177, -5360), (5420, 2240, -65)), 2, 4, 16,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0394 : BasePool := (.node gPool2p38_pool38_part_0392
    gPool2p38_pool38_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0395 : BasePool := (.node gPool2p38_pool38_part_0391
    gPool2p38_pool38_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0396 : BasePool := (.node gPool2p38_pool38_part_0388
    gPool2p38_pool38_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0397 : BasePool := (.leaf ⟨((-1753, 796, -5540), (5596,
    353,
    -1720), (100, -5800,
    -865)), 4, 1, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0398 : BasePool := (.leaf ⟨((-1865, 4400, -3400), (80,
    3607,
    4624), (5560, 1424, -1207)),
    4, 6, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0399 : BasePool := (.node gPool2p38_pool38_part_0397
    gPool2p38_pool38_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0400 : BasePool := (.leaf ⟨((4865, -3164, -848), (-3260,
    -4825, -700), (-320, 1052, -5761)),
    4, 6, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0401 : BasePool := (.leaf ⟨((-115, -3910, 4370), (1150,
    -4301, -3818), (5750, 782, 851)), 1, 5, 2,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0402 : BasePool := (.node gPool2p38_pool38_part_0400
    gPool2p38_pool38_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0403 : BasePool := (.node gPool2p38_pool38_part_0399
    gPool2p38_pool38_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0404 : BasePool := (.leaf ⟨((5695, 1360, -340), (1088,
    -5185, -2516), (-884, 2380, -5287)),
    2, 2, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0405 : BasePool := (.leaf ⟨((3213, -3570, 3366), (-3234,
    1485, 4662), (-3690, -4410, -1155)), 0, 3,
    16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0406 : BasePool := (.node gPool2p38_pool38_part_0404
    gPool2p38_pool38_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0407 : BasePool := (.leaf ⟨((-3815, 4444, -308), (3740,
    2975, -3400), (-2420, -2408, -4769)), 1,
    5, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0408 : BasePool := (.leaf ⟨((2329, -5372, -340), (-3140,
    -1055, -4840), (4372, 2104, -3295)), 2, 4,
    9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0409 : BasePool := (.node gPool2p38_pool38_part_0407
    gPool2p38_pool38_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0410 : BasePool := (.node gPool2p38_pool38_part_0406
    gPool2p38_pool38_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0411 : BasePool := (.node gPool2p38_pool38_part_0403
    gPool2p38_pool38_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0412 : BasePool := (.node gPool2p38_pool38_part_0396
    gPool2p38_pool38_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0413 : BasePool := (.leaf ⟨((5065, 1160, 2720), (1480,
    -5665, -340),
    (2560, 980, -5185)), 4, 0, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0414 : BasePool := (.leaf ⟨((-3425, -760, 4700), (4760,
    -425, 3400), (-100,
    5800, 865)), 4, 0, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0415 : BasePool := (.node gPool2p38_pool38_part_0413
    gPool2p38_pool38_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0416 : BasePool := (.leaf ⟨((-985, 4340, 3820), (3580,
    -2585, 3860), (4540,
    2980, -2215)), 2, 0, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0417 : BasePool := (.leaf ⟨((3213, -4650, 1566), (1734,
    -675, -5562), (4590, 3510,
    1005)), 0, 3, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0418 : BasePool := (.node gPool2p38_pool38_part_0416
    gPool2p38_pool38_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0419 : BasePool := (.node gPool2p38_pool38_part_0415
    gPool2p38_pool38_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0420 : BasePool := (.leaf ⟨((5761, -848, -700), (-320,
    -4865, 3260),
    (-1052, -3164, -4825)), 2, 4, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0421 : BasePool := (.leaf ⟨((-5737, -80, 1216), (80,
    5815,
    760), (-1216,
    760, -5687)), 4, 3, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0422 : BasePool := (.node gPool2p38_pool38_part_0420
    gPool2p38_pool38_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0423 : BasePool := (.leaf ⟨((3565, -4646, 322), (-4370,
    -3197, 2254), (-1610,
    -1610, -5405)), 1, 5, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0424 : BasePool := (.leaf ⟨((-1053, -3246, -4770), (5070,
    -2835, 810), (-2754,
    -3978, 3315)), 0, 4, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0425 : BasePool := (.node gPool2p38_pool38_part_0423
    gPool2p38_pool38_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0426 : BasePool := (.node gPool2p38_pool38_part_0422
    gPool2p38_pool38_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0427 : BasePool := (.node gPool2p38_pool38_part_0419
    gPool2p38_pool38_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0428 : BasePool := (.leaf ⟨((2465, 4340, -3080), (2380,
    -3935, -3640), (-4760, 280, -3415)), 2, 0, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0429 : BasePool := (.leaf ⟨((-4419, -2370, 3042), (-3570,
    765, -4590), (1458, -5310, -2019)), 0, 3, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0430 : BasePool := (.node gPool2p38_pool38_part_0428
    gPool2p38_pool38_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0431 : BasePool := (.leaf ⟨((2349, 4518, 2910), (1782,
    -3651, 4230), (5070, -810, -2835)), 0, 4, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0432 : BasePool := (.leaf ⟨((-1965, 4014, -3798), (-3330,
    -4077, -2586), (-4410, 1290, 3645)), 0, 5, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0433 : BasePool := (.node gPool2p38_pool38_part_0431
    gPool2p38_pool38_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0434 : BasePool := (.node gPool2p38_pool38_part_0430
    gPool2p38_pool38_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0435 : BasePool := (.leaf ⟨((1395, 3894,
    -4158), (-5610, 1683, -306), (990, 4050, 4125)), 0, 5, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0436 : BasePool := (.leaf ⟨((-2471, -980, -5228),
    (-1972, -5185, 1904), (-4940, 2560, 1855)), 1, 2, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0437 : BasePool := (.node gPool2p38_pool38_part_0435
    gPool2p38_pool38_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0438 : BasePool := (.leaf ⟨((-3937, 2216,
    3740), (-3784, 737, -4420), (-2140, -5380, 935)), 1, 4, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0439 : BasePool := (.leaf ⟨((-2465, 3304, -4172),
    (-4760, -3425, 100), (-2380, 3428, 4121)), 1, 6, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0440 : BasePool := (.node gPool2p38_pool38_part_0438
    gPool2p38_pool38_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0441 : BasePool := (.node gPool2p38_pool38_part_0437
    gPool2p38_pool38_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0442 : BasePool := (.node gPool2p38_pool38_part_0434
    gPool2p38_pool38_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0443 : BasePool := (.node gPool2p38_pool38_part_0427
    gPool2p38_pool38_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0444 : BasePool := (.node gPool2p38_pool38_part_0412
    gPool2p38_pool38_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0445 : BasePool := (.leaf ⟨((2975, -2788, -4216), (-1700,
    -5159, 2212), (-4760, 100, -3425)), 1, 6, 18,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0446 : BasePool := (.leaf ⟨((5081, -2380, 1708), (1708,
    5185, 2144), (-2380, -1360, 5185)), 2, 2, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0447 : BasePool := (.node gPool2p38_pool38_part_0445
    gPool2p38_pool38_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0448 : BasePool := (.leaf ⟨((1255, -3740, 4340), (-3556,
    2975, 3592), (-4492, -3400, -1631)), 2, 2, 3,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0449 : BasePool := (.leaf ⟨((-2665, 1040, -5120), (4624,
    3145, -1768), (2432, -4840, -2249)), 2, 2, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0450 : BasePool := (.node gPool2p38_pool38_part_0448
    gPool2p38_pool38_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0451 : BasePool := (.node gPool2p38_pool38_part_0447
    gPool2p38_pool38_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0452 : BasePool := (.leaf ⟨((-4415, -80, 3860), (-3392,
    2881, -3820), (-1844, -5108, -2215)), 2, 4,
    12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0453 : BasePool := (.leaf ⟨((2839, -4352, 2720), (-5120,
    -2615, 1160), (352, -2936, -5065)), 2, 4, 13,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0454 : BasePool := (.node gPool2p38_pool38_part_0452
    gPool2p38_pool38_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0455 : BasePool := (.leaf ⟨((-2401, -1820, 5032), (-4132,
    4135, -476), (-3400, -3740, -2975)), 4, 2,
    1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0456 : BasePool := (.leaf ⟨((2623, 320, -5236), (-2800,
    -4865, -1700), (-4436, 3260, -2023)), 4, 2, 1,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0457 : BasePool := (.node gPool2p38_pool38_part_0455
    gPool2p38_pool38_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0458 : BasePool := (.node gPool2p38_pool38_part_0454
    gPool2p38_pool38_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0459 : BasePool := (.node gPool2p38_pool38_part_0451
    gPool2p38_pool38_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0460 : BasePool := (.leaf ⟨((4151, -3200, 2632), (-2368,
    1225, 5224), (-3400, -4760,
    -425)), 4, 3, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0461 : BasePool := (.leaf ⟨((-2431, 4720, -2492), (3808,
    -385, -4444), (-3740, -3460,
    -2905)), 4, 3, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0462 : BasePool := (.node gPool2p38_pool38_part_0460
    gPool2p38_pool38_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0463 : BasePool := (.leaf ⟨((3425, 2212, 4216), (100,
    5159,
    -2788), (-4760, 1700,
    2975)), 4, 5, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0464 : BasePool := (.leaf ⟨((-1255, 3556, 4492), (-3740,
    2975, -3400), (-4340, -3592,
    1631)), 4, 6, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0465 : BasePool := (.node gPool2p38_pool38_part_0463
    gPool2p38_pool38_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0466 : BasePool := (.node gPool2p38_pool38_part_0462
    gPool2p38_pool38_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0467 : BasePool := (.leaf ⟨((-5695, 1292, -544), (-340,
    935,
    5780), (1360,
    5644, -833)), 1, 5, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0468 : BasePool := (.leaf ⟨((-3175, 3260, -3700), (2740,
    4825, 1900), (4100, -700,
    -4135)), 1, 0, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0469 : BasePool := (.node gPool2p38_pool38_part_0467
    gPool2p38_pool38_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0470 : BasePool := (.leaf ⟨((-1895, -4340, -3460), (3052,
    2239, -4480), (4636,
    -3248, 1535)), 2, 4, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0471 : BasePool := (.leaf ⟨((2335, -3196, 4328), (-3460,
    -4505, -1460), (4120,
    -1972, -3679)), 4, 6, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0472 : BasePool := (.node gPool2p38_pool38_part_0470
    gPool2p38_pool38_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0473 : BasePool := (.node gPool2p38_pool38_part_0469
    gPool2p38_pool38_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0474 : BasePool := (.node gPool2p38_pool38_part_0466
    gPool2p38_pool38_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0475 : BasePool := (.node gPool2p38_pool38_part_0459
    gPool2p38_pool38_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0476 : BasePool := (.leaf ⟨((-5715, -1314, 102),
    (-270, 723, -5814), (1290, -5670, -765)), 0, 6, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0477 : BasePool := (.leaf ⟨((-5735, -740, -980), (1220,
    -3967, -4144), (-140, -4256, 4033)), 1, 6, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0478 : BasePool := (.node gPool2p38_pool38_part_0476
    gPool2p38_pool38_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0479 : BasePool := (.leaf ⟨((-3647, -1904, -4180),
    (-3904, 4097, 1540), (2420, 3740, -3815)), 2, 4, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0480 : BasePool := (.leaf ⟨((-5065, 2720, -1160), (352,
    2839, 5120), (2936, 4352, -2615)), 2, 4, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0481 : BasePool := (.node gPool2p38_pool38_part_0479
    gPool2p38_pool38_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0482 : BasePool := (.node gPool2p38_pool38_part_0478
    gPool2p38_pool38_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0483 : BasePool := (.leaf ⟨((5815, -760, 80),
    (-760, -5687, 1216), (-80, -1216, -5737)), 4, 6, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0484 : BasePool := (.leaf ⟨((-2975, -4760, -1700),
    (-5032, 2975, 476), (476, 1700, -5593)), 1, 3, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0485 : BasePool := (.node gPool2p38_pool38_part_0483
    gPool2p38_pool38_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0486 : BasePool := (.leaf ⟨((3645, -1290, 4410),
    (-2922, -4995, 954), (3546, -2790, -3747)), 0, 2, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0487 : BasePool := (.leaf ⟨((1155, 4662, 3366), (-4410,
    -1485, 3570), (3690, -3234, 3213)), 0, 5, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0488 : BasePool := (.node gPool2p38_pool38_part_0486
    gPool2p38_pool38_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0489 : BasePool := (.node gPool2p38_pool38_part_0485
    gPool2p38_pool38_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0490 : BasePool := (.node gPool2p38_pool38_part_0482
    gPool2p38_pool38_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0491 : BasePool := (.leaf ⟨((-5427,
    -210, -2214), (-1614, -3645, 4302), (-1530, 4590, 3315)), 0, 3, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0492 : BasePool := (.leaf ⟨((-5225, 2608,
    544), (-2000, -4631, 2992), (1760, 2480, 5015)), 1, 5, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0493 : BasePool := (.node gPool2p38_pool38_part_0491
    gPool2p38_pool38_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0494 : BasePool := (.leaf ⟨((-5185, -2560,
    -980), (1904, -1855, -5228), (1972, -4940, 2471)), 2, 2, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0495 : BasePool := (.leaf ⟨((5759, 1088, 220),
    (-1040, 5695, -940), (-388, 884, 5785)), 2, 4, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0496 : BasePool := (.node gPool2p38_pool38_part_0494
    gPool2p38_pool38_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0497 : BasePool := (.node gPool2p38_pool38_part_0493
    gPool2p38_pool38_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0498 : BasePool := (.leaf ⟨((-3175, -3700,
    -3260), (-4652, 961, 3440), (-1636, 4448, -3455)), 2, 4, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0499 : BasePool := (.leaf ⟨((-4505, 3140, 2060),
    (-3196, -4895, 472), (1972, -760, 5471)), 4, 2, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0500 : BasePool := (.node gPool2p38_pool38_part_0498
    gPool2p38_pool38_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0501 : BasePool := (.leaf ⟨((-5449, 760, 2032),
    (-2168, -1705, -5176), (-80, -5560, 1865)), 4, 3, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0502 : BasePool := (.leaf ⟨((-4865, 1220, -3040),
    (-1700, -5593, 476), (-2800, 1276, 4993)), 4, 5, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0503 : BasePool := (.node gPool2p38_pool38_part_0501
    gPool2p38_pool38_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0504 : BasePool := (.node gPool2p38_pool38_part_0500
    gPool2p38_pool38_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0505 : BasePool := (.node gPool2p38_pool38_part_0497
    gPool2p38_pool38_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0506 : BasePool := (.node gPool2p38_pool38_part_0490
    gPool2p38_pool38_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0507 : BasePool := (.node gPool2p38_pool38_part_0475
    gPool2p38_pool38_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0508 : BasePool := (.node gPool2p38_pool38_part_0444
    gPool2p38_pool38_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0509 : BasePool := (.node gPool2p38_pool38_part_0381
    gPool2p38_pool38_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p38_pool38_part_0510 : BasePool := (.node gPool2p38_pool38_part_0254
    gPool2p38_pool38_part_0509)

/-- Generated certificate root. -/
noncomputable def pool38 : BasePool := gPool2p38_pool38_part_0510

theorem pool38_ok : poolValid 17 23 dirs17 dirs23 pool38 = true := by
  decide +kernel

end Sun273568.Quad.Geo2
