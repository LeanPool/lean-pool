/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable2

/-! # Quad Geo Pool2p1 -/

@[expose] public section

namespace Sun273568.Quad.Geo2
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool1` for the quad geo pool2p1 case. -/
noncomputable abbrev gPool2p1_pool1_part_0000 : BasePool := (.leaf ⟨((1395, 3894, 4158), (-5610,
    1683, 306), (-990, -4050, 4125)), 0, 6, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0001 : BasePool := (.leaf ⟨((5085, -1074, -2718), (2370,
    4707,
    2574), (1710, -3330, 4515)), 0, 6, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0002 : BasePool := (.node gPool2p1_pool1_part_0000
    gPool2p1_pool1_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0003 : BasePool := (.leaf ⟨((-3315, -2214, 4302), (-1530,
    5427, 1614), (-4590, -210, -3645)), 0, 6, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0004 : BasePool := (.leaf ⟨((-5705, 40, 1360), (1064, 3785,
    4352), (-848, 4480, -3689)), 1, 2, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0005 : BasePool := (.node gPool2p1_pool1_part_0003
    gPool2p1_pool1_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0006 : BasePool := (.node gPool2p1_pool1_part_0002
    gPool2p1_pool1_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0007 : BasePool := (.leaf ⟨((-4961, 2980, 952), (548,
    2585, -5236), (-3080, -4340, -2465)), 1, 2, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0008 : BasePool := (.leaf ⟨((-1847, -2240, -5096), (-4480,
    3785, -40), (3304, 3880, -2903)), 1, 2, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0009 : BasePool := (.node gPool2p1_pool1_part_0007
    gPool2p1_pool1_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0010 : BasePool := (.leaf ⟨((-577, 80, -5836), (-2720,
    5185, 340), (5164, 2740, -473)), 1, 2, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0011 : BasePool := (.leaf ⟨((-5593, 1700, 476), (-1220,
    -4865,
    3040), (1276, 2800, 4993)), 1, 2, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0012 : BasePool := (.node gPool2p1_pool1_part_0010
    gPool2p1_pool1_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0013 : BasePool := (.node gPool2p1_pool1_part_0009
    gPool2p1_pool1_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0014 : BasePool := (.node gPool2p1_pool1_part_0006
    gPool2p1_pool1_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0015 : BasePool := (.leaf ⟨((-2201, -2420,
    -4868), (5332, -1985, -1424), (-1060, -4960, 2945)), 1, 2, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0016 : BasePool := (.leaf ⟨((-767, -5120,
    -2756), (5680, -65, -1460), (1244, -2860, 4967)), 1, 2, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0017 : BasePool := (.node gPool2p1_pool1_part_0015
    gPool2p1_pool1_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0018 : BasePool := (.leaf ⟨((-5033, 2200,
    2056), (-1240, 2135, -5320), (-2744, -5000, -1367)), 1, 2, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0019 : BasePool := (.leaf ⟨((-5593, 1700,
    476), (-380, 385, -5840), (-1724, -5600, -257)), 1, 2, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0020 : BasePool := (.node gPool2p1_pool1_part_0018
    gPool2p1_pool1_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0021 : BasePool := (.node gPool2p1_pool1_part_0017
    gPool2p1_pool1_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0022 : BasePool := (.leaf ⟨((2593, -620, 5224), (940, 5785,
    220), (-5176, 740, 2657)), 1, 2, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0023 : BasePool := (.leaf ⟨((1831,
    2980, 4708), (892, 4735, -3344), (-5500, 1760, 1025)), 1, 2, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0024 : BasePool := (.node gPool2p1_pool1_part_0022
    gPool2p1_pool1_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0025 : BasePool := (.leaf ⟨((2023,
    5500, -236), (1700, -385, 5600), (5236, -2000, -1727)), 1, 2, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0026 : BasePool := (.leaf ⟨((-4169, -2840,
    2992), (3992, -1705, 3944), (-1040, 4840, 3145)), 1, 3, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0027 : BasePool := (.node gPool2p1_pool1_part_0025
    gPool2p1_pool1_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0028 : BasePool := (.node gPool2p1_pool1_part_0024
    gPool2p1_pool1_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0029 : BasePool := (.node gPool2p1_pool1_part_0021
    gPool2p1_pool1_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0030 : BasePool := (.node gPool2p1_pool1_part_0014
    gPool2p1_pool1_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0031 : BasePool := (.leaf ⟨((2663, 4580, 2516), (-4700,
    865,
    3400), (2284, -3560, 4063)), 1, 3, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0032 : BasePool := (.leaf ⟨((-4513, -3640, 884), (3640,
    -3935,
    2380), (-884, 2380, 5287)), 1, 3, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0033 : BasePool := (.node gPool2p1_pool1_part_0031
    gPool2p1_pool1_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0034 : BasePool := (.leaf ⟨((-5705, 1360, 40), (-784,
    -3145,
    -4888), (-1112, -4760, 3241)), 1, 3, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0035 : BasePool := (.leaf ⟨((2431, 4420, 2992), (-5092,
    935,
    2756), (1600, -3740, 4225)), 1, 3, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0036 : BasePool := (.node gPool2p1_pool1_part_0034
    gPool2p1_pool1_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0037 : BasePool := (.node gPool2p1_pool1_part_0033
    gPool2p1_pool1_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0038 : BasePool := (.leaf ⟨((-3295, -340, -4840), (-3244,
    4505, 1892), (3608, 3740, -2719)), 1, 3, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0039 : BasePool := (.leaf ⟨((5159, 1700, -2212), (2788,
    -2975,
    4216), (100, -4760, -3425)), 1, 3, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0040 : BasePool := (.node gPool2p1_pool1_part_0038
    gPool2p1_pool1_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0041 : BasePool := (.leaf ⟨((863, 3080, 4916), (-4760,
    -2465,
    2380), (3316, -4340, 2137)), 1, 3, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0042 : BasePool := (.leaf ⟨((-3521, 3040, -3572), (2128,
    -2945, -4604), (-4180, -4060, 665)), 1, 3, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0043 : BasePool := (.node gPool2p1_pool1_part_0041
    gPool2p1_pool1_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0044 : BasePool := (.node gPool2p1_pool1_part_0040
    gPool2p1_pool1_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0045 : BasePool := (.node gPool2p1_pool1_part_0037
    gPool2p1_pool1_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0046 : BasePool := (.leaf ⟨((4825, -3260, 700), (-3164,
    -4865,
    -848), (1052, 320, -5761)), 1, 3,
    10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0047 : BasePool := (.leaf ⟨((5687, -760, -1216), (-760,
    -5815,
    80), (-1216, 80, -5737)), 1, 3, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0048 : BasePool := (.node gPool2p1_pool1_part_0046
    gPool2p1_pool1_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0049 : BasePool := (.leaf ⟨((3073, 4720, 1636), (-3200,
    385,
    4900), (3836, -3460, 2777)), 1, 3, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0050 : BasePool := (.leaf ⟨((-2527, -2680, -4564), (-1160,
    5215, -2420), (5164, -140, -2777)), 1, 3, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0051 : BasePool := (.node gPool2p1_pool1_part_0049
    gPool2p1_pool1_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0052 : BasePool := (.node gPool2p1_pool1_part_0048
    gPool2p1_pool1_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0053 : BasePool := (.leaf ⟨((-4993, 80, -3076), (1760,
    -4735,
    -2980), (-2524, -3460, 4007)), 1, 3,
    14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0054 : BasePool := (.leaf ⟨((3367, -1820, 4444), (-4580,
    415,
    3640), (-1444, -5560, -1183)), 1, 3, 14,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0055 : BasePool := (.node gPool2p1_pool1_part_0053
    gPool2p1_pool1_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0056 : BasePool := (.leaf ⟨((5303, -2104, -1360), (-2504,
    -4553, -2720), (-80, 3040, -5015)), 1, 4,
    1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0057 : BasePool := (.leaf ⟨((-1025, -4400, -3740), (5632,
    -1601, 340), (-1276, -3532, 4505)), 1, 4, 1,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0058 : BasePool := (.node gPool2p1_pool1_part_0056
    gPool2p1_pool1_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0059 : BasePool := (.node gPool2p1_pool1_part_0055
    gPool2p1_pool1_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0060 : BasePool := (.node gPool2p1_pool1_part_0052
    gPool2p1_pool1_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0061 : BasePool := (.node gPool2p1_pool1_part_0045
    gPool2p1_pool1_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0062 : BasePool := (.node gPool2p1_pool1_part_0030
    gPool2p1_pool1_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0063 : BasePool := (.leaf ⟨((353, 1496, 5660), (-4504,
    -3553,
    1220),
    (3740, -4420, 935)), 1, 4, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0064 : BasePool := (.leaf ⟨((-4417, -544, -3820), (3856,
    -833,
    -4340), (-140,
    -5780, 985)), 1, 4, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0065 : BasePool := (.node gPool2p1_pool1_part_0063
    gPool2p1_pool1_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0066 : BasePool := (.leaf ⟨((-3785, -2720, -3560), (4448,
    -2839, -2560),
    (-536, -4352, 3895)), 1, 4, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0067 : BasePool := (.leaf ⟨((5287, -2516, 340), (1684,
    4063,
    3880), (-1900,
    -3400, 4385)), 1, 4, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0068 : BasePool := (.node gPool2p1_pool1_part_0066
    gPool2p1_pool1_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0069 : BasePool := (.node gPool2p1_pool1_part_0065
    gPool2p1_pool1_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0070 : BasePool := (.leaf ⟨((2135, -2680, 4760), (3512,
    -3241,
    -3400), (4184, 4088, 425)), 1, 4, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0071 : BasePool := (.leaf ⟨((-1375, -2200, -5260), (808,
    5281,
    -2420),
    (5644, -1292, -935)), 1, 4, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0072 : BasePool := (.node gPool2p1_pool1_part_0070
    gPool2p1_pool1_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0073 : BasePool := (.leaf ⟨((-2527, -4564, -2680), (5164,
    -2777,
    -140), (-1160, -2420, 5215)), 1, 4, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0074 : BasePool := (.leaf ⟨((-5017, 2156, -2140), (-2956,
    -4417,
    2480), (-700, 3200, 4865)), 1, 4, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0075 : BasePool := (.node gPool2p1_pool1_part_0073
    gPool2p1_pool1_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0076 : BasePool := (.node gPool2p1_pool1_part_0072
    gPool2p1_pool1_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0077 : BasePool := (.node gPool2p1_pool1_part_0069
    gPool2p1_pool1_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0078 : BasePool := (.leaf ⟨((-3937, -3784,
    -2140), (-2216, -737, 5380), (-3740, 4420, -935)), 1, 4, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0079 : BasePool := (.leaf ⟨((4097, 1904, 3740),
    (-896, 5503, -1820), (-4100, 700, 4135)), 1, 4, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0080 : BasePool := (.node gPool2p1_pool1_part_0078
    gPool2p1_pool1_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0081 : BasePool := (.leaf ⟨((2303, -1504, 5180),
    (4496, 3647, -940), (-2980, 4340, 2585)), 1, 4, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0082 : BasePool := (.leaf ⟨((-2593, -5176, -940), (5224,
    -2657, 220), (-620, -740, 5785)), 1, 4, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0083 : BasePool := (.node gPool2p1_pool1_part_0081
    gPool2p1_pool1_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0084 : BasePool := (.node gPool2p1_pool1_part_0080
    gPool2p1_pool1_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0085 : BasePool := (.leaf ⟨((-4993, -3076, 80),
    (-2524, 4007, -3460), (1760, -2980, -4735)), 1, 4, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0086 : BasePool := (.leaf ⟨((-2585, -4076, -3332),
    (-940, -3295, 4760), (-5180, 2632, 799)), 1, 6, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0087 : BasePool := (.node gPool2p1_pool1_part_0085
    gPool2p1_pool1_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0088 : BasePool := (.leaf ⟨((535, 4624, 3568),
    (-3440, 3145, -3560), (-4720, -1768, 2999)), 1, 6, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0089 : BasePool := (.leaf ⟨((2945, 3332, 3824),
    (-4060, 4199, -532), (-3040, -2380, 4415)), 1, 6, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0090 : BasePool := (.node gPool2p1_pool1_part_0088
    gPool2p1_pool1_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0091 : BasePool := (.node gPool2p1_pool1_part_0087
    gPool2p1_pool1_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0092 : BasePool := (.node gPool2p1_pool1_part_0084
    gPool2p1_pool1_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0093 : BasePool := (.node gPool2p1_pool1_part_0077
    gPool2p1_pool1_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0094 : BasePool := (.leaf ⟨((3785, -3880, 2240), (40,
    -2903,
    -5096), (4480, 3304, -1847)), 1, 6, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0095 : BasePool := (.leaf ⟨((-5785, 620, 740), (940, 2593,
    5176), (220, 5224, -2657)), 1, 6, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0096 : BasePool := (.node gPool2p1_pool1_part_0094
    gPool2p1_pool1_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0097 : BasePool := (.leaf ⟨((-4385, -2732, 2776), (3820,
    -2201, 3868), (-760, 4700, 3425)), 1, 6, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0098 : BasePool := (.leaf ⟨((5735,
    -4, -1228), (1060, -2945, 4960), (-620, -5072, -2879)), 1, 6, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0099 : BasePool := (.node gPool2p1_pool1_part_0097
    gPool2p1_pool1_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0100 : BasePool := (.node gPool2p1_pool1_part_0096
    gPool2p1_pool1_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0101 : BasePool := (.leaf ⟨((4735, -3344, 892), (1760,
    1025,
    -5500), (2980, 4708, 1831)), 1, 6, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0102 : BasePool := (.leaf ⟨((-5735, 436, -1148), (-140,
    5215,
    2680), (1220, 2648, -5089)), 1, 6, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0103 : BasePool := (.node gPool2p1_pool1_part_0101
    gPool2p1_pool1_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0104 : BasePool := (.leaf ⟨((-2335, -40, -5380), (5240,
    1313,
    -2284), (1220, -5716, -487)), 1, 6, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0105 : BasePool := (.leaf ⟨((2945, -4, 5072), (-1060, 5735,
    620), (-4960, -1228, 2879)), 1, 6, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0106 : BasePool := (.node gPool2p1_pool1_part_0104
    gPool2p1_pool1_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0107 : BasePool := (.node gPool2p1_pool1_part_0103
    gPool2p1_pool1_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0108 : BasePool := (.node gPool2p1_pool1_part_0100
    gPool2p1_pool1_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0109 : BasePool := (.leaf ⟨((5215, -2612, 616), (2420,
    5159,
    1388), (-1160, -980, 5665)), 1, 6, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0110 : BasePool := (.leaf ⟨((-2585, -4988, 1684), (-3580,
    3041, 3512), (-3860, 520, -4385)), 1, 6, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0111 : BasePool := (.node gPool2p1_pool1_part_0109
    gPool2p1_pool1_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0112 : BasePool := (.leaf ⟨((-4865, -3200, 700), (-1360,
    833,
    -5644), (2980, -4844, -1433)), 1, 6, 16,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0113 : BasePool := (.leaf ⟨((-5185, 2732, 224), (2380,
    4249,
    3268), (1360, 2980, -4865)), 1, 6, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0114 : BasePool := (.node gPool2p1_pool1_part_0112
    gPool2p1_pool1_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0115 : BasePool := (.node gPool2p1_pool1_part_0111
    gPool2p1_pool1_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0116 : BasePool := (.leaf ⟨((5185, -80, 2740), (2720, -577,
    -5164), (340, 5836, -473)), 1, 6, 18,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0117 : BasePool := (.leaf ⟨((-5215, -1240, 2380), (-1496,
    -2975, -4828), (2228, -4900, 2329)), 2, 2, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0118 : BasePool := (.node gPool2p1_pool1_part_0116
    gPool2p1_pool1_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0119 : BasePool := (.leaf ⟨((-4513, -3640, -884), (3640,
    -3935, -2380), (884, -2380, 5287)), 2, 2, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0120 : BasePool := (.leaf ⟨((1727, 2000, 5236), (5600,
    -385,
    -1700), (-236, 5500, -2023)), 2, 2, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0121 : BasePool := (.node gPool2p1_pool1_part_0119
    gPool2p1_pool1_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0122 : BasePool := (.node gPool2p1_pool1_part_0118
    gPool2p1_pool1_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0123 : BasePool := (.node gPool2p1_pool1_part_0115
    gPool2p1_pool1_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0124 : BasePool := (.node gPool2p1_pool1_part_0108
    gPool2p1_pool1_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0125 : BasePool := (.node gPool2p1_pool1_part_0093
    gPool2p1_pool1_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0126 : BasePool := (.node gPool2p1_pool1_part_0062
    gPool2p1_pool1_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0127 : BasePool := (.leaf ⟨((4385, -340, 3880), (3796,
    -935,
    -4372),
    (872, 5780, -479)), 2, 2, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0128 : BasePool := (.leaf ⟨((-3455, 1360, -4540), (-544,
    -5695, -1292), (-4708,
    -340, 3481)), 2, 2, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0129 : BasePool := (.node gPool2p1_pool1_part_0127
    gPool2p1_pool1_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0130 : BasePool := (.leaf ⟨((3175, 2740, 4100), (1004,
    4415,
    -3728), (-4828,
    2720, 1921)), 2, 2, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0131 : BasePool := (.leaf ⟨((4895, -760, -3140), (2936,
    3425,
    3748), (1348, -4700,
    3239)), 2, 2, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0132 : BasePool := (.node gPool2p1_pool1_part_0130
    gPool2p1_pool1_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0133 : BasePool := (.node gPool2p1_pool1_part_0129
    gPool2p1_pool1_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0134 : BasePool := (.leaf ⟨((857, 5660, 1276), (5540, -415,
    -1880), (-1724,
    1480, -5407)), 2, 2, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0135 : BasePool := (.leaf ⟨((703, 1900, 5504), (-3700,
    -4135,
    1900), (4496, -3700,
    703)), 2, 2, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0136 : BasePool := (.node gPool2p1_pool1_part_0134
    gPool2p1_pool1_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0137 : BasePool := (.leaf ⟨((4553, -3040, 2104), (2720,
    5015,
    1360), (-2504, -80,
    5303)), 2, 2, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0138 : BasePool := (.leaf ⟨((5185, -2240, 1580), (-1904,
    -5375, -1372), (1972, 700,
    -5479)), 2, 2, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0139 : BasePool := (.node gPool2p1_pool1_part_0137
    gPool2p1_pool1_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0140 : BasePool := (.node gPool2p1_pool1_part_0136
    gPool2p1_pool1_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0141 : BasePool := (.node gPool2p1_pool1_part_0133
    gPool2p1_pool1_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0142 : BasePool := (.leaf ⟨((-2975, -3740, -3400), (-4964,
    2905,
    1148), (952, 3460, -4639)), 2, 2, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0143 : BasePool := (.leaf ⟨((-4961, 2980, -952), (548,
    2585,
    5236),
    (3080, 4340, -2465)), 2, 3, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0144 : BasePool := (.node gPool2p1_pool1_part_0142
    gPool2p1_pool1_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0145 : BasePool := (.leaf ⟨((4415, -3040, 2380), (3824,
    2945,
    -3332),
    (532, 4060, 4199)), 2, 3, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0146 : BasePool := (.leaf ⟨((-935, -3740, -4420), (-5764,
    1025, 352), (548,
    4400, -3839)), 2, 3, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0147 : BasePool := (.node gPool2p1_pool1_part_0145
    gPool2p1_pool1_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0148 : BasePool := (.node gPool2p1_pool1_part_0144
    gPool2p1_pool1_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0149 : BasePool := (.leaf ⟨((415, 3640, 4580), (-3304,
    3935,
    -2828),
    (-4828, -2380, 2329)), 2, 3, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0150 : BasePool := (.leaf ⟨((-4961, -3080, 548), (-952,
    2465,
    5236), (-2980,
    4340, -2585)), 2, 3, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0151 : BasePool := (.node gPool2p1_pool1_part_0149
    gPool2p1_pool1_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0152 : BasePool := (.leaf ⟨((-5761, 320, -1052), (848,
    4865,
    -3164), (700,
    -3260, -4825)), 2, 3, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0153 : BasePool := (.leaf ⟨((3161, 4940, 52), (-52, 95,
    -5864), (-4940, 3160,
    95)), 2, 3, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0154 : BasePool := (.node gPool2p1_pool1_part_0152
    gPool2p1_pool1_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0155 : BasePool := (.node gPool2p1_pool1_part_0151
    gPool2p1_pool1_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0156 : BasePool := (.node gPool2p1_pool1_part_0148
    gPool2p1_pool1_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0157 : BasePool := (.node gPool2p1_pool1_part_0141
    gPool2p1_pool1_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0158 : BasePool := (.leaf ⟨((-5633, 544, -1540), (-1456,
    833,
    5620), (740, 5780, -665)), 2, 4, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0159 : BasePool := (.leaf ⟨((-217, -5644, -1580), (5356,
    -833,
    2240),
    (-2380, -1360, 5185)), 2, 4, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0160 : BasePool := (.node gPool2p1_pool1_part_0158
    gPool2p1_pool1_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0161 : BasePool := (.leaf ⟨((-3785, -2720, 3560), (4448,
    -2839,
    2560), (536, 4352, 3895)), 2, 4, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0162 : BasePool := (.leaf ⟨((1985, 5420, -1040), (-5492,
    1831,
    -940),
    (-544, 1292, 5695)), 2, 4, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0163 : BasePool := (.node gPool2p1_pool1_part_0161
    gPool2p1_pool1_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0164 : BasePool := (.node gPool2p1_pool1_part_0160
    gPool2p1_pool1_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0165 : BasePool := (.leaf ⟨((2023, 5236, 1700), (-4436,
    2623,
    -2800), (-3260, -320, 4865)), 2, 4, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0166 : BasePool := (.leaf ⟨((4097, -3196, -2720), (4196,
    3047,
    2740),
    (-80, -3860, 4415)), 2, 4, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0167 : BasePool := (.node gPool2p1_pool1_part_0165
    gPool2p1_pool1_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0168 : BasePool := (.leaf ⟨((-4265, 1720, -3640), (-632,
    4951,
    3080),
    (3976, 2632, -3415)), 2, 4, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0169 : BasePool := (.leaf ⟨((2615, 4280, 3040), (2888,
    -4009,
    3160), (4384,
    88, -3895)), 2, 4, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0170 : BasePool := (.node gPool2p1_pool1_part_0168
    gPool2p1_pool1_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0171 : BasePool := (.node gPool2p1_pool1_part_0167
    gPool2p1_pool1_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0172 : BasePool := (.node gPool2p1_pool1_part_0164
    gPool2p1_pool1_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0173 : BasePool := (.leaf ⟨((-4063, -1816, 3820), (-4216,
    1313, -3860), (340, -5420, -2215)), 2, 4, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0174 : BasePool := (.leaf ⟨((3553, 3196, -3400), (-3196,
    -1447,
    -4700), (-3400, 4700, 865)), 2, 4, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0175 : BasePool := (.node gPool2p1_pool1_part_0173
    gPool2p1_pool1_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0176 : BasePool := (.leaf ⟨((2215, 796, 5372), (4540,
    -3455,
    -1360), (2980, 4672, -1921)), 2, 6, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0177 : BasePool := (.leaf ⟨((-5785, 884, 388), (940, 5695,
    1040),
    (-220, 1088, -5759)), 2, 6, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0178 : BasePool := (.node gPool2p1_pool1_part_0176
    gPool2p1_pool1_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0179 : BasePool := (.node gPool2p1_pool1_part_0175
    gPool2p1_pool1_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0180 : BasePool := (.leaf ⟨((5215, 2380, -1240), (-2060,
    5287,
    1484), (1720, -884, 5537)), 2, 6, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0181 : BasePool := (.leaf ⟨((2585, 548, 5236), (2980,
    -4961,
    -952),
    (4340, 3080, -2465)), 2, 6, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0182 : BasePool := (.node gPool2p1_pool1_part_0180
    gPool2p1_pool1_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0183 : BasePool := (.leaf ⟨((-5065, 2936, 352), (-1160,
    -2615,
    5120),
    (2720, 4352, 2839)), 2, 6, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0184 : BasePool := (.leaf ⟨((2135, -1240, 5320), (2200,
    -5033,
    -2056), (5000,
    2744, -1367)), 2, 6, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0185 : BasePool := (.node gPool2p1_pool1_part_0183
    gPool2p1_pool1_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0186 : BasePool := (.node gPool2p1_pool1_part_0182
    gPool2p1_pool1_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0187 : BasePool := (.node gPool2p1_pool1_part_0179
    gPool2p1_pool1_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0188 : BasePool := (.node gPool2p1_pool1_part_0172
    gPool2p1_pool1_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0189 : BasePool := (.node gPool2p1_pool1_part_0157
    gPool2p1_pool1_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0190 : BasePool := (.leaf ⟨((5665, 1516,
    -88), (-340, 935, -5780), (-1480, 5588, 991)), 2, 6, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0191 : BasePool := (.leaf ⟨((2665, 3904, -3472),
    (-2240, 4375, 3200), (4720, -128, 3479)), 2, 6, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0192 : BasePool := (.node gPool2p1_pool1_part_0190
    gPool2p1_pool1_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0193 : BasePool := (.leaf ⟨((4385, 3560, -1580),
    (-2600, 4447, 2804), (2900, -1396, 4903)), 2, 6, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0194 : BasePool := (.leaf ⟨((535, -5360, -2320), (-2320,
    1943, -5024), (5360, 1376, -1943)), 2, 6, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0195 : BasePool := (.node gPool2p1_pool1_part_0193
    gPool2p1_pool1_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0196 : BasePool := (.node gPool2p1_pool1_part_0192
    gPool2p1_pool1_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0197 : BasePool := (.leaf ⟨((3295, 3244,
    3608), (-340, 4505, -3740), (-4840, 1892, 2719)), 2, 6, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0198 : BasePool := (.leaf ⟨((4895, -1276, 2968),
    (-1540, 3815, 4180), (-2840, -4268, 2849)), 2, 6, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0199 : BasePool := (.node gPool2p1_pool1_part_0197
    gPool2p1_pool1_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0200 : BasePool := (.leaf ⟨((-5785, -940, 220),
    (620, -2593, 5224), (-740, 5176, 2657)), 2, 6, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0201 : BasePool := (.leaf ⟨((5815, -392, 656), (520,
    5719, -1192), (-560, 1240, 5705)), 2, 6, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0202 : BasePool := (.node gPool2p1_pool1_part_0200
    gPool2p1_pool1_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0203 : BasePool := (.node gPool2p1_pool1_part_0199
    gPool2p1_pool1_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0204 : BasePool := (.node gPool2p1_pool1_part_0196
    gPool2p1_pool1_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0205 : BasePool := (.leaf ⟨((-5785,
    -964, 52), (740, -4225, 4000), (-620, 3952, 4289)), 2, 6, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0206 : BasePool := (.leaf ⟨((-4865, -1360,
    2980), (-224, -5185, -2732), (3268, -2380, 4249)), 3, 2, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0207 : BasePool := (.node gPool2p1_pool1_part_0205
    gPool2p1_pool1_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0208 : BasePool := (.leaf ⟨((4121, 2380,
    3428), (4172, -2465, -3304), (100, 4760, -3425)), 3, 2, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0209 : BasePool := (.leaf ⟨((-3017, -2680,
    -4256), (5000, -2135, -2200), (-544, -4760, 3383)), 3, 2, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0210 : BasePool := (.node gPool2p1_pool1_part_0208
    gPool2p1_pool1_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0211 : BasePool := (.node gPool2p1_pool1_part_0207
    gPool2p1_pool1_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0212 : BasePool := (.leaf ⟨((-3689, -1360, -4352), (-848,
    5705, -1064), (4480, -40, -3785)), 3, 2, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0213 : BasePool := (.leaf ⟨((-65,
    1460, 5680), (5716, -1255, 388), (1312, 5540, -1409)), 3, 2, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0214 : BasePool := (.node gPool2p1_pool1_part_0212
    gPool2p1_pool1_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0215 : BasePool := (.leaf ⟨((-5089,
    -1220, 2648), (1148, -5735, -436), (2680, 140, 5215)), 3, 2, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0216 : BasePool := (.leaf ⟨((-2585, -940,
    -5180), (4076, 3295, -2632), (3332, -4760, -799)), 3, 2, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0217 : BasePool := (.node gPool2p1_pool1_part_0215
    gPool2p1_pool1_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0218 : BasePool := (.node gPool2p1_pool1_part_0214
    gPool2p1_pool1_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0219 : BasePool := (.node gPool2p1_pool1_part_0211
    gPool2p1_pool1_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0220 : BasePool := (.node gPool2p1_pool1_part_0204
    gPool2p1_pool1_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0221 : BasePool := (.leaf ⟨((1943, 2320, 5024), (5360, 535,
    -2320), (-1376, 5360, -1943)), 3, 2, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0222 : BasePool := (.leaf ⟨((-4639, 3580, 248), (452, 985,
    -5764), (-3560, -4540, -1055)), 3, 2, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0223 : BasePool := (.node gPool2p1_pool1_part_0221
    gPool2p1_pool1_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0224 : BasePool := (.leaf ⟨((-1193, 1160, -5624), (-5000,
    2615, 1600), (2824, 5120, 457)), 3, 2, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0225 : BasePool := (.leaf ⟨((-2615, 1160, -5120), (-2936,
    -5065, 352), (-4352, 2720, 2839)), 3, 2, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0226 : BasePool := (.node gPool2p1_pool1_part_0224
    gPool2p1_pool1_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0227 : BasePool := (.node gPool2p1_pool1_part_0223
    gPool2p1_pool1_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0228 : BasePool := (.leaf ⟨((5735, -740, 980), (476, -2975,
    -5032), (1132, 5000, -2849)), 3, 2, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0229 : BasePool := (.leaf ⟨((5449, 80, -2168), (-2032,
    -1865,
    -5176), (-760, 5560, -1705)), 3, 2, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0230 : BasePool := (.node gPool2p1_pool1_part_0228
    gPool2p1_pool1_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0231 : BasePool := (.leaf ⟨((5375, -2240, -700), (-784,
    -65,
    -5812), (2212, 5420, -359)), 3, 2, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0232 : BasePool := (.leaf ⟨((-4097, 4100, -896), (-3740,
    -4135, -1820), (-1904, -700, 5503)), 3, 2, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0233 : BasePool := (.node gPool2p1_pool1_part_0231
    gPool2p1_pool1_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0234 : BasePool := (.node gPool2p1_pool1_part_0230
    gPool2p1_pool1_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0235 : BasePool := (.node gPool2p1_pool1_part_0227
    gPool2p1_pool1_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0236 : BasePool := (.leaf ⟨((-4505, 2060, -3140), (-2516,
    1985, 4912), (2788, 5120, -641)),
    3, 2, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0237 : BasePool := (.leaf ⟨((-5695, 340, -1360), (-884,
    3545,
    4588), (1088, 4660, -3391)), 3, 2,
    17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0238 : BasePool := (.node gPool2p1_pool1_part_0236
    gPool2p1_pool1_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0239 : BasePool := (.leaf ⟨((2839, 5120, 352), (-4352,
    2615,
    -2936), (-2720, 1160, 5065)), 3, 2,
    18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0240 : BasePool := (.leaf ⟨((2623, 320, 5236), (-2800,
    -4865,
    1700), (4436, -3260, -2023)), 3, 3, 1,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0241 : BasePool := (.node gPool2p1_pool1_part_0239
    gPool2p1_pool1_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0242 : BasePool := (.node gPool2p1_pool1_part_0238
    gPool2p1_pool1_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0243 : BasePool := (.leaf ⟨((2329, -2380, 4828), (-2228,
    -5215, -1496), (4900, -1240,
    -2975)), 3, 3, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0244 : BasePool := (.leaf ⟨((5695, -1360, 340), (-1376,
    -5695,
    268), (268, -340, -5849)),
    3, 3, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0245 : BasePool := (.node gPool2p1_pool1_part_0243
    gPool2p1_pool1_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0246 : BasePool := (.leaf ⟨((4279, -3400, 2128), (2872,
    425,
    -5096), (2800, 4760, 1975)), 3,
    3, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0247 : BasePool := (.leaf ⟨((-3937, -3740, 2216), (2140,
    935,
    5380), (-3784, 4420, 737)), 3, 3, 2,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0248 : BasePool := (.node gPool2p1_pool1_part_0246
    gPool2p1_pool1_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0249 : BasePool := (.node gPool2p1_pool1_part_0245
    gPool2p1_pool1_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0250 : BasePool := (.node gPool2p1_pool1_part_0242
    gPool2p1_pool1_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0251 : BasePool := (.node gPool2p1_pool1_part_0235
    gPool2p1_pool1_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0252 : BasePool := (.node gPool2p1_pool1_part_0220
    gPool2p1_pool1_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0253 : BasePool := (.node gPool2p1_pool1_part_0189
    gPool2p1_pool1_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0254 : BasePool := (.node gPool2p1_pool1_part_0126
    gPool2p1_pool1_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0255 : BasePool := (.leaf ⟨((-4903, -1580, 2804),
    (-2900, 4385, -2600), (-1396, -3560, -4447)), 3, 3, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0256 : BasePool := (.leaf ⟨((-4513, 3700, 584),
    (3020, 4135, -2860), (-2216, -1900, -5087)), 3, 3, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0257 : BasePool := (.node gPool2p1_pool1_part_0255
    gPool2p1_pool1_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0258 : BasePool := (.leaf ⟨((-4639, -3560,
    452), (-248, 1055, 5764), (-3580, 4540, -985)), 3, 3, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0259 : BasePool := (.leaf ⟨((4415, -560, -3820),
    (-3136, -3905, -3052), (-2252, 4340, -3239)), 3, 3, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0260 : BasePool := (.node gPool2p1_pool1_part_0258
    gPool2p1_pool1_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0261 : BasePool := (.node gPool2p1_pool1_part_0257
    gPool2p1_pool1_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0262 : BasePool := (.leaf ⟨((-5857,
    280, -124), (-280, -3935, 4340), (124, 4340, 3943)), 3, 3, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0263 : BasePool := (.leaf ⟨((-3367, -4580,
    -1444), (-1820, -415, 5560), (-4444, 3640, -1183)), 3, 3, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0264 : BasePool := (.node gPool2p1_pool1_part_0262
    gPool2p1_pool1_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0265 : BasePool := (.leaf ⟨((-4609,
    -1088, -3460), (-2320, 5185, 1460), (2788, 2516, -4505)), 3, 4, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0266 : BasePool := (.leaf ⟨((5159, 2788,
    -100), (1700, -2975, 4760), (2212, -4216, -3425)), 3, 4, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0267 : BasePool := (.node gPool2p1_pool1_part_0265
    gPool2p1_pool1_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0268 : BasePool := (.node gPool2p1_pool1_part_0264
    gPool2p1_pool1_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0269 : BasePool := (.node gPool2p1_pool1_part_0261
    gPool2p1_pool1_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0270 : BasePool := (.leaf ⟨((-5471, -1972, 760), (-2060,
    4505,
    -3140), (472, -3196, -4895)), 3, 4, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0271 : BasePool := (.leaf ⟨((5479, -1972, 700), (-1580,
    -5185,
    -2240), (1372, 1904, -5375)), 3, 4, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0272 : BasePool := (.node gPool2p1_pool1_part_0270
    gPool2p1_pool1_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0273 : BasePool := (.leaf ⟨((-4769, 1292, 3160), (-3020,
    935,
    -4940), (-1592, -5644, -95)), 3, 4, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0274 : BasePool := (.leaf ⟨((-935,
    -4420, -3740), (5092, -2431, 1600), (-2756, -2992, 4225)), 3, 4, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0275 : BasePool := (.node gPool2p1_pool1_part_0273
    gPool2p1_pool1_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0276 : BasePool := (.node gPool2p1_pool1_part_0272
    gPool2p1_pool1_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0277 : BasePool := (.leaf ⟨((2623, 4436, 2800), (-5236,
    2023,
    1700), (320, -3260, 4865)), 3, 4, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0278 : BasePool := (.leaf ⟨((-3161, -1852, -4580), (-4540,
    -1055, 3560), (-1948, 5464, -865)), 3, 4, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0279 : BasePool := (.node gPool2p1_pool1_part_0277
    gPool2p1_pool1_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0280 : BasePool := (.leaf ⟨((2465, 2380, 4760), (4172,
    -4121,
    -100), (3304, 3428, -3425)), 3, 4, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0281 : BasePool := (.leaf ⟨((3097, 4604, 1900), (3196,
    -3553,
    3400), (3820, -760, -4385)), 3, 4, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0282 : BasePool := (.node gPool2p1_pool1_part_0280
    gPool2p1_pool1_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0283 : BasePool := (.node gPool2p1_pool1_part_0279
    gPool2p1_pool1_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0284 : BasePool := (.node gPool2p1_pool1_part_0276
    gPool2p1_pool1_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0285 : BasePool := (.node gPool2p1_pool1_part_0269
    gPool2p1_pool1_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0286 : BasePool := (.leaf ⟨((-2663, -3916, 3460), (-4084,
    -863, -4120), (3260, -4280,
    -2335)), 3, 4, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0287 : BasePool := (.leaf ⟨((3415, 3080, 3640), (-2632,
    4951,
    -1720), (-3976, -632,
    4265)), 3, 4, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0288 : BasePool := (.node gPool2p1_pool1_part_0286
    gPool2p1_pool1_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0289 : BasePool := (.leaf ⟨((703, 4496, 3700), (5504, 703,
    -1900), (-1900, 3700,
    -4135)), 3, 4, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0290 : BasePool := (.leaf ⟨((2975, -1700, 4760), (4828,
    -679,
    -3260), (1496, 5572,
    1055)), 3, 4, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0291 : BasePool := (.node gPool2p1_pool1_part_0289
    gPool2p1_pool1_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0292 : BasePool := (.node gPool2p1_pool1_part_0288
    gPool2p1_pool1_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0293 : BasePool := (.leaf ⟨((1855, 5228, -1904), (-4940,
    2471,
    1972),
    (2560, 980, 5185)), 3, 6, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0294 : BasePool := (.leaf ⟨((2215, 5420, 340), (-3860,
    1313,
    4216), (3820,
    -1816, 4063)), 3, 6, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0295 : BasePool := (.node gPool2p1_pool1_part_0293
    gPool2p1_pool1_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0296 : BasePool := (.leaf ⟨((-5785, -884, -388), (-940,
    5695,
    1040), (220,
    1088, -5759)), 3, 6, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0297 : BasePool := (.leaf ⟨((4865, -1700, -2800), (-3260,
    -2023, -4436), (320, 5236,
    -2623)), 3, 6, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0298 : BasePool := (.node gPool2p1_pool1_part_0296
    gPool2p1_pool1_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0299 : BasePool := (.node gPool2p1_pool1_part_0295
    gPool2p1_pool1_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0300 : BasePool := (.node gPool2p1_pool1_part_0292
    gPool2p1_pool1_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0301 : BasePool := (.leaf ⟨((-5225, -2608, 544), (2000,
    -4631,
    -2992), (1760, -2480, 5015)), 3, 6, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0302 : BasePool := (.leaf ⟨((-2335, -5240, 1220), (-40,
    -1313,
    -5716), (5380, -2284, 487)), 3, 6, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0303 : BasePool := (.node gPool2p1_pool1_part_0301
    gPool2p1_pool1_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0304 : BasePool := (.leaf ⟨((5735, 1228, -4), (-620, 2879,
    -5072), (-1060, 4960, 2945)), 3, 6, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0305 : BasePool := (.leaf ⟨((-4225, -1808, 3644), (1600,
    -5569,
    -908), (3740, 340, 4505)), 3, 6, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0306 : BasePool := (.node gPool2p1_pool1_part_0304
    gPool2p1_pool1_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0307 : BasePool := (.node gPool2p1_pool1_part_0303
    gPool2p1_pool1_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0308 : BasePool := (.leaf ⟨((3425, 3304, 3428), (-4760,
    2465, 2380), (-100, -4172, 4121)), 3, 6, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0309 : BasePool := (.leaf ⟨((-4825, -3164, 1052), (3260,
    -4865,
    320), (700, 848, 5761)), 3, 6, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0310 : BasePool := (.node gPool2p1_pool1_part_0308
    gPool2p1_pool1_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0311 : BasePool := (.leaf ⟨((-5215, -2648, -436), (-2680,
    5089,
    1148), (-140, 1220, -5735)), 3, 6, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0312 : BasePool := (.leaf ⟨((5185, 2516, -1088), (-2740,
    4825,
    -1900), (80, 2188, 5441)), 3, 6, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0313 : BasePool := (.node gPool2p1_pool1_part_0311
    gPool2p1_pool1_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0314 : BasePool := (.node gPool2p1_pool1_part_0310
    gPool2p1_pool1_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0315 : BasePool := (.node gPool2p1_pool1_part_0307
    gPool2p1_pool1_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0316 : BasePool := (.node gPool2p1_pool1_part_0300
    gPool2p1_pool1_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0317 : BasePool := (.node gPool2p1_pool1_part_0285
    gPool2p1_pool1_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0318 : BasePool := (.leaf ⟨((5735, 1060, 620), (-1180,
    3937,
    4184), (340, -4216, 4063)), 3, 6, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0319 : BasePool := (.leaf ⟨((-4135,
    1900, -3700), (-3700, 703, 4496), (1900, 5504, 703)), 3, 6, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0320 : BasePool := (.node gPool2p1_pool1_part_0318
    gPool2p1_pool1_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0321 : BasePool := (.leaf ⟨((-5705,
    296, -1328), (-1240, 1225, 5600), (560, 5728, -1129)), 3, 6, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0322 : BasePool := (.leaf ⟨((-5705, 656,
    1192), (-560, -5815, 520), (1240, 392, 5719)), 3, 6, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0323 : BasePool := (.node gPool2p1_pool1_part_0321
    gPool2p1_pool1_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0324 : BasePool := (.node gPool2p1_pool1_part_0320
    gPool2p1_pool1_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0325 : BasePool := (.leaf ⟨((985,
    452, 5764), (3580, -4639, -248), (4540, 3560, -1055)), 3, 6, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0326 : BasePool := (.leaf ⟨((4735, -2368,
    2524), (80, 4351, 3932), (-3460, -3140, 3545)), 3, 6, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0327 : BasePool := (.node gPool2p1_pool1_part_0325
    gPool2p1_pool1_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0328 : BasePool := (.leaf ⟨((5185, 752,
    -2636), (-2720, 2111, -4748), (340, 5420, 2215)), 3, 6, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0329 : BasePool := (.leaf ⟨((-935, -5764, -548),
    (3740, -1025, 4400), (-4420, 352, 3839)), 3, 6, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0330 : BasePool := (.node gPool2p1_pool1_part_0328
    gPool2p1_pool1_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0331 : BasePool := (.node gPool2p1_pool1_part_0327
    gPool2p1_pool1_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0332 : BasePool := (.node gPool2p1_pool1_part_0324
    gPool2p1_pool1_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0333 : BasePool := (.leaf ⟨((5865, 0, 0), (0, 5865, 0), (0,
    0,
    5865)), 0, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0334 : BasePool := (.leaf ⟨((-3105, 4140, 2760), (4140,
    345, 4140), (2760, 4140, -3105)), 0, 0, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0335 : BasePool := (.node gPool2p1_pool1_part_0333
    gPool2p1_pool1_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0336 : BasePool := (.leaf ⟨((-3105, -2760, 4140), (-2760,
    -3105, -4140), (4140, -4140, 345)), 0, 0, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0337 : BasePool := (.leaf ⟨((-765, 5610, 1530), (3570,
    -765,
    4590), (4590, 1530, -3315)), 0, 0, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0338 : BasePool := (.node gPool2p1_pool1_part_0336
    gPool2p1_pool1_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0339 : BasePool := (.node gPool2p1_pool1_part_0335
    gPool2p1_pool1_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0340 : BasePool := (.leaf ⟨((-4301, 3910, 782), (-782,
    -1955, 5474), (3910, 3910, 1955)), 2, 2, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0341 : BasePool := (.leaf ⟨((-3565, 2530, -3910), (-4370,
    -115,
    3910), (1610, 5290, 1955)), 3, 0, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0342 : BasePool := (.node gPool2p1_pool1_part_0340
    gPool2p1_pool1_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0343 : BasePool := (.leaf ⟨((-3565, 3910, -2530), (-1610,
    1955,
    5290), (4370, 3910, -115)), 3, 0, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0344 : BasePool := (.leaf ⟨((5405, -1610, 1610), (1610,
    5635,
    230),
    (-1610, 230, 5635)), 3, 0, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0345 : BasePool := (.node gPool2p1_pool1_part_0343
    gPool2p1_pool1_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0346 : BasePool := (.node gPool2p1_pool1_part_0342
    gPool2p1_pool1_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0347 : BasePool := (.node gPool2p1_pool1_part_0339
    gPool2p1_pool1_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0348 : BasePool := (.node gPool2p1_pool1_part_0332
    gPool2p1_pool1_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0349 : BasePool := (.leaf ⟨((5015, 2720,
    -1360), (-2720, 5185, 340), (1360, 340, 5695)), 1, 0, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0350 : BasePool := (.leaf ⟨((-2975, 1700, 4760),
    (-3740, 2975, -3400), (-3400, -4760, -425)), 4, 0, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0351 : BasePool := (.node gPool2p1_pool1_part_0349
    gPool2p1_pool1_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0352 : BasePool := (.leaf ⟨((-4505, -340,
    3740), (-3740, 935, -4420), (-340, -5780, -935)), 4, 0, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0353 : BasePool := (.leaf ⟨((-3519, 0, 4692),
    (-2208, -5175, -1656), (4140, -2760, 3105)), 0, 3, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0354 : BasePool := (.node gPool2p1_pool1_part_0352
    gPool2p1_pool1_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0355 : BasePool := (.node gPool2p1_pool1_part_0351
    gPool2p1_pool1_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0356 : BasePool := (.leaf ⟨((-5175, 0,
    -2760), (2208, -3519, -4140), (-1656, -4692, 3105)), 0, 4, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0357 : BasePool := (.leaf ⟨((5865, 0, 0), (0,
    5313, 2484), (0, -2484, 5313)), 0, 5, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0358 : BasePool := (.node gPool2p1_pool1_part_0356
    gPool2p1_pool1_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0359 : BasePool := (.leaf ⟨((5015, 1360, 2720), (-1360,
    5695, -340), (-2720, -340, 5185)), 3, 0, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0360 : BasePool := (.leaf ⟨((-4505, 3740, 340), (-340,
    -935,
    5780), (3740, 4420, 935)), 3, 0, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0361 : BasePool := (.node gPool2p1_pool1_part_0359
    gPool2p1_pool1_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0362 : BasePool := (.node gPool2p1_pool1_part_0358
    gPool2p1_pool1_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0363 : BasePool := (.node gPool2p1_pool1_part_0355
    gPool2p1_pool1_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0364 : BasePool := (.leaf ⟨((-2975, 4760,
    -1700), (-3400, -425, 4760), (3740, 3400, 2975)), 3, 0, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0365 : BasePool := (.leaf ⟨((-5661, 102, -1530),
    (-1530, -765, 5610), (-102, 5814, 765)), 0, 1, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0366 : BasePool := (.node gPool2p1_pool1_part_0364
    gPool2p1_pool1_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0367 : BasePool := (.leaf ⟨((-4947, -2754, 1530),
    (2754, -2397, 4590), (-1530, 4590, 3315)), 0, 4, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0368 : BasePool := (.leaf ⟨((3213, 3366, -3570), (1734,
    3213, 4590), (4590, -3570, 765)), 0, 4, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0369 : BasePool := (.node gPool2p1_pool1_part_0367
    gPool2p1_pool1_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0370 : BasePool := (.node gPool2p1_pool1_part_0366
    gPool2p1_pool1_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0371 : BasePool := (.leaf ⟨((765, -3570, -4590),
    (-4590, -3213, 1734), (-3570, 3366, -3213)), 0, 6, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0372 : BasePool := (.leaf ⟨((-1683, 5610, 306), (1530,
    765, -5610), (-5406, -1530, -1683)), 0, 2, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0373 : BasePool := (.node gPool2p1_pool1_part_0371
    gPool2p1_pool1_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0374 : BasePool := (.leaf ⟨((5313, 0, 2484), (0, 5865,
    0), (-2484, 0, 5313)), 0, 2, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0375 : BasePool := (.leaf ⟨((4029, 1530, -3978), (-3978,
    3315,
    -2754), (1530,
    4590, 3315)), 0, 2, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0376 : BasePool := (.node gPool2p1_pool1_part_0374
    gPool2p1_pool1_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0377 : BasePool := (.node gPool2p1_pool1_part_0373
    gPool2p1_pool1_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0378 : BasePool := (.node gPool2p1_pool1_part_0370
    gPool2p1_pool1_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0379 : BasePool := (.node gPool2p1_pool1_part_0363
    gPool2p1_pool1_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0380 : BasePool := (.node gPool2p1_pool1_part_0348
    gPool2p1_pool1_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0381 : BasePool := (.node gPool2p1_pool1_part_0317
    gPool2p1_pool1_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0382 : BasePool := (.leaf ⟨((-765,
    4590, 3570), (1290, 3645, -4410), (-5670, 210, -1485)), 0, 0, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0383 : BasePool := (.leaf ⟨((4125, -2250,
    3510), (990, 5325, 2250), (-4050, -990, 4125)), 0, 0, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0384 : BasePool := (.node gPool2p1_pool1_part_0382
    gPool2p1_pool1_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0385 : BasePool := (.leaf ⟨((5085, -2910,
    -270), (2790, 4995, -1290), (870, 990, 5715)), 0, 0, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0386 : BasePool := (.leaf ⟨((-1485, 5670, -210),
    (-3570, -765, 4590), (4410, 1290, 3645)), 0, 0, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0387 : BasePool := (.node gPool2p1_pool1_part_0385
    gPool2p1_pool1_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0388 : BasePool := (.node gPool2p1_pool1_part_0384
    gPool2p1_pool1_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0389 : BasePool := (.leaf ⟨((-2205, 3690,
    3990), (-2910, 2835, -4230), (-4590, -3570, 765)), 0, 0, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0390 : BasePool := (.leaf ⟨((765, -5670, -1290),
    (3570, 1485, -4410), (4590, -210, 3645)), 0, 0, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0391 : BasePool := (.node gPool2p1_pool1_part_0389
    gPool2p1_pool1_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0392 : BasePool := (.leaf ⟨((-115, 4370, 3910),
    (5750, 851, -782), (-1150, 3818, -4301)), 2, 5, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0393 : BasePool := (.leaf ⟨((3565, 2530, -3910), (3910,
    -4301, 782), (-2530, -3082, -4301)), 2, 5, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0394 : BasePool := (.node gPool2p1_pool1_part_0392
    gPool2p1_pool1_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0395 : BasePool := (.node gPool2p1_pool1_part_0391
    gPool2p1_pool1_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0396 : BasePool := (.node gPool2p1_pool1_part_0388
    gPool2p1_pool1_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0397 : BasePool := (.leaf ⟨((4301,
    -2530, 3082), (-3910, -3565, 2530), (782, -3910, -4301)), 2, 3, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0398 : BasePool := (.leaf ⟨((-115, -3910,
    -4370), (1150, -4301, 3818), (-5750, -782, 851)), 2, 6, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0399 : BasePool := (.node gPool2p1_pool1_part_0397
    gPool2p1_pool1_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0400 : BasePool := (.leaf ⟨((-3565, -2530,
    3910), (-1334, -4163, -3910), (4462, -3266, 1955)), 2, 4, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0401 : BasePool := (.leaf ⟨((1955, -5290,
    -1610), (5474, 2093, -230), (782, -1426, 5635)), 2, 4, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0402 : BasePool := (.node gPool2p1_pool1_part_0400
    gPool2p1_pool1_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0403 : BasePool := (.node gPool2p1_pool1_part_0399
    gPool2p1_pool1_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0404 : BasePool := (.leaf ⟨((-4163, -3910, 1334), (3266,
    -1955, 4462), (-2530, 3910, 3565)), 4, 3, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0405 : BasePool := (.leaf ⟨((3565, -3910, -2530), (-2530,
    -4301, 3082), (-3910, -782, -4301)), 4, 5, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0406 : BasePool := (.node gPool2p1_pool1_part_0404
    gPool2p1_pool1_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0407 : BasePool := (.leaf ⟨((-3059, 4738, -1610), (2438,
    3059,
    4370), (4370, 1610, -3565)), 1, 1, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0408 : BasePool := (.leaf ⟨((3565, -4370, 1610), (-1610,
    -3059, -4738), (4370, 2438, -3059)), 2, 6, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0409 : BasePool := (.node gPool2p1_pool1_part_0407
    gPool2p1_pool1_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0410 : BasePool := (.node gPool2p1_pool1_part_0406
    gPool2p1_pool1_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0411 : BasePool := (.node gPool2p1_pool1_part_0403
    gPool2p1_pool1_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0412 : BasePool := (.node gPool2p1_pool1_part_0396
    gPool2p1_pool1_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0413 : BasePool := (.leaf ⟨((4531, 1610, -3358), (1150,
    -5635,
    -1150), (-3542, 230, -4669)),
    4, 3, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0414 : BasePool := (.leaf ⟨((-1955, 782, 5474), (1610,
    5635,
    -230), (-5290, 1426, -2093)), 4, 6, 5,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0415 : BasePool := (.node gPool2p1_pool1_part_0413
    gPool2p1_pool1_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0416 : BasePool := (.leaf ⟨((-2925, -3150, 3990), (3990,
    -4275, -450), (3150, 2490, 4275)), 0, 0, 8,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0417 : BasePool := (.leaf ⟨((5085, 270, -2910), (-870,
    5715,
    -990), (2790, 1290, 4995)), 0, 0, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0418 : BasePool := (.node gPool2p1_pool1_part_0416
    gPool2p1_pool1_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0419 : BasePool := (.node gPool2p1_pool1_part_0415
    gPool2p1_pool1_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0420 : BasePool := (.leaf ⟨((-5267, -506, 2530), (-2530,
    -115,
    -5290), (506, -5842, -115)), 1, 1,
    16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0421 : BasePool := (.leaf ⟨((-5405, -2254, -322), (-1610,
    3197, 4646), (-1610, 4370, -3565)), 4, 5, 15,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0422 : BasePool := (.node gPool2p1_pool1_part_0420
    gPool2p1_pool1_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0423 : BasePool := (.leaf ⟨((-3197, 2254, -4370), (1610,
    5405,
    1610), (4646, -322, -3565)), 1, 1, 15,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0424 : BasePool := (.leaf ⟨((1357, -1610, -5474), (-5474,
    -1955, -782), (-1610, 5290, -1955)), 1, 2, 4,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0425 : BasePool := (.node gPool2p1_pool1_part_0423
    gPool2p1_pool1_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0426 : BasePool := (.node gPool2p1_pool1_part_0422
    gPool2p1_pool1_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0427 : BasePool := (.node gPool2p1_pool1_part_0419
    gPool2p1_pool1_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0428 : BasePool := (.leaf ⟨((-115, -2530, -5290), (-506,
    -5267, 2530), (-5842, 506,
    -115)), 1, 4, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0429 : BasePool := (.leaf ⟨((4669, -3542, -230), (3358,
    4531,
    -1610), (1150, 1150, 5635)),
    1, 4, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0430 : BasePool := (.node gPool2p1_pool1_part_0428
    gPool2p1_pool1_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0431 : BasePool := (.leaf ⟨((-5635, 1150, -1150), (1610,
    4531,
    -3358), (230, -3542,
    -4669)), 3, 6, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0432 : BasePool := (.leaf ⟨((-851, 3818, 4370), (-782,
    4301,
    -3910), (-5750, -1150, -115)),
    4, 4, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0433 : BasePool := (.node gPool2p1_pool1_part_0431
    gPool2p1_pool1_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0434 : BasePool := (.node gPool2p1_pool1_part_0430
    gPool2p1_pool1_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0435 : BasePool := (.leaf ⟨((4125, -4050, -990), (3510,
    4125,
    -2250), (2250, 990,
    5325)), 0, 0, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0436 : BasePool := (.leaf ⟨((1965, -2790, -4770), (-5310,
    -2355, -810), (-1530, 4590,
    -3315)), 0, 0, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0437 : BasePool := (.node gPool2p1_pool1_part_0435
    gPool2p1_pool1_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0438 : BasePool := (.leaf ⟨((-1155, 5490, -1710), (4410,
    1965,
    3330), (3690,
    -630, -4515)), 0, 0, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0439 : BasePool := (.leaf ⟨((1965, -4770, 2790), (-1530,
    -3315, -4590), (5310, 810,
    -2355)), 0, 0, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0440 : BasePool := (.node gPool2p1_pool1_part_0438
    gPool2p1_pool1_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0441 : BasePool := (.node gPool2p1_pool1_part_0437
    gPool2p1_pool1_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0442 : BasePool := (.node gPool2p1_pool1_part_0434
    gPool2p1_pool1_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0443 : BasePool := (.node gPool2p1_pool1_part_0427
    gPool2p1_pool1_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0444 : BasePool := (.node gPool2p1_pool1_part_0412
    gPool2p1_pool1_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0445 : BasePool := (.leaf ⟨((4669, 3358, 1150),
    (3542, -4531, -1150), (230, 1610, -5635)), 1, 4, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0446 : BasePool := (.leaf ⟨((-4301, -1150, -3818),
    (3910, -115, -4370), (782, -5750, 851)), 3, 2, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0447 : BasePool := (.node gPool2p1_pool1_part_0445
    gPool2p1_pool1_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0448 : BasePool := (.leaf ⟨((115, -1150, -5750),
    (-5290, 2461, -598), (2530, 5198, -989)), 3, 6, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0449 : BasePool := (.leaf ⟨((1965, -5310, 1530), (2790,
    2355, 4590), (-4770, -810, 3315)), 0, 0, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0450 : BasePool := (.node gPool2p1_pool1_part_0448
    gPool2p1_pool1_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0451 : BasePool := (.node gPool2p1_pool1_part_0447
    gPool2p1_pool1_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0452 : BasePool := (.leaf ⟨((-3315, 4590, 1530),
    (-3510, -1005, -4590), (-3330, -3510, 3315)), 0, 0, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0453 : BasePool := (.leaf ⟨((-5805, 210, 810), (810,
    2835, 5070), (-210, 5130, -2835)), 0, 0, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0454 : BasePool := (.node gPool2p1_pool1_part_0452
    gPool2p1_pool1_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0455 : BasePool := (.leaf ⟨((4995, 1290, 2790), (-990,
    5715, -870), (-2910, 270, 5085)), 0, 0, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0456 : BasePool := (.leaf ⟨((-5805, 810, -210), (-210,
    -2835,
    -5130), (-810, -5070, 2835)), 0, 0, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0457 : BasePool := (.node gPool2p1_pool1_part_0455
    gPool2p1_pool1_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0458 : BasePool := (.node gPool2p1_pool1_part_0454
    gPool2p1_pool1_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0459 : BasePool := (.node gPool2p1_pool1_part_0451
    gPool2p1_pool1_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0460 : BasePool := (.leaf ⟨((4301, 3910,
    -782), (-1150, 115, -5750), (-3818, 4370, 851)), 4, 2, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0461 : BasePool := (.leaf ⟨((2329, -4828, -2380),
    (-5372, -1921, -1360), (340, 2720, -5185)), 4, 1, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0462 : BasePool := (.node gPool2p1_pool1_part_0460
    gPool2p1_pool1_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0463 : BasePool := (.leaf ⟨((765, -3990,
    -4230), (4590, -2205, 2910), (-3570, -3690, 2835)), 0, 0, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0464 : BasePool := (.leaf ⟨((5635, 230, -1610),
    (1150, -4669, 3358), (-1150, -3542, -4531)), 3, 5, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0465 : BasePool := (.node gPool2p1_pool1_part_0463
    gPool2p1_pool1_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0466 : BasePool := (.node gPool2p1_pool1_part_0462
    gPool2p1_pool1_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0467 : BasePool := (.leaf ⟨((3383,
    3944, -2720), (-4760, 3145, -1360), (544, 2992, 5015)), 2, 1, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0468 : BasePool := (.leaf ⟨((-2975, 4964,
    -952), (-1700, -2023, -5236), (-4760, -2380, 2465)), 4, 6, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0469 : BasePool := (.node gPool2p1_pool1_part_0467
    gPool2p1_pool1_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0470 : BasePool := (.leaf ⟨((935,
    -3196, -4828), (4420, 3553, -1496), (3740, -3400, 2975)), 1, 5, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0471 : BasePool := (.leaf ⟨((-2975, 3740,
    -3400), (-4828, -935, 3196), (1496, 4420, 3553)), 4, 2, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0472 : BasePool := (.node gPool2p1_pool1_part_0470
    gPool2p1_pool1_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0473 : BasePool := (.node gPool2p1_pool1_part_0469
    gPool2p1_pool1_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0474 : BasePool := (.node gPool2p1_pool1_part_0466
    gPool2p1_pool1_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0475 : BasePool := (.node gPool2p1_pool1_part_0459
    gPool2p1_pool1_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0476 : BasePool := (.leaf ⟨((-5185, -2720, 340), (-1904,
    4097,
    3740), (-1972, 3196, -4505)), 4, 4, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0477 : BasePool := (.leaf ⟨((-765, 1530, 5610), (-5730,
    765,
    -990), (-990, -5610, 1395)), 0, 0, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0478 : BasePool := (.node gPool2p1_pool1_part_0476
    gPool2p1_pool1_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0479 : BasePool := (.leaf ⟨((4995, 2790, -1290), (-2910,
    5085,
    -270), (990, 870, 5715)), 0, 0, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0480 : BasePool := (.leaf ⟨((3645, 1290, -4410), (4590,
    -765,
    3570), (210, -5670, -1485)), 0, 0, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0481 : BasePool := (.node gPool2p1_pool1_part_0479
    gPool2p1_pool1_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0482 : BasePool := (.node gPool2p1_pool1_part_0478
    gPool2p1_pool1_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0483 : BasePool := (.leaf ⟨((-2975, 5032, -476), (4760,
    2975,
    1700), (1700, 476, -5593)), 1, 6, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0484 : BasePool := (.leaf ⟨((-3145, 4760, 1360), (-1768,
    425,
    -5576), (-4624, -3400, 1207)), 2, 3, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0485 : BasePool := (.node gPool2p1_pool1_part_0483
    gPool2p1_pool1_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0486 : BasePool := (.leaf ⟨((-5185, -2380, 1360), (-340,
    -2329, -5372), (2720, -4828, 1921)), 2, 5, 0,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0487 : BasePool := (.leaf ⟨((3553, -3196, 3400), (-4420,
    -935,
    3740), (-1496, -4828, -2975)), 3, 1, 0,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0488 : BasePool := (.node gPool2p1_pool1_part_0486
    gPool2p1_pool1_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0489 : BasePool := (.node gPool2p1_pool1_part_0485
    gPool2p1_pool1_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0490 : BasePool := (.node gPool2p1_pool1_part_0482
    gPool2p1_pool1_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0491 : BasePool := (.leaf ⟨((-2975, -3400, 3740), (-4216,
    4063, 340), (-2788, -2516,
    -4505)), 4, 4, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0492 : BasePool := (.leaf ⟨((-5695, -1088, -884), (-1360,
    5185, 2380), (340, 2516,
    -5287)), 4, 5, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0493 : BasePool := (.node gPool2p1_pool1_part_0491
    gPool2p1_pool1_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0494 : BasePool := (.leaf ⟨((-2975, -952, 4964), (-4760,
    2465,
    -2380), (-1700,
    -5236, -2023)), 4, 5, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0495 : BasePool := (.leaf ⟨((-935, 5780, -340), (340, -289,
    -5848), (-5780, -952,
    -289)), 4, 6, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0496 : BasePool := (.node gPool2p1_pool1_part_0494
    gPool2p1_pool1_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0497 : BasePool := (.node gPool2p1_pool1_part_0493
    gPool2p1_pool1_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0498 : BasePool := (.leaf ⟨((-5695, -340, -1360), (-1292,
    -935, 5644),
    (-544, 5780, 833)), 1, 2, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0499 : BasePool := (.leaf ⟨((-5015, 2992, -544), (-1360,
    -3145, -4760), (-2720,
    -3944, 3383)), 2, 5, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0500 : BasePool := (.node gPool2p1_pool1_part_0498
    gPool2p1_pool1_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0501 : BasePool := (.leaf ⟨((2465, -5236, 952), (2380,
    2023,
    4964), (-4760,
    -1700, 2975)), 2, 5, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0502 : BasePool := (.leaf ⟨((-4063, -2516, -3400), (340,
    4505,
    -3740), (4216, -2788,
    -2975)), 3, 4, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0503 : BasePool := (.node gPool2p1_pool1_part_0501
    gPool2p1_pool1_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0504 : BasePool := (.node gPool2p1_pool1_part_0500
    gPool2p1_pool1_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0505 : BasePool := (.node gPool2p1_pool1_part_0497
    gPool2p1_pool1_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0506 : BasePool := (.node gPool2p1_pool1_part_0490
    gPool2p1_pool1_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0507 : BasePool := (.node gPool2p1_pool1_part_0475
    gPool2p1_pool1_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0508 : BasePool := (.node gPool2p1_pool1_part_0444
    gPool2p1_pool1_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0509 : BasePool := (.node gPool2p1_pool1_part_0381
    gPool2p1_pool1_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p1_pool1_part_0510 : BasePool := (.node gPool2p1_pool1_part_0254
    gPool2p1_pool1_part_0509)

/-- Generated certificate root. -/
noncomputable def pool1 : BasePool := gPool2p1_pool1_part_0510

theorem pool1_ok : poolValid 17 23 dirs17 dirs23 pool1 = true := by
  decide +kernel

end Sun273568.Quad.Geo2
