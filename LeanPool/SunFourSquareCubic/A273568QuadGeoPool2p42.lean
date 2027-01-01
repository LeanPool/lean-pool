/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable2

/-! # Quad Geo Pool2p42 -/

@[expose] public section

namespace Sun273568.Quad.Geo2
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool42` for the quad geo pool2p42 case. -/
noncomputable abbrev gPool2p42_pool42_part_0000 : BasePool := (.leaf ⟨((3935, -2828, -3304), (-2380,
    2329, -4828), (3640, 4580, 415)), 3, 5, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0001 : BasePool := (.leaf ⟨((-5065, -704, -2872), (-2560,
    3895,
    3560), (1480, 4328, -3671)), 3, 5, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0002 : BasePool := (.node gPool2p42_pool42_part_0000
    gPool2p42_pool42_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0003 : BasePool := (.leaf ⟨((5815, 656, -392), (-560,
    5705,
    1240), (520, -1192, 5719)), 3, 5, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0004 : BasePool := (.leaf ⟨((-5735, -436, -1148), (140,
    5215, -2680),
    (1220, -2648, -5089)), 3, 5, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0005 : BasePool := (.node gPool2p42_pool42_part_0003
    gPool2p42_pool42_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0006 : BasePool := (.node gPool2p42_pool42_part_0002
    gPool2p42_pool42_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0007 : BasePool := (.leaf ⟨((3175, -4924, 268), (3260,
    2335,
    4280), (-3700, -2168, 4001)), 3, 5, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0008 : BasePool := (.leaf ⟨((1025, 1276, -5632), (3740,
    -4505, -340),
    (-4400, -3532, -1601)), 3, 5, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0009 : BasePool := (.node gPool2p42_pool42_part_0007
    gPool2p42_pool42_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0010 : BasePool := (.leaf ⟨((-3145, 2992, 3944), (3440,
    4681,
    -808), (-3560, 1880, -4265)), 3, 6, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0011 : BasePool := (.leaf ⟨((-4865, -700, -3200), (-2980,
    -1433,
    4844), (-1360, 5644, 833)), 3, 6, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0012 : BasePool := (.node gPool2p42_pool42_part_0010
    gPool2p42_pool42_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0013 : BasePool := (.node gPool2p42_pool42_part_0009
    gPool2p42_pool42_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0014 : BasePool := (.node gPool2p42_pool42_part_0006
    gPool2p42_pool42_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0015 : BasePool := (.leaf ⟨((-2335, 4120,
    -3460), (4280, -863, -3916), (-3260, -4084, -2663)), 3, 6, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0016 : BasePool := (.leaf ⟨((-2905, 916,
    5012), (-4660, 1855, -3040), (-2060, -5488, -191)), 3, 6, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0017 : BasePool := (.node gPool2p42_pool42_part_0015
    gPool2p42_pool42_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0018 : BasePool := (.leaf ⟨((-3913,
    2416, 3640), (-4016, -3913, -1720), (1720, -3640, 4265)), 4, 1, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0019 : BasePool := (.leaf ⟨((1705, -5560,
    -760), (-632, 599, -5800), (5576, 1768, -425)), 4, 1, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0020 : BasePool := (.node gPool2p42_pool42_part_0018
    gPool2p42_pool42_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0021 : BasePool := (.node gPool2p42_pool42_part_0017
    gPool2p42_pool42_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0022 : BasePool := (.leaf ⟨((4097,
    3196, -2720), (2404, -4903, -2140), (-3440, 380, -4735)), 4, 1, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0023 : BasePool := (.leaf ⟨((-4967,
    1244, -2860), (2756, -767, -5120), (-1460, -5680, 65)), 4, 1, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0024 : BasePool := (.node gPool2p42_pool42_part_0022
    gPool2p42_pool42_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0025 : BasePool := (.leaf ⟨((-4543, 1876, -3200), (3124,
    -793, -4900), (-2000, -5500, -385)), 4, 1, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0026 : BasePool := (.leaf ⟨((5303, 1360, 2104), (80,
    -5015,
    3040), (2504, -2720, -4553)), 4, 2, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0027 : BasePool := (.node gPool2p42_pool42_part_0025
    gPool2p42_pool42_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0028 : BasePool := (.node gPool2p42_pool42_part_0024
    gPool2p42_pool42_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0029 : BasePool := (.node gPool2p42_pool42_part_0021
    gPool2p42_pool42_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0030 : BasePool := (.node gPool2p42_pool42_part_0014
    gPool2p42_pool42_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0031 : BasePool := (.leaf ⟨((-1985, 2060, 5120), (2516,
    -4505, 2788), (4912, 3140, 641)), 4,
    2, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0032 : BasePool := (.leaf ⟨((-3913, 3640, 2416), (-1720,
    -4265, 3640), (4016, 1720, 3913)), 4, 2, 8,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0033 : BasePool := (.node gPool2p42_pool42_part_0031
    gPool2p42_pool42_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0034 : BasePool := (.leaf ⟨((-4543, -3200, 1876), (-2000,
    -385, -5500), (3124, -4900, -793)), 4, 2,
    12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0035 : BasePool := (.leaf ⟨((-3383, 4760, -544), (2200,
    2135, 5000), (4256, 2680, -3017)), 4, 2, 13,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0036 : BasePool := (.node gPool2p42_pool42_part_0034
    gPool2p42_pool42_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0037 : BasePool := (.node gPool2p42_pool42_part_0033
    gPool2p42_pool42_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0038 : BasePool := (.leaf ⟨((4097, -3740, -1904), (4100,
    4135, 700), (896, -1820, 5503)), 4,
    2, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0039 : BasePool := (.leaf ⟨((-4967, -2860, 1244), (-1460,
    65, -5680), (2756, -5120, -767)), 4, 2, 16,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0040 : BasePool := (.node gPool2p42_pool42_part_0038
    gPool2p42_pool42_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0041 : BasePool := (.leaf ⟨((-3425, 4760, -100), (4216,
    2975, -2788), (-2212, -1700, -5159)), 4, 3,
    3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0042 : BasePool := (.leaf ⟨((5609, -80, -1712), (-1712,
    -535, -5584), (-80, 5840, -535)), 4, 3, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0043 : BasePool := (.node gPool2p42_pool42_part_0041
    gPool2p42_pool42_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0044 : BasePool := (.node gPool2p42_pool42_part_0040
    gPool2p42_pool42_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0045 : BasePool := (.node gPool2p42_pool42_part_0037
    gPool2p42_pool42_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0046 : BasePool := (.leaf ⟨((4697, 3460, 604), (1820,
    -1535,
    -5360), (-3004, 4480, -2303)),
    4, 3, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0047 : BasePool := (.leaf ⟨((-5089, -1220, -2648), (1148,
    -5735, 436), (-2680, -140, 5215)), 4, 3,
    8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0048 : BasePool := (.node gPool2p42_pool42_part_0046
    gPool2p42_pool42_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0049 : BasePool := (.leaf ⟨((5527, 320, -1936), (1600,
    2615,
    5000), (1136, -5240, 2377)), 4, 3,
    15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0050 : BasePool := (.leaf ⟨((4697, 604, 3460), (3004,
    2303,
    -4480), (-1820, 5360, 1535)), 4, 4, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0051 : BasePool := (.node gPool2p42_pool42_part_0049
    gPool2p42_pool42_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0052 : BasePool := (.node gPool2p42_pool42_part_0048
    gPool2p42_pool42_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0053 : BasePool := (.leaf ⟨((5609, -1712, -80), (80, 535,
    -5840), (1712, 5584, 535)), 4, 4, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0054 : BasePool := (.leaf ⟨((-5089, -2648, -1220), (2680,
    -5215, 140), (-1148, -436, 5735)), 4, 4, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0055 : BasePool := (.node gPool2p42_pool42_part_0053
    gPool2p42_pool42_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0056 : BasePool := (.leaf ⟨((3239, 3748, -3140), (4700,
    -3425, 760), (-1348, -2936, -4895)), 4, 4, 13,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0057 : BasePool := (.leaf ⟨((-2905, -2492, 4444), (-3740,
    -2431, -3808), (3460, -4720, -385)), 4, 5, 5,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0058 : BasePool := (.node gPool2p42_pool42_part_0056
    gPool2p42_pool42_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0059 : BasePool := (.node gPool2p42_pool42_part_0055
    gPool2p42_pool42_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0060 : BasePool := (.node gPool2p42_pool42_part_0052
    gPool2p42_pool42_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0061 : BasePool := (.node gPool2p42_pool42_part_0045
    gPool2p42_pool42_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0062 : BasePool := (.node gPool2p42_pool42_part_0030
    gPool2p42_pool42_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0063 : BasePool := (.leaf ⟨((-5225, -2656, -208), (1760,
    -3785,
    4120), (-2000, 3608, 4169)), 4, 5, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0064 : BasePool := (.leaf ⟨((-4385, 3308, -2056), (1580,
    -1319,
    -5492), (-3560, -4660, 95)), 4, 5, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0065 : BasePool := (.node gPool2p42_pool42_part_0063
    gPool2p42_pool42_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0066 : BasePool := (.leaf ⟨((-2905, -524, 5068), (2060,
    5215,
    1720), (-4660, 2632, -2399)), 4, 5, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0067 : BasePool := (.leaf ⟨((4895, 2056, -2492), (-2840,
    4895,
    -1540), (1540, 2492, 5081)), 4, 5, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0068 : BasePool := (.node gPool2p42_pool42_part_0066
    gPool2p42_pool42_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0069 : BasePool := (.node gPool2p42_pool42_part_0065
    gPool2p42_pool42_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0070 : BasePool := (.leaf ⟨((-2585, -1684, 4988),
    (3860, -4385, 520), (3580, 3512, 3041)), 4, 5, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0071 : BasePool := (.leaf ⟨((5185, 2516, 1088), (-2740,
    4825, 1900), (-80, -2188, 5441)), 4, 5, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0072 : BasePool := (.node gPool2p42_pool42_part_0070
    gPool2p42_pool42_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0073 : BasePool := (.leaf ⟨((-4375, 3712, 1216), (-3200,
    -2359, -4312), (-2240, -3880, 3785)), 4, 5, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0074 : BasePool := (.leaf ⟨((-2905, 4444, -2492), (-3460,
    385, 4720), (3740, 3808, 2431)), 4, 6, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0075 : BasePool := (.node gPool2p42_pool42_part_0073
    gPool2p42_pool42_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0076 : BasePool := (.node gPool2p42_pool42_part_0072
    gPool2p42_pool42_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0077 : BasePool := (.node gPool2p42_pool42_part_0069
    gPool2p42_pool42_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0078 : BasePool := (.leaf ⟨((-5185, -1904,
    1972), (-2560, 1855, -4940), (980, -5228, -2471)), 4, 6, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0079 : BasePool := (.leaf ⟨((4895, -2492, 2056),
    (1540, 5081, 2492), (-2840, -1540, 4895)), 4, 6, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0080 : BasePool := (.node gPool2p42_pool42_part_0078
    gPool2p42_pool42_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0081 : BasePool := (.leaf ⟨((-2335, 1468, 5176),
    (-1220, 5351, -2068), (-5240, -1900, -1825)), 4, 6, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0082 : BasePool := (.leaf ⟨((1449, -2760, -4968),
    (4968, 3105, -276), (2760, -4140, 3105)), 0, 2, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0083 : BasePool := (.node gPool2p42_pool42_part_0081
    gPool2p42_pool42_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0084 : BasePool := (.node gPool2p42_pool42_part_0080
    gPool2p42_pool42_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0085 : BasePool := (.leaf ⟨((2093, -230,
    -5474), (1426, -5635, 782), (-5290, -1610, -1955)), 4, 3, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0086 : BasePool := (.leaf ⟨((-5635, 230, -1610),
    (1426, -2093, -5290), (-782, -5474, 1955)), 2, 4, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0087 : BasePool := (.node gPool2p42_pool42_part_0085
    gPool2p42_pool42_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0088 : BasePool := (.leaf ⟨((-5695, -340,
    1360), (-1292, -935, -5644), (544, -5780, 833)), 2, 3, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0089 : BasePool := (.leaf ⟨((-5015, 2720, 1360),
    (-2720, -2839, -4352), (-1360, -4352, 3689)), 3, 5, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0090 : BasePool := (.node gPool2p42_pool42_part_0088
    gPool2p42_pool42_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0091 : BasePool := (.node gPool2p42_pool42_part_0087
    gPool2p42_pool42_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0092 : BasePool := (.node gPool2p42_pool42_part_0084
    gPool2p42_pool42_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0093 : BasePool := (.node gPool2p42_pool42_part_0077
    gPool2p42_pool42_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0094 : BasePool := (.leaf ⟨((-5085, -2370, -1710),
    (-1530,
    -765, 5610), (-2490, 5310, 45)), 0, 0, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0095 : BasePool := (.leaf ⟨((-1855, 4660, 3040), (4940,
    -95,
    3160), (2560, 3560, -3895)), 4, 0, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0096 : BasePool := (.node gPool2p42_pool42_part_0094
    gPool2p42_pool42_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0097 : BasePool := (.leaf ⟨((5185, -2380, -1360), (1460,
    -65, 5680), (-2320, -5360, 535)), 4, 0, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0098 : BasePool := (.leaf ⟨((-2465, 2380, 4760), (4340,
    3935, 280), (-3080, 3640, -3415)), 2, 0, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0099 : BasePool := (.node gPool2p42_pool42_part_0097
    gPool2p42_pool42_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0100 : BasePool := (.node gPool2p42_pool42_part_0096
    gPool2p42_pool42_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0101 : BasePool := (.leaf ⟨((-1985, 2860, -4720), (5420,
    65,
    -2240), (-1040, -5120, -2665)), 2, 0, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0102 : BasePool := (.leaf ⟨((2585, 1820, -4940), (2860,
    4135, 3020), (4420, -3740, 935)), 2, 0, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0103 : BasePool := (.node gPool2p42_pool42_part_0101
    gPool2p42_pool42_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0104 : BasePool := (.leaf ⟨((4385, 760, -3820), (520,
    -5815,
    -560), (-3860, 80, -4415)), 3, 0, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0105 : BasePool := (.leaf ⟨((-1985, -4720, 2860), (-1040,
    -2665, -5120), (5420, -2240, 65)), 3, 0, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0106 : BasePool := (.node gPool2p42_pool42_part_0104
    gPool2p42_pool42_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0107 : BasePool := (.node gPool2p42_pool42_part_0103
    gPool2p42_pool42_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0108 : BasePool := (.node gPool2p42_pool42_part_0100
    gPool2p42_pool42_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0109 : BasePool := (.leaf ⟨((-2637, 4434, 2790), (-3570,
    765, -4590), (-3834, -3762, 2355)), 0, 1,
    10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0110 : BasePool := (.leaf ⟨((-4557, 3690, -126), (-1926,
    -2205, 5082), (3150, 3990, 2925)), 0, 2, 14,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0111 : BasePool := (.node gPool2p42_pool42_part_0109
    gPool2p42_pool42_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0112 : BasePool := (.leaf ⟨((-2205, 3690, 3990), (5418,
    1155, 1926), (426, 4410, -3843)), 0, 3, 16,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0113 : BasePool := (.leaf ⟨((3645, 4590, -210), (2754,
    -2397, -4590), (-3678, 2754, -3645)), 0, 4, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0114 : BasePool := (.node gPool2p42_pool42_part_0112
    gPool2p42_pool42_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0115 : BasePool := (.node gPool2p42_pool42_part_0111
    gPool2p42_pool42_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0116 : BasePool := (.leaf ⟨((-2205, 3990, 3690), (426,
    -3843, 4410), (5418, 1926, 1155)), 0, 4, 14,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0117 : BasePool := (.leaf ⟨((5785, -740, 620), (-620,
    -5735,
    -1060), (740, 980, -5735)), 2, 0, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0118 : BasePool := (.node gPool2p42_pool42_part_0116
    gPool2p42_pool42_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0119 : BasePool := (.leaf ⟨((1985, -5120, 2060), (-4960,
    -2615, -1720), (2420, -1160, -5215)), 3, 0, 7,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0120 : BasePool := (.leaf ⟨((5225, -2000, -1760), (-2000,
    -385, -5500), (1760, 5500, -1025)), 4, 0, 12,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0121 : BasePool := (.node gPool2p42_pool42_part_0119
    gPool2p42_pool42_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0122 : BasePool := (.node gPool2p42_pool42_part_0118
    gPool2p42_pool42_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0123 : BasePool := (.node gPool2p42_pool42_part_0115
    gPool2p42_pool42_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0124 : BasePool := (.node gPool2p42_pool42_part_0108
    gPool2p42_pool42_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0125 : BasePool := (.node gPool2p42_pool42_part_0093
    gPool2p42_pool42_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0126 : BasePool := (.node gPool2p42_pool42_part_0062
    gPool2p42_pool42_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0127 : BasePool := (.leaf ⟨((-4221, 3222, -2490), (-3978,
    -4029, 1530), (-870, 2790, 5085)), 0, 1, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0128 : BasePool := (.leaf ⟨((4995, 990, -2910), (-1458,
    -4125,
    -3906), (-2706, 4050, -3267)), 0, 3, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0129 : BasePool := (.node gPool2p42_pool42_part_0127
    gPool2p42_pool42_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0130 : BasePool := (.leaf ⟨((-5373, 1710, 1614), (-1314,
    1155, -5598), (-1950, -5490, -675)), 0, 3, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0131 : BasePool := (.leaf ⟨((4557, -1926, 3150), (3690,
    2205,
    -3990), (126, 5082, 2925)), 0, 4, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0132 : BasePool := (.node gPool2p42_pool42_part_0130
    gPool2p42_pool42_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0133 : BasePool := (.node gPool2p42_pool42_part_0129
    gPool2p42_pool42_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0134 : BasePool := (.leaf ⟨((4275, 1950, -3510), (-546,
    -4797, -3330), (-3978, 2754, -3315)), 0, 4, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0135 : BasePool := (.leaf ⟨((4995, -2910, 990), (-2706,
    -3267, 4050), (-1458, -3906, -4125)), 0, 4, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0136 : BasePool := (.node gPool2p42_pool42_part_0134
    gPool2p42_pool42_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0137 : BasePool := (.leaf ⟨((-5373, 1614, 1710),
    (-1950, -675, -5490), (-1314, -5598, 1155)), 0, 4, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0138 : BasePool := (.leaf ⟨((4995, -2910, -990),
    (-2706, -3267, -4050), (1458, 3906, -4125)), 0, 4, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0139 : BasePool := (.node gPool2p42_pool42_part_0137
    gPool2p42_pool42_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0140 : BasePool := (.node gPool2p42_pool42_part_0136
    gPool2p42_pool42_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0141 : BasePool := (.node gPool2p42_pool42_part_0133
    gPool2p42_pool42_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0142 : BasePool := (.leaf ⟨((-3651, 4518, 810), (-1782,
    -2349, 5070), (4230, 2910, 2835)), 0, 4, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0143 : BasePool := (.leaf ⟨((765,
    -4590, -3570), (5310, 2019, -1458), (2370, -3042, 4419)), 0, 5, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0144 : BasePool := (.node gPool2p42_pool42_part_0142
    gPool2p42_pool42_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0145 : BasePool := (.leaf ⟨((-4125, 1458, 3906), (-990,
    4995, -2910), (-4050, -2706, -3267)), 0, 6, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0146 : BasePool := (.leaf ⟨((5609, 1712, -80), (-80, 535,
    5840), (1712, -5584, 535)), 2, 1, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0147 : BasePool := (.node gPool2p42_pool42_part_0145
    gPool2p42_pool42_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0148 : BasePool := (.node gPool2p42_pool42_part_0144
    gPool2p42_pool42_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0149 : BasePool := (.leaf ⟨((-4223, 1936, -3580), (4064,
    1727, -3860), (-220, -5260, -2585)), 2, 1, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0150 : BasePool := (.leaf ⟨((2975, -3400, -3740), (2408,
    4769, -2420), (4444, -308, 3815)), 2, 1, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0151 : BasePool := (.node gPool2p42_pool42_part_0149
    gPool2p42_pool42_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0152 : BasePool := (.leaf ⟨((4279, 2872, -2800), (3400,
    -425, 4760), (2128, -5096, -1975)), 2, 1, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0153 : BasePool := (.leaf ⟨((-4415, -560, -3820), (-3040,
    -3073, 3964), (-2380, 4964, 2023)), 2, 6, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0154 : BasePool := (.node gPool2p42_pool42_part_0152
    gPool2p42_pool42_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0155 : BasePool := (.node gPool2p42_pool42_part_0151
    gPool2p42_pool42_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0156 : BasePool := (.node gPool2p42_pool42_part_0148
    gPool2p42_pool42_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0157 : BasePool := (.node gPool2p42_pool42_part_0141
    gPool2p42_pool42_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0158 : BasePool := (.leaf ⟨((1975, 616, -5488), (4760,
    -3145, 1360), (-2800, -4912,
    -1559)), 2, 6, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0159 : BasePool := (.leaf ⟨((2975, -3740, -3400), (-4444,
    -3815, 308), (-2408, 2420,
    -4769)), 3, 2, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0160 : BasePool := (.node gPool2p42_pool42_part_0158
    gPool2p42_pool42_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0161 : BasePool := (.leaf ⟨((-4223, -3580, 1936), (220,
    2585, 5260), (-4064,
    3860, -1727)), 3, 2, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0162 : BasePool := (.leaf ⟨((4279, -2800, 2872), (-2128,
    1975, 5096), (-3400,
    -4760, 425)), 3, 2, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0163 : BasePool := (.node gPool2p42_pool42_part_0161
    gPool2p42_pool42_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0164 : BasePool := (.node gPool2p42_pool42_part_0160
    gPool2p42_pool42_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0165 : BasePool := (.leaf ⟨((3295, -4840, 340), (2104,
    1055,
    -5372),
    (4372, 3140, 2329)), 3, 3, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0166 : BasePool := (.leaf ⟨((3785, 40, -4480), (1064,
    -5705,
    848), (-4352,
    -1360, -3689)), 3, 3, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0167 : BasePool := (.node gPool2p42_pool42_part_0165
    gPool2p42_pool42_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0168 : BasePool := (.leaf ⟨((-4711, 1948, 2900), (-1700,
    2975, -4760),
    (-3052, -4664, -1825)), 3, 4, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0169 : BasePool := (.leaf ⟨((-4415, -3820, -560), (-2380,
    2023, 4964),
    (-3040, 3964, -3073)), 3, 5, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0170 : BasePool := (.node gPool2p42_pool42_part_0168
    gPool2p42_pool42_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0171 : BasePool := (.node gPool2p42_pool42_part_0167
    gPool2p42_pool42_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0172 : BasePool := (.node gPool2p42_pool42_part_0164
    gPool2p42_pool42_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0173 : BasePool := (.leaf ⟨((1975, -5488, 616),
    (-2800, -1559, -4912), (4760, 1360, -3145)), 3, 5, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0174 : BasePool := (.leaf ⟨((-5273, -964, -2380),
    (2564, -2273, -4760), (-140, -5320, 2465)), 4, 1, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0175 : BasePool := (.node gPool2p42_pool42_part_0173
    gPool2p42_pool42_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0176 : BasePool := (.leaf ⟨((-3241, -4088,
    2680), (3400, 425, 4760), (-3512, 4184, 2135)), 4, 1, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0177 : BasePool := (.leaf ⟨((-2401, 3400, 4132),
    (5032, 2975, 476), (-1820, 3740, -4135)), 4, 2, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0178 : BasePool := (.node gPool2p42_pool42_part_0176
    gPool2p42_pool42_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0179 : BasePool := (.node gPool2p42_pool42_part_0175
    gPool2p42_pool42_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0180 : BasePool := (.leaf ⟨((-5273, -2380,
    -964), (-140, 2465, -5320), (2564, -4760, -2273)), 4, 2, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0181 : BasePool := (.leaf ⟨((-3241, 2680, -4088),
    (-3512, 2135, 4184), (3400, 4760, 425)), 4, 2, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0182 : BasePool := (.node gPool2p42_pool42_part_0180
    gPool2p42_pool42_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0183 : BasePool := (.leaf ⟨((2111, -2720, -4748),
    (752, 5185, -2636), (5420, 340, 2215)), 4, 3, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0184 : BasePool := (.leaf ⟨((4951, 3080, 632), (-2632,
    3415,
    3976), (1720, -3640, 4265)), 4, 3, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0185 : BasePool := (.node gPool2p42_pool42_part_0183
    gPool2p42_pool42_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0186 : BasePool := (.node gPool2p42_pool42_part_0182
    gPool2p42_pool42_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0187 : BasePool := (.node gPool2p42_pool42_part_0179
    gPool2p42_pool42_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0188 : BasePool := (.node gPool2p42_pool42_part_0172
    gPool2p42_pool42_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0189 : BasePool := (.node gPool2p42_pool42_part_0157
    gPool2p42_pool42_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0190 : BasePool := (.leaf ⟨((-3607, -4400, -1424), (80,
    -1865, 5560), (-4624, 3400, 1207)), 4, 3, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0191 : BasePool := (.leaf ⟨((4951, 632, 3080), (-1720,
    -4265, 3640), (2632, -3976, -3415)), 4, 4, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0192 : BasePool := (.node gPool2p42_pool42_part_0190
    gPool2p42_pool42_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0193 : BasePool := (.leaf ⟨((-3607, -1424, -4400), (4624,
    -1207, -3400), (-80, -5560, 1865)), 4, 4, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0194 : BasePool := (.leaf ⟨((-5215, -2648, 436), (-2680,
    5089, -1148), (140, -1220, -5735)), 4, 5, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0195 : BasePool := (.node gPool2p42_pool42_part_0193
    gPool2p42_pool42_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0196 : BasePool := (.node gPool2p42_pool42_part_0192
    gPool2p42_pool42_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0197 : BasePool := (.leaf ⟨((-5735, 1148, -436), (-1220,
    -5089, 2648), (140, 2680, 5215)), 4, 5, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0198 : BasePool := (.leaf ⟨((2465, -4760, 2380), (3080,
    -863, -4916), (4340, 3316, 2137)), 4, 6, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0199 : BasePool := (.node gPool2p42_pool42_part_0197
    gPool2p42_pool42_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0200 : BasePool := (.leaf ⟨((3145, 4760, -1360), (4760,
    -2465, 2380), (1360, -2380, -5185)), 4, 0, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0201 : BasePool := (.leaf ⟨((935, 340, 5780), (-1292,
    -5695,
    544), (5644, -1360, -833)), 3, 2, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0202 : BasePool := (.node gPool2p42_pool42_part_0200
    gPool2p42_pool42_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0203 : BasePool := (.node gPool2p42_pool42_part_0199
    gPool2p42_pool42_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0204 : BasePool := (.node gPool2p42_pool42_part_0196
    gPool2p42_pool42_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0205 : BasePool := (.leaf ⟨((4505, 1972, 3196), (340,
    -5185,
    2720), (3740, -1904, -4097)), 4, 5, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0206 : BasePool := (.leaf ⟨((1855, -4940, -2560), (4660,
    -95, 3560), (-3040, -3160, 3895)), 2, 0, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0207 : BasePool := (.node gPool2p42_pool42_part_0205
    gPool2p42_pool42_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0208 : BasePool := (.leaf ⟨((1855, -2560, -4940), (-3040,
    3895, -3160), (4660, 3560, -95)), 3, 0, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0209 : BasePool := (.leaf ⟨((-985, -4340, 3820), (-3580,
    -2585, -3860), (4540, -2980, -2215)), 4, 0, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0210 : BasePool := (.node gPool2p42_pool42_part_0208
    gPool2p42_pool42_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0211 : BasePool := (.node gPool2p42_pool42_part_0207
    gPool2p42_pool42_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0212 : BasePool := (.leaf ⟨((-4865, -3040, 1220), (320,
    -2615, -5240), (3260, -4280, 2335)), 4, 0, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0213 : BasePool := (.leaf ⟨((-4865, 1220, -3040), (3260,
    2335, -4280), (320, -5240, -2615)), 4, 0, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0214 : BasePool := (.node gPool2p42_pool42_part_0212
    gPool2p42_pool42_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0215 : BasePool := (.leaf ⟨((-1025, 5500, 1760), (4708,
    1831, -2980), (-3344, 892, -4735)), 2, 4, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0216 : BasePool := (.leaf ⟨((-1025, -1892, 5456), (-5500,
    -1369, -1508), (1760, -5380, -1535)), 2, 6, 12,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0217 : BasePool := (.node gPool2p42_pool42_part_0215
    gPool2p42_pool42_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0218 : BasePool := (.node gPool2p42_pool42_part_0214
    gPool2p42_pool42_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0219 : BasePool := (.node gPool2p42_pool42_part_0211
    gPool2p42_pool42_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0220 : BasePool := (.node gPool2p42_pool42_part_0204
    gPool2p42_pool42_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0221 : BasePool := (.leaf ⟨((-1025, 1760, 5500), (-3344,
    -4735, 892), (4708,
    -2980, 1831)), 3, 3, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0222 : BasePool := (.leaf ⟨((4279, -2320, -3272), (-3728,
    -535, -4496), (1480, 5360,
    -1865)), 3, 3, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0223 : BasePool := (.node gPool2p42_pool42_part_0221
    gPool2p42_pool42_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0224 : BasePool := (.leaf ⟨((-3937, -3740, -2216), (2140,
    935, -5380), (3784,
    -4420, 737)), 4, 2, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0225 : BasePool := (.leaf ⟨((2239, -4480, -3052), (3248,
    -1535, 4636), (-4340, -3460,
    1895)), 4, 3, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0226 : BasePool := (.node gPool2p42_pool42_part_0224
    gPool2p42_pool42_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0227 : BasePool := (.node gPool2p42_pool42_part_0223
    gPool2p42_pool42_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0228 : BasePool := (.leaf ⟨((2881, -3820, 3392), (5108,
    2215, -1844), (-80,
    3860, 4415)), 4, 3, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0229 : BasePool := (.leaf ⟨((2881, 3392, -3820), (80,
    -4415,
    -3860), (-5108, 1844,
    -2215)), 4, 4, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0230 : BasePool := (.node gPool2p42_pool42_part_0228
    gPool2p42_pool42_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0231 : BasePool := (.leaf ⟨((5185, 2720, -340), (-80,
    -577,
    -5836), (-2740, 5164,
    -473)), 4, 5, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0232 : BasePool := (.leaf ⟨((-3315, -4590, 1530), (-2754,
    3315, 3978), (-3978, 1530,
    -4029)), 0, 2, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0233 : BasePool := (.node gPool2p42_pool42_part_0231
    gPool2p42_pool42_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0234 : BasePool := (.node gPool2p42_pool42_part_0230
    gPool2p42_pool42_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0235 : BasePool := (.node gPool2p42_pool42_part_0227
    gPool2p42_pool42_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0236 : BasePool := (.leaf ⟨((-5267, -506, -2530), (-2530,
    -115,
    5290), (-506, 5842, -115)), 2, 1, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0237 : BasePool := (.leaf ⟨((-5805, 210, -810), (810,
    2835,
    -5070),
    (210, -5130, -2835)), 0, 0, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0238 : BasePool := (.node gPool2p42_pool42_part_0236
    gPool2p42_pool42_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0239 : BasePool := (.leaf ⟨((-2835, 210, 5130), (-810,
    -5805, -210),
    (5070, -810, 2835)), 0, 0, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0240 : BasePool := (.leaf ⟨((-1825, -4760, 2900), (-5240,
    425, -2600), (1900,
    -3400, -4385)), 3, 0, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0241 : BasePool := (.node gPool2p42_pool42_part_0239
    gPool2p42_pool42_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0242 : BasePool := (.node gPool2p42_pool42_part_0238
    gPool2p42_pool42_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0243 : BasePool := (.leaf ⟨((2637, 5166, 870), (4770,
    -1965,
    -2790),
    (-2166, 1962, -5085)), 0, 1, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0244 : BasePool := (.leaf ⟨((-4557, -3690, -126), (1926,
    -2205, -5082),
    (3150, -3990, 2925)), 0, 2, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0245 : BasePool := (.node gPool2p42_pool42_part_0243
    gPool2p42_pool42_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0246 : BasePool := (.leaf ⟨((1395, 5610, 990), (5082,
    -765,
    -2826),
    (-2574, 1530, -5043)), 0, 3, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0247 : BasePool := (.leaf ⟨((4797, 3330, -546), (-2754,
    3315, -3978), (-1950,
    3510, 4275)), 0, 3, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0248 : BasePool := (.node gPool2p42_pool42_part_0246
    gPool2p42_pool42_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0249 : BasePool := (.node gPool2p42_pool42_part_0245
    gPool2p42_pool42_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0250 : BasePool := (.node gPool2p42_pool42_part_0242
    gPool2p42_pool42_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0251 : BasePool := (.node gPool2p42_pool42_part_0235
    gPool2p42_pool42_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0252 : BasePool := (.node gPool2p42_pool42_part_0220
    gPool2p42_pool42_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0253 : BasePool := (.node gPool2p42_pool42_part_0189
    gPool2p42_pool42_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0254 : BasePool := (.node gPool2p42_pool42_part_0126
    gPool2p42_pool42_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0255 : BasePool := (.leaf ⟨((1251, -18, -5730), (4482,
    -3651, 990), (-3570, -4590, -765)), 0, 4, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0256 : BasePool := (.leaf ⟨((-535,
    -4720, -3440), (-3568, 2999, -3560), (4624, 1768, -3145)), 2, 4, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0257 : BasePool := (.node gPool2p42_pool42_part_0255
    gPool2p42_pool42_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0258 : BasePool := (.leaf ⟨((5215, -2420, 1160), (-2612,
    -5159, 980), (616, -1388, -5665)), 2, 4, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0259 : BasePool := (.leaf ⟨((191, 3040, 5012), (5488,
    -1855,
    916), (2060, 4660, -2905)), 3, 3, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0260 : BasePool := (.node gPool2p42_pool42_part_0258
    gPool2p42_pool42_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0261 : BasePool := (.node gPool2p42_pool42_part_0257
    gPool2p42_pool42_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0262 : BasePool := (.leaf ⟨((-535, -3440, -4720), (-4624,
    3145, -1768), (3568, 3560, -2999)), 3, 3, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0263 : BasePool := (.leaf ⟨((5215, 1160, -2420), (616,
    -5665, -1388), (-2612, 980, -5159)), 3, 3, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0264 : BasePool := (.node gPool2p42_pool42_part_0262
    gPool2p42_pool42_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0265 : BasePool := (.leaf ⟨((-1753, -5420, -1396), (2060,
    -1985, 5120), (-5204, 1040, 2497)), 3, 3, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0266 : BasePool := (.leaf ⟨((991, 5588, -1480), (5780,
    -935,
    340), (88, -1516, -5665)), 4, 1, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0267 : BasePool := (.node gPool2p42_pool42_part_0265
    gPool2p42_pool42_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0268 : BasePool := (.node gPool2p42_pool42_part_0264
    gPool2p42_pool42_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0269 : BasePool := (.node gPool2p42_pool42_part_0261
    gPool2p42_pool42_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0270 : BasePool := (.leaf ⟨((991, -1480, 5588), (88,
    -5665,
    -1516), (5780, 340, -935)), 4, 2, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0271 : BasePool := (.leaf ⟨((799, 4760, 3332), (2632,
    -3295,
    4076), (5180, 940, -2585)), 4, 2, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0272 : BasePool := (.node gPool2p42_pool42_part_0270
    gPool2p42_pool42_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0273 : BasePool := (.leaf ⟨((-3383, 544, 4760), (-2720,
    -5015, -1360), (3944, -2992, 3145)), 2, 4, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0274 : BasePool := (.leaf ⟨((5785, -220, -940), (940,
    2585,
    5180), (220, -5260, 2585)), 4, 0, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0275 : BasePool := (.node gPool2p42_pool42_part_0273
    gPool2p42_pool42_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0276 : BasePool := (.node gPool2p42_pool42_part_0272
    gPool2p42_pool42_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0277 : BasePool := (.leaf ⟨((935, -4420, -3740), (3740,
    -2431, 3808), (-4420, -2992, 2431)), 2, 6, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0278 : BasePool := (.leaf ⟨((425, 4760, 3400), (5240,
    -1825,
    1900), (2600, 2900, -4385)), 2, 0, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0279 : BasePool := (.node gPool2p42_pool42_part_0277
    gPool2p42_pool42_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0280 : BasePool := (.leaf ⟨((4415, 3040, -2380), (-2720,
    5015, 1360), (2740, 80, 5185)), 3, 0, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0281 : BasePool := (.leaf ⟨((-2663,
    -3916, -3460), (-4084, -863, 4120), (-3260, 4280, -2335)), 4, 4, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0282 : BasePool := (.node gPool2p42_pool42_part_0280
    gPool2p42_pool42_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0283 : BasePool := (.node gPool2p42_pool42_part_0279
    gPool2p42_pool42_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0284 : BasePool := (.node gPool2p42_pool42_part_0276
    gPool2p42_pool42_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0285 : BasePool := (.node gPool2p42_pool42_part_0269
    gPool2p42_pool42_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0286 : BasePool := (.leaf ⟨((4825, 2516, -2188), (-2740,
    5185, -80), (1900, 1088, 5441)), 4, 6, 3,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0287 : BasePool := (.leaf ⟨((-2615, 320, -5240), (-5248,
    -311, 2600), (-136, 5848, 425)), 3, 4, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0288 : BasePool := (.node gPool2p42_pool42_part_0286
    gPool2p42_pool42_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0289 : BasePool := (.leaf ⟨((3425, -3428, -3304), (100,
    4121, -4172), (4760, 2380, 2465)), 3, 5, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0290 : BasePool := (.leaf ⟨((65, -5420, 2240), (2380,
    -2023,
    -4964), (5360, 964, 2177)), 3, 5, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0291 : BasePool := (.node gPool2p42_pool42_part_0289
    gPool2p42_pool42_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0292 : BasePool := (.node gPool2p42_pool42_part_0288
    gPool2p42_pool42_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0293 : BasePool := (.leaf ⟨((833, 5644, 1360), (-5780,
    935,
    -340), (-544, -1292, 5695)), 4, 1, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0294 : BasePool := (.leaf ⟨((2839, 2720, 4352), (-2720,
    5015, -1360), (-4352, -1360, 3689)), 4, 2, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0295 : BasePool := (.node gPool2p42_pool42_part_0293
    gPool2p42_pool42_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0296 : BasePool := (.leaf ⟨((5085, -870, -2790), (270,
    5715,
    -1290), (2910, 990, 4995)), 0, 0, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0297 : BasePool := (.leaf ⟨((-2945, -4060, -3040),
    (-1060,
    -2945, 4960), (-4960, 3040, 745)), 4, 0, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0298 : BasePool := (.node gPool2p42_pool42_part_0296
    gPool2p42_pool42_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0299 : BasePool := (.node gPool2p42_pool42_part_0295
    gPool2p42_pool42_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0300 : BasePool := (.node gPool2p42_pool42_part_0292
    gPool2p42_pool42_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0301 : BasePool := (.leaf ⟨((865, -1720, 5540), (-3560,
    4265, 1880), (-4580, -3640, -415)),
    4, 0, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0302 : BasePool := (.leaf ⟨((1965, 5310, 1530), (-2790,
    2355, -4590), (-4770, 810, 3315)), 0, 0, 4,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0303 : BasePool := (.node gPool2p42_pool42_part_0301
    gPool2p42_pool42_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0304 : BasePool := (.leaf ⟨((1341, 3138, 4770), (-4638,
    -2259, 2790), (3330, -4410, 1965)), 0, 1, 5,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0305 : BasePool := (.leaf ⟨((1251, 18, 5730), (-4482,
    -3651,
    990), (3570, -4590, -765)), 0, 1, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0306 : BasePool := (.node gPool2p42_pool42_part_0304
    gPool2p42_pool42_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0307 : BasePool := (.node gPool2p42_pool42_part_0303
    gPool2p42_pool42_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0308 : BasePool := (.leaf ⟨((-5325, 2250, 990), (1206,
    333,
    5730), (2142, 5406, -765)), 0, 1, 16,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0309 : BasePool := (.leaf ⟨((1341, 4770, 3138), (-3330,
    -1965, 4410), (4638, -2790, 2259)), 0, 2, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0310 : BasePool := (.node gPool2p42_pool42_part_0308
    gPool2p42_pool42_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0311 : BasePool := (.leaf ⟨((243, -630, -5826), (-5526,
    -1965, -18), (-1950, 5490, -675)), 0, 2, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0312 : BasePool := (.leaf ⟨((385, -5840, 380), (4720,
    535,
    3440), (-3460, 80, 4735)), 2, 0, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0313 : BasePool := (.node gPool2p42_pool42_part_0311
    gPool2p42_pool42_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0314 : BasePool := (.node gPool2p42_pool42_part_0310
    gPool2p42_pool42_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0315 : BasePool := (.node gPool2p42_pool42_part_0307
    gPool2p42_pool42_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0316 : BasePool := (.node gPool2p42_pool42_part_0300
    gPool2p42_pool42_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0317 : BasePool := (.node gPool2p42_pool42_part_0285
    gPool2p42_pool42_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0318 : BasePool := (.leaf ⟨((-5375, 700, 2240), (-700,
    4865,
    -3200), (-2240, -3200,
    -4375)), 2, 0, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0319 : BasePool := (.leaf ⟨((-3175, -4100, -2740),
    (-3700,
    4135, -1900), (3260, 700,
    -4825)), 3, 0, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0320 : BasePool := (.node gPool2p42_pool42_part_0318
    gPool2p42_pool42_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0321 : BasePool := (.leaf ⟨((-95, -3160, -4940), (-3560,
    -3895, 2560), (-4660,
    3040, -1855)), 3, 0, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0322 : BasePool := (.leaf ⟨((5225, -2000, 1760), (-2000,
    -385, 5500), (-1760, -5500,
    -1025)), 3, 0, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0323 : BasePool := (.node gPool2p42_pool42_part_0321
    gPool2p42_pool42_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0324 : BasePool := (.node gPool2p42_pool42_part_0320
    gPool2p42_pool42_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0325 : BasePool := (.leaf ⟨((4825, -1900, -2740), (700,
    -4135, 4100),
    (-3260, -3700, -3175)), 4, 0, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0326 : BasePool := (.leaf ⟨((4865, -320, -3260), (-3040,
    -2615, -4280),
    (-1220, 5240, -2335)), 4, 0, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0327 : BasePool := (.node gPool2p42_pool42_part_0325
    gPool2p42_pool42_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0328 : BasePool := (.leaf ⟨((675, -1950, 5490), (-5826,
    -243, 630),
    (18, -5526, -1965)), 0, 1, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0329 : BasePool := (.leaf ⟨((5283, -870, -2394), (-1194,
    -5715, -558), (-2250,
    990, -5325)), 0, 3, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0330 : BasePool := (.node gPool2p42_pool42_part_0328
    gPool2p42_pool42_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0331 : BasePool := (.node gPool2p42_pool42_part_0327
    gPool2p42_pool42_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0332 : BasePool := (.node gPool2p42_pool42_part_0324
    gPool2p42_pool42_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0333 : BasePool := (.leaf ⟨((5719, 1192, -520), (-1240,
    5705,
    -560), (392, 656, 5815)), 2, 1, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0334 : BasePool := (.leaf ⟨((-3425, -4700, -760), (3868,
    -2201, -3820),
    (2776, -2732, 4385)), 2, 1, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0335 : BasePool := (.node gPool2p42_pool42_part_0333
    gPool2p42_pool42_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0336 : BasePool := (.leaf ⟨((5735, 980, -740), (1132,
    -2849,
    5000),
    (476, -5032, -2975)), 2, 1, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0337 : BasePool := (.leaf ⟨((-4511, 3748, -40), (-3740,
    -4505, -340), (-248,
    -236, 5855)), 2, 4, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0338 : BasePool := (.node gPool2p42_pool42_part_0336
    gPool2p42_pool42_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0339 : BasePool := (.node gPool2p42_pool42_part_0335
    gPool2p42_pool42_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0340 : BasePool := (.leaf ⟨((-2719, -3740, 3608), (1892,
    -4505,
    -3244), (4840, -340, 3295)), 3, 2, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0341 : BasePool := (.leaf ⟨((-1055, -4840, -3140),
    (-2104,
    3295,
    -4372), (5372, 340, -2329)), 3, 2, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0342 : BasePool := (.node gPool2p42_pool42_part_0340
    gPool2p42_pool42_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0343 : BasePool := (.leaf ⟨((5719, -520, 1192), (392,
    5815,
    656), (-1240, -560, 5705)), 3, 2, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0344 : BasePool := (.leaf ⟨((-1631, -5560, -908), (392,
    -1055, 5756),
    (-5620, 1540, 665)), 3, 2, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0345 : BasePool := (.node gPool2p42_pool42_part_0343
    gPool2p42_pool42_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0346 : BasePool := (.node gPool2p42_pool42_part_0342
    gPool2p42_pool42_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0347 : BasePool := (.node gPool2p42_pool42_part_0339
    gPool2p42_pool42_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0348 : BasePool := (.node gPool2p42_pool42_part_0332
    gPool2p42_pool42_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0349 : BasePool := (.leaf ⟨((-5225, 1760,
    -2000), (-544, -5015, -2992), (-2608, -2480, 4631)), 3, 2, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0350 : BasePool := (.leaf ⟨((3745, 4340,
    1240), (-3596, 1895, 4228), (2728, -3460, 3871)), 3, 3, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0351 : BasePool := (.node gPool2p42_pool42_part_0349
    gPool2p42_pool42_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0352 : BasePool := (.leaf ⟨((-3175,
    -3260, 3700), (-1636, -3455, -4448), (4652, -3440, 961)), 4, 2, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0353 : BasePool := (.leaf ⟨((289, -340,
    -5848), (-5548, -1895, -164), (-1880, 5540, -415)), 4, 2, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0354 : BasePool := (.node gPool2p42_pool42_part_0352
    gPool2p42_pool42_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0355 : BasePool := (.node gPool2p42_pool42_part_0351
    gPool2p42_pool42_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0356 : BasePool := (.leaf ⟨((-863, 4760, -3316), (3080,
    -2465, -4340), (-4916, -2380, -2137)), 4, 3, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0357 : BasePool := (.leaf ⟨((-2729, 4760, 2072), (2072,
    3145, -4496), (-4760, -1360, -3145)), 4, 3, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0358 : BasePool := (.node gPool2p42_pool42_part_0356
    gPool2p42_pool42_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0359 : BasePool := (.leaf ⟨((-3689, -1360, 4352), (-848,
    5705, 1064), (-4480, 40, -3785)), 4, 3, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0360 : BasePool := (.leaf ⟨((-863, -3316, 4760), (4916,
    2137, 2380), (-3080, 4340, 2465)), 4, 4, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0361 : BasePool := (.node gPool2p42_pool42_part_0359
    gPool2p42_pool42_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0362 : BasePool := (.node gPool2p42_pool42_part_0358
    gPool2p42_pool42_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0363 : BasePool := (.node gPool2p42_pool42_part_0355
    gPool2p42_pool42_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0364 : BasePool := (.leaf ⟨((-3689, 4352, -1360), (4480,
    3785, -40), (848, -1064, -5705)), 4, 4, 8,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0365 : BasePool := (.leaf ⟨((-985, 3580, 4540), (-452,
    -4639, 3560), (5764, 248, 1055)), 4, 4, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0366 : BasePool := (.node gPool2p42_pool42_part_0364
    gPool2p42_pool42_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0367 : BasePool := (.leaf ⟨((-1207, 4624, 3400), (1360,
    -3145, 4760), (5576, 1768, -425)), 4, 1, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0368 : BasePool := (.leaf ⟨((-1207, 3400, 4624), (5576,
    -425, 1768), (1360, 4760, -3145)), 4, 2, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0369 : BasePool := (.node gPool2p42_pool42_part_0367
    gPool2p42_pool42_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0370 : BasePool := (.node gPool2p42_pool42_part_0366
    gPool2p42_pool42_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0371 : BasePool := (.leaf ⟨((2585, -2980, -4340), (3860,
    -2215, 3820), (-3580, -4540, 985)), 2, 0, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0372 : BasePool := (.leaf ⟨((2585, -4340, -2980), (-3580,
    985, -4540), (3860, 3820, -2215)), 3, 0, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0373 : BasePool := (.node gPool2p42_pool42_part_0371
    gPool2p42_pool42_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0374 : BasePool := (.leaf ⟨((439, 752, -5800), (-80,
    -5815,
    -760), (-5848, 136, -425)), 4, 1, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0375 : BasePool := (.leaf ⟨((-703, 5296, -2420), (704,
    2497,
    5260), (5780, 340, -935)), 4, 1, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0376 : BasePool := (.node gPool2p42_pool42_part_0374
    gPool2p42_pool42_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0377 : BasePool := (.node gPool2p42_pool42_part_0373
    gPool2p42_pool42_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0378 : BasePool := (.node gPool2p42_pool42_part_0370
    gPool2p42_pool42_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0379 : BasePool := (.node gPool2p42_pool42_part_0363
    gPool2p42_pool42_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0380 : BasePool := (.node gPool2p42_pool42_part_0348
    gPool2p42_pool42_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0381 : BasePool := (.node gPool2p42_pool42_part_0317
    gPool2p42_pool42_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0382 : BasePool := (.leaf ⟨((439, -5800, 752), (-5848,
    -425,
    136), (-80, -760,
    -5815)), 4, 2, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0383 : BasePool := (.leaf ⟨((-45, 2490, -5310), (5514,
    1827,
    810), (1998, -4986, -2355)),
    0, 1, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0384 : BasePool := (.node gPool2p42_pool42_part_0382
    gPool2p42_pool42_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0385 : BasePool := (.leaf ⟨((3267, 3906, 2910), (4050,
    -4125, 990), (2706, 1458, -4995)),
    0, 1, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0386 : BasePool := (.leaf ⟨((1055, 4760, -3260), (5768,
    -799, 700), (124, -3332, -4825)), 2, 4, 3,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0387 : BasePool := (.node gPool2p42_pool42_part_0385
    gPool2p42_pool42_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0388 : BasePool := (.node gPool2p42_pool42_part_0384
    gPool2p42_pool42_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0389 : BasePool := (.leaf ⟨((2663, 2516, -4580), (-2284,
    -4063, -3560), (-4700, 3400, -865)),
    2, 4, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0390 : BasePool := (.leaf ⟨((1865, 80, 5560), (2032,
    5449,
    -760), (-5176, 2168, 1705)), 2, 4, 11,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0391 : BasePool := (.node gPool2p42_pool42_part_0389
    gPool2p42_pool42_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0392 : BasePool := (.leaf ⟨((3267, 2910, 3906), (2706,
    -4995, 1458), (4050, 990, -4125)), 0, 2, 11,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0393 : BasePool := (.leaf ⟨((2135, 1240, -5320), (-5416,
    1225, -1888), (712, 5600, 1591)), 3, 2, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0394 : BasePool := (.node gPool2p42_pool42_part_0392
    gPool2p42_pool42_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0395 : BasePool := (.node gPool2p42_pool42_part_0391
    gPool2p42_pool42_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0396 : BasePool := (.node gPool2p42_pool42_part_0388
    gPool2p42_pool42_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0397 : BasePool := (.leaf ⟨((2663, -4580, 2516), (4700,
    865,
    -3400), (2284, 3560, 4063)), 3,
    3, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0398 : BasePool := (.leaf ⟨((-5267, -2530, 506), (506,
    115,
    5842), (-2530, 5290, 115)), 4, 3, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0399 : BasePool := (.node gPool2p42_pool42_part_0397
    gPool2p42_pool42_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0400 : BasePool := (.leaf ⟨((-2835, -210, -5130), (810,
    -5805, -210), (-5070, -810, 2835)), 0, 0, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0401 : BasePool := (.leaf ⟨((-4735, 3440, -380), (80,
    -535,
    -5840), (-3460, -4720, 385)), 2, 0, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0402 : BasePool := (.node gPool2p42_pool42_part_0400
    gPool2p42_pool42_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0403 : BasePool := (.node gPool2p42_pool42_part_0399
    gPool2p42_pool42_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0404 : BasePool := (.leaf ⟨((-5085, -1710, -2370),
    (-2718,
    4515, 2574), (1074, 3330, -4707)), 0, 3, 7,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0405 : BasePool := (.leaf ⟨((243, 630, 5826), (5526,
    -1965,
    -18), (1950, 5490, -675)), 0, 3, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0406 : BasePool := (.node gPool2p42_pool42_part_0404
    gPool2p42_pool42_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0407 : BasePool := (.leaf ⟨((-1155, -1710, 5490), (5742,
    -45, 1194), (-306, 5610, 1683)), 0, 3, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0408 : BasePool := (.leaf ⟨((-4125, 2646, 3222), (-2250,
    2403, -4854), (-3510, -4650, -675)), 0, 6, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0409 : BasePool := (.node gPool2p42_pool42_part_0407
    gPool2p42_pool42_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0410 : BasePool := (.node gPool2p42_pool42_part_0406
    gPool2p42_pool42_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0411 : BasePool := (.node gPool2p42_pool42_part_0403
    gPool2p42_pool42_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0412 : BasePool := (.node gPool2p42_pool42_part_0396
    gPool2p42_pool42_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0413 : BasePool := (.leaf ⟨((2835, 5070, -810), (2910,
    -2349, -4518), (-4230, 1782, -3651)),
    0, 6, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0414 : BasePool := (.leaf ⟨((425, 4760, 3400), (-4184,
    -2135, 3512), (4088, -2680, 3241)), 2, 3, 7,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0415 : BasePool := (.node gPool2p42_pool42_part_0413
    gPool2p42_pool42_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0416 : BasePool := (.leaf ⟨((2975, 4760, -1700), (-3176,
    3295, 3668), (3932, -940, 4249)), 2, 3, 13,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0417 : BasePool := (.leaf ⟨((-4865, -1360, 2980), (3200,
    -833, 4844), (-700, 5644, 1433)), 3, 6, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0418 : BasePool := (.node gPool2p42_pool42_part_0416
    gPool2p42_pool42_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0419 : BasePool := (.node gPool2p42_pool42_part_0415
    gPool2p42_pool42_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0420 : BasePool := (.leaf ⟨((4265, 3640, -1720), (-1720,
    3913, 4016), (3640, -2416, 3913)), 3, 6,
    13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0421 : BasePool := (.leaf ⟨((-665, -4060, 4180), (2140,
    3743, 3976), (-5420, 1976, 1057)), 3, 6, 15,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0422 : BasePool := (.node gPool2p42_pool42_part_0420
    gPool2p42_pool42_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0423 : BasePool := (.leaf ⟨((415, -1480, 5660), (-4792,
    3169, 1180), (-3356, -4708, -985)), 4, 1, 5,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0424 : BasePool := (.leaf ⟨((2975, -4760, -1700), (-4664,
    -1825, -3052), (1948, 2900, -4711)), 4, 2, 11,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0425 : BasePool := (.node gPool2p42_pool42_part_0423
    gPool2p42_pool42_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0426 : BasePool := (.node gPool2p42_pool42_part_0422
    gPool2p42_pool42_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0427 : BasePool := (.node gPool2p42_pool42_part_0419
    gPool2p42_pool42_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0428 : BasePool := (.leaf ⟨((-5785, 940, 220), (884,
    5695,
    -1088), (-388, -1040,
    -5759)), 4, 2, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0429 : BasePool := (.leaf ⟨((-2201, 4700, 2732), (3868,
    3425, -2776), (-3820, 760,
    -4385)), 4, 2, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0430 : BasePool := (.node gPool2p42_pool42_part_0428
    gPool2p42_pool42_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0431 : BasePool := (.leaf ⟨((-3425, -3868, -2776),
    (-4700,
    2201, 2732), (-760,
    3820, -4385)), 4, 6, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0432 : BasePool := (.leaf ⟨((-5695, -884, -1088), (-940,
    5785, 220), (1040, 388,
    -5759)), 4, 6, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0433 : BasePool := (.node gPool2p42_pool42_part_0431
    gPool2p42_pool42_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0434 : BasePool := (.node gPool2p42_pool42_part_0430
    gPool2p42_pool42_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0435 : BasePool := (.leaf ⟨((-1535, 1820, 5360), (5660,
    415,
    1480), (80,
    5560, -1865)), 4, 0, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0436 : BasePool := (.leaf ⟨((-4505, 340, 3740), (3460,
    -1895, 4340), (1460, 5540,
    1255)), 2, 0, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0437 : BasePool := (.node gPool2p42_pool42_part_0435
    gPool2p42_pool42_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0438 : BasePool := (.leaf ⟨((-985, 4540, -3580), (3820,
    -2215, -3860), (-4340,
    -2980, -2585)), 3, 0, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0439 : BasePool := (.leaf ⟨((45, 5310, -2490), (-4734,
    -1437, -3150), (-3462,
    2034, 4275)), 0, 1, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0440 : BasePool := (.node gPool2p42_pool42_part_0438
    gPool2p42_pool42_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0441 : BasePool := (.node gPool2p42_pool42_part_0437
    gPool2p42_pool42_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0442 : BasePool := (.node gPool2p42_pool42_part_0434
    gPool2p42_pool42_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0443 : BasePool := (.node gPool2p42_pool42_part_0427
    gPool2p42_pool42_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0444 : BasePool := (.node gPool2p42_pool42_part_0412
    gPool2p42_pool42_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0445 : BasePool := (.leaf ⟨((4735, 2980,
    1760), (-892, -1831, 5500), (3344, -4708, -1025)), 2, 1, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0446 : BasePool := (.leaf ⟨((1591, 5320, -1888),
    (712, -2135, -5416), (-5600, 1240, -1225)), 2, 3, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0447 : BasePool := (.node gPool2p42_pool42_part_0445
    gPool2p42_pool42_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0448 : BasePool := (.leaf ⟨((2465, 4760, 2380),
    (-3304, 3425, -3428), (-4172, 100, 4121)), 2, 3, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0449 : BasePool := (.leaf ⟨((865, 3560, -4580), (-5464,
    -1055, -1852), (-1948, 4540, 3161)), 3, 2, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0450 : BasePool := (.node gPool2p42_pool42_part_0448
    gPool2p42_pool42_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0451 : BasePool := (.node gPool2p42_pool42_part_0447
    gPool2p42_pool42_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0452 : BasePool := (.leaf ⟨((95, 5644, -1592),
    (-4940, 935, 3020), (3160, 1292, 4769)), 4, 6, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0453 : BasePool := (.leaf ⟨((1485, 5670, -210), (-1386,
    573, 5670), (5502, -1386, 1485)), 0, 4, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0454 : BasePool := (.node gPool2p42_pool42_part_0452
    gPool2p42_pool42_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0455 : BasePool := (.leaf ⟨((985, 5780, -140), (-4340,
    833, 3856), (3820, -544, 4417)), 3, 6, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0456 : BasePool := (.leaf ⟨((415, -1480, -5660), (-1880,
    -5407,
    1276), (-5540, 1724, -857)), 3, 6, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0457 : BasePool := (.node gPool2p42_pool42_part_0455
    gPool2p42_pool42_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0458 : BasePool := (.node gPool2p42_pool42_part_0454
    gPool2p42_pool42_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0459 : BasePool := (.node gPool2p42_pool42_part_0451
    gPool2p42_pool42_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0460 : BasePool := (.leaf ⟨((1705, 4904,
    2728), (-2840, -1705, 4840), (4840, -2728, 1879)), 3, 6, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0461 : BasePool := (.leaf ⟨((2135, 5320, 1240),
    (4760, -2465, 2380), (2680, 140, -5215)), 4, 0, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0462 : BasePool := (.node gPool2p42_pool42_part_0460
    gPool2p42_pool42_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0463 : BasePool := (.leaf ⟨((1255, -5540, 1460),
    (5596, 865, -1528), (1228, 1720, 5471)), 2, 3, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0464 : BasePool := (.leaf ⟨((115, -5842, -506), (-5290,
    115, -2530), (2530, 506, -5267)), 3, 5, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0465 : BasePool := (.node gPool2p42_pool42_part_0463
    gPool2p42_pool42_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0466 : BasePool := (.node gPool2p42_pool42_part_0462
    gPool2p42_pool42_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0467 : BasePool := (.leaf ⟨((-5695, -544, -1292),
    (1360, -833, -5644), (340, -5780, 935)), 2, 5, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0468 : BasePool := (.leaf ⟨((-1207, 5576, 1360), (-3400,
    425, -4760), (-4624, -1768, 3145)), 2, 4, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0469 : BasePool := (.node gPool2p42_pool42_part_0467
    gPool2p42_pool42_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0470 : BasePool := (.leaf ⟨((2835, -5070, -810),
    (-5130, -2835, -210), (-210, 810, -5805)), 0, 0, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0471 : BasePool := (.leaf ⟨((935, 4420, -3740), (-3740,
    -2431, -3808), (-4420, 2992, 2431)), 4, 5, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0472 : BasePool := (.node gPool2p42_pool42_part_0470
    gPool2p42_pool42_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0473 : BasePool := (.node gPool2p42_pool42_part_0469
    gPool2p42_pool42_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0474 : BasePool := (.node gPool2p42_pool42_part_0466
    gPool2p42_pool42_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0475 : BasePool := (.node gPool2p42_pool42_part_0459
    gPool2p42_pool42_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0476 : BasePool := (.leaf ⟨((-1155, 5490, 1710), (-5598,
    -675, -1614), (-1314, -1950, 5373)), 0, 2, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0477 : BasePool := (.leaf ⟨((1965, -4770, -2790), (-5166,
    -2637, 870), (-1962, 2166, -5085)), 0, 4, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0478 : BasePool := (.node gPool2p42_pool42_part_0476
    gPool2p42_pool42_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0479 : BasePool := (.leaf ⟨((5185, 1360, -2380), (2320,
    535,
    5360), (1460, -5680, -65)), 2, 0, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0480 : BasePool := (.leaf ⟨((-95, 3160, 4940), (3560,
    -3895,
    2560), (4660, 3040, -1855)), 2, 0, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0481 : BasePool := (.node gPool2p42_pool42_part_0479
    gPool2p42_pool42_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0482 : BasePool := (.node gPool2p42_pool42_part_0478
    gPool2p42_pool42_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0483 : BasePool := (.leaf ⟨((1869, -4158, 3690), (-2142,
    -4131, -3570), (5130, -210, -2835)), 0, 1, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0484 : BasePool := (.leaf ⟨((-1965, 5526, 18), (630, 243,
    -5826), (-5490, -1950, -675)), 0, 5, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0485 : BasePool := (.node gPool2p42_pool42_part_0483
    gPool2p42_pool42_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0486 : BasePool := (.leaf ⟨((-1965, -5166, 1962), (-4770,
    2637, 2166), (-2790, -870, -5085)), 0, 5, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0487 : BasePool := (.leaf ⟨((2835, -810, 5070), (4230,
    3651,
    -1782), (-2910, 4518, 2349)), 0, 5, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0488 : BasePool := (.node gPool2p42_pool42_part_0486
    gPool2p42_pool42_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0489 : BasePool := (.node gPool2p42_pool42_part_0485
    gPool2p42_pool42_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0490 : BasePool := (.node gPool2p42_pool42_part_0482
    gPool2p42_pool42_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0491 : BasePool := (.leaf ⟨((5407, -1724, -1480), (-1276,
    857, -5660), (1880, 5540, 415)), 2, 1,
    10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0492 : BasePool := (.leaf ⟨((-4865, 2980, -1360), (-700,
    1433, 5644), (3200, 4844, -833)), 2, 5, 4,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0493 : BasePool := (.node gPool2p42_pool42_part_0491
    gPool2p42_pool42_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0494 : BasePool := (.leaf ⟨((4265, -1720, 3640), (3640,
    3913, -2416), (-1720, 4016, 3913)), 2, 5,
    10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0495 : BasePool := (.leaf ⟨((-665, 4180, -4060), (-5420,
    1057, 1976), (2140, 3976, 3743)), 2, 5, 12,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0496 : BasePool := (.node gPool2p42_pool42_part_0494
    gPool2p42_pool42_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0497 : BasePool := (.node gPool2p42_pool42_part_0493
    gPool2p42_pool42_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0498 : BasePool := (.leaf ⟨((5215, -2612, -616), (2420,
    5159, -1388), (1160, 980, 5665)), 2,
    5, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0499 : BasePool := (.leaf ⟨((5527, -1936, -320), (1136,
    2377, 5240), (-1600, -5000, 2615)), 3, 4, 11,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0500 : BasePool := (.node gPool2p42_pool42_part_0498
    gPool2p42_pool42_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0501 : BasePool := (.leaf ⟨((2615, -4280, 3040), (-2888,
    -4009, -3160), (4384, -88, -3895)), 4, 1, 9,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0502 : BasePool := (.leaf ⟨((5375, 700, -2240), (-1372,
    5479, -1580), (1904, 1972, 5185)), 4, 1, 12,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0503 : BasePool := (.node gPool2p42_pool42_part_0501
    gPool2p42_pool42_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0504 : BasePool := (.node gPool2p42_pool42_part_0500
    gPool2p42_pool42_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0505 : BasePool := (.node gPool2p42_pool42_part_0497
    gPool2p42_pool42_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0506 : BasePool := (.node gPool2p42_pool42_part_0490
    gPool2p42_pool42_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0507 : BasePool := (.node gPool2p42_pool42_part_0475
    gPool2p42_pool42_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0508 : BasePool := (.node gPool2p42_pool42_part_0444
    gPool2p42_pool42_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0509 : BasePool := (.node gPool2p42_pool42_part_0381
    gPool2p42_pool42_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42_part_0510 : BasePool := (.node gPool2p42_pool42_part_0254
    gPool2p42_pool42_part_0509)

/-- Generated certificate root. -/
noncomputable def pool42 : BasePool := gPool2p42_pool42_part_0510

theorem pool42_ok : poolValid 17 23 dirs17 dirs23 pool42 = true := by
  decide +kernel

end Sun273568.Quad.Geo2
