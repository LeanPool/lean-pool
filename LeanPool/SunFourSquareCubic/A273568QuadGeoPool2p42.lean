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
noncomputable abbrev gPool2p42_pool42Part0000 : BasePool := (.leaf ⟨((3935, -2828, -3304), (-2380,
    2329, -4828), (3640, 4580, 415)), 3, 5, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0001 : BasePool := (.leaf ⟨((-5065, -704, -2872), (-2560,
    3895,
    3560), (1480, 4328, -3671)), 3, 5, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0002 : BasePool := (.node gPool2p42_pool42Part0000
    gPool2p42_pool42Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0003 : BasePool := (.leaf ⟨((5815, 656, -392), (-560,
    5705,
    1240), (520, -1192, 5719)), 3, 5, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0004 : BasePool := (.leaf ⟨((-5735, -436, -1148), (140,
    5215, -2680),
    (1220, -2648, -5089)), 3, 5, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0005 : BasePool := (.node gPool2p42_pool42Part0003
    gPool2p42_pool42Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0006 : BasePool := (.node gPool2p42_pool42Part0002
    gPool2p42_pool42Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0007 : BasePool := (.leaf ⟨((3175, -4924, 268), (3260,
    2335,
    4280), (-3700, -2168, 4001)), 3, 5, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0008 : BasePool := (.leaf ⟨((1025, 1276, -5632), (3740,
    -4505, -340),
    (-4400, -3532, -1601)), 3, 5, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0009 : BasePool := (.node gPool2p42_pool42Part0007
    gPool2p42_pool42Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0010 : BasePool := (.leaf ⟨((-3145, 2992, 3944), (3440,
    4681,
    -808), (-3560, 1880, -4265)), 3, 6, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0011 : BasePool := (.leaf ⟨((-4865, -700, -3200), (-2980,
    -1433,
    4844), (-1360, 5644, 833)), 3, 6, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0012 : BasePool := (.node gPool2p42_pool42Part0010
    gPool2p42_pool42Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0013 : BasePool := (.node gPool2p42_pool42Part0009
    gPool2p42_pool42Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0014 : BasePool := (.node gPool2p42_pool42Part0006
    gPool2p42_pool42Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0015 : BasePool := (.leaf ⟨((-2335, 4120,
    -3460), (4280, -863, -3916), (-3260, -4084, -2663)), 3, 6, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0016 : BasePool := (.leaf ⟨((-2905, 916,
    5012), (-4660, 1855, -3040), (-2060, -5488, -191)), 3, 6, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0017 : BasePool := (.node gPool2p42_pool42Part0015
    gPool2p42_pool42Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0018 : BasePool := (.leaf ⟨((-3913,
    2416, 3640), (-4016, -3913, -1720), (1720, -3640, 4265)), 4, 1, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0019 : BasePool := (.leaf ⟨((1705, -5560,
    -760), (-632, 599, -5800), (5576, 1768, -425)), 4, 1, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0020 : BasePool := (.node gPool2p42_pool42Part0018
    gPool2p42_pool42Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0021 : BasePool := (.node gPool2p42_pool42Part0017
    gPool2p42_pool42Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0022 : BasePool := (.leaf ⟨((4097,
    3196, -2720), (2404, -4903, -2140), (-3440, 380, -4735)), 4, 1, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0023 : BasePool := (.leaf ⟨((-4967,
    1244, -2860), (2756, -767, -5120), (-1460, -5680, 65)), 4, 1, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0024 : BasePool := (.node gPool2p42_pool42Part0022
    gPool2p42_pool42Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0025 : BasePool := (.leaf ⟨((-4543, 1876, -3200), (3124,
    -793, -4900), (-2000, -5500, -385)), 4, 1, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0026 : BasePool := (.leaf ⟨((5303, 1360, 2104), (80,
    -5015,
    3040), (2504, -2720, -4553)), 4, 2, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0027 : BasePool := (.node gPool2p42_pool42Part0025
    gPool2p42_pool42Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0028 : BasePool := (.node gPool2p42_pool42Part0024
    gPool2p42_pool42Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0029 : BasePool := (.node gPool2p42_pool42Part0021
    gPool2p42_pool42Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0030 : BasePool := (.node gPool2p42_pool42Part0014
    gPool2p42_pool42Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0031 : BasePool := (.leaf ⟨((-1985, 2060, 5120), (2516,
    -4505, 2788), (4912, 3140, 641)), 4,
    2, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0032 : BasePool := (.leaf ⟨((-3913, 3640, 2416), (-1720,
    -4265, 3640), (4016, 1720, 3913)), 4, 2, 8,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0033 : BasePool := (.node gPool2p42_pool42Part0031
    gPool2p42_pool42Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0034 : BasePool := (.leaf ⟨((-4543, -3200, 1876), (-2000,
    -385, -5500), (3124, -4900, -793)), 4, 2,
    12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0035 : BasePool := (.leaf ⟨((-3383, 4760, -544), (2200,
    2135, 5000), (4256, 2680, -3017)), 4, 2, 13,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0036 : BasePool := (.node gPool2p42_pool42Part0034
    gPool2p42_pool42Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0037 : BasePool := (.node gPool2p42_pool42Part0033
    gPool2p42_pool42Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0038 : BasePool := (.leaf ⟨((4097, -3740, -1904), (4100,
    4135, 700), (896, -1820, 5503)), 4,
    2, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0039 : BasePool := (.leaf ⟨((-4967, -2860, 1244), (-1460,
    65, -5680), (2756, -5120, -767)), 4, 2, 16,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0040 : BasePool := (.node gPool2p42_pool42Part0038
    gPool2p42_pool42Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0041 : BasePool := (.leaf ⟨((-3425, 4760, -100), (4216,
    2975, -2788), (-2212, -1700, -5159)), 4, 3,
    3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0042 : BasePool := (.leaf ⟨((5609, -80, -1712), (-1712,
    -535, -5584), (-80, 5840, -535)), 4, 3, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0043 : BasePool := (.node gPool2p42_pool42Part0041
    gPool2p42_pool42Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0044 : BasePool := (.node gPool2p42_pool42Part0040
    gPool2p42_pool42Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0045 : BasePool := (.node gPool2p42_pool42Part0037
    gPool2p42_pool42Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0046 : BasePool := (.leaf ⟨((4697, 3460, 604), (1820,
    -1535,
    -5360), (-3004, 4480, -2303)),
    4, 3, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0047 : BasePool := (.leaf ⟨((-5089, -1220, -2648), (1148,
    -5735, 436), (-2680, -140, 5215)), 4, 3,
    8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0048 : BasePool := (.node gPool2p42_pool42Part0046
    gPool2p42_pool42Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0049 : BasePool := (.leaf ⟨((5527, 320, -1936), (1600,
    2615,
    5000), (1136, -5240, 2377)), 4, 3,
    15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0050 : BasePool := (.leaf ⟨((4697, 604, 3460), (3004,
    2303,
    -4480), (-1820, 5360, 1535)), 4, 4, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0051 : BasePool := (.node gPool2p42_pool42Part0049
    gPool2p42_pool42Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0052 : BasePool := (.node gPool2p42_pool42Part0048
    gPool2p42_pool42Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0053 : BasePool := (.leaf ⟨((5609, -1712, -80), (80, 535,
    -5840), (1712, 5584, 535)), 4, 4, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0054 : BasePool := (.leaf ⟨((-5089, -2648, -1220), (2680,
    -5215, 140), (-1148, -436, 5735)), 4, 4, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0055 : BasePool := (.node gPool2p42_pool42Part0053
    gPool2p42_pool42Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0056 : BasePool := (.leaf ⟨((3239, 3748, -3140), (4700,
    -3425, 760), (-1348, -2936, -4895)), 4, 4, 13,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0057 : BasePool := (.leaf ⟨((-2905, -2492, 4444), (-3740,
    -2431, -3808), (3460, -4720, -385)), 4, 5, 5,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0058 : BasePool := (.node gPool2p42_pool42Part0056
    gPool2p42_pool42Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0059 : BasePool := (.node gPool2p42_pool42Part0055
    gPool2p42_pool42Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0060 : BasePool := (.node gPool2p42_pool42Part0052
    gPool2p42_pool42Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0061 : BasePool := (.node gPool2p42_pool42Part0045
    gPool2p42_pool42Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0062 : BasePool := (.node gPool2p42_pool42Part0030
    gPool2p42_pool42Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0063 : BasePool := (.leaf ⟨((-5225, -2656, -208), (1760,
    -3785,
    4120), (-2000, 3608, 4169)), 4, 5, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0064 : BasePool := (.leaf ⟨((-4385, 3308, -2056), (1580,
    -1319,
    -5492), (-3560, -4660, 95)), 4, 5, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0065 : BasePool := (.node gPool2p42_pool42Part0063
    gPool2p42_pool42Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0066 : BasePool := (.leaf ⟨((-2905, -524, 5068), (2060,
    5215,
    1720), (-4660, 2632, -2399)), 4, 5, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0067 : BasePool := (.leaf ⟨((4895, 2056, -2492), (-2840,
    4895,
    -1540), (1540, 2492, 5081)), 4, 5, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0068 : BasePool := (.node gPool2p42_pool42Part0066
    gPool2p42_pool42Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0069 : BasePool := (.node gPool2p42_pool42Part0065
    gPool2p42_pool42Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0070 : BasePool := (.leaf ⟨((-2585, -1684, 4988),
    (3860, -4385, 520), (3580, 3512, 3041)), 4, 5, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0071 : BasePool := (.leaf ⟨((5185, 2516, 1088), (-2740,
    4825, 1900), (-80, -2188, 5441)), 4, 5, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0072 : BasePool := (.node gPool2p42_pool42Part0070
    gPool2p42_pool42Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0073 : BasePool := (.leaf ⟨((-4375, 3712, 1216), (-3200,
    -2359, -4312), (-2240, -3880, 3785)), 4, 5, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0074 : BasePool := (.leaf ⟨((-2905, 4444, -2492), (-3460,
    385, 4720), (3740, 3808, 2431)), 4, 6, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0075 : BasePool := (.node gPool2p42_pool42Part0073
    gPool2p42_pool42Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0076 : BasePool := (.node gPool2p42_pool42Part0072
    gPool2p42_pool42Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0077 : BasePool := (.node gPool2p42_pool42Part0069
    gPool2p42_pool42Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0078 : BasePool := (.leaf ⟨((-5185, -1904,
    1972), (-2560, 1855, -4940), (980, -5228, -2471)), 4, 6, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0079 : BasePool := (.leaf ⟨((4895, -2492, 2056),
    (1540, 5081, 2492), (-2840, -1540, 4895)), 4, 6, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0080 : BasePool := (.node gPool2p42_pool42Part0078
    gPool2p42_pool42Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0081 : BasePool := (.leaf ⟨((-2335, 1468, 5176),
    (-1220, 5351, -2068), (-5240, -1900, -1825)), 4, 6, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0082 : BasePool := (.leaf ⟨((1449, -2760, -4968),
    (4968, 3105, -276), (2760, -4140, 3105)), 0, 2, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0083 : BasePool := (.node gPool2p42_pool42Part0081
    gPool2p42_pool42Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0084 : BasePool := (.node gPool2p42_pool42Part0080
    gPool2p42_pool42Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0085 : BasePool := (.leaf ⟨((2093, -230,
    -5474), (1426, -5635, 782), (-5290, -1610, -1955)), 4, 3, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0086 : BasePool := (.leaf ⟨((-5635, 230, -1610),
    (1426, -2093, -5290), (-782, -5474, 1955)), 2, 4, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0087 : BasePool := (.node gPool2p42_pool42Part0085
    gPool2p42_pool42Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0088 : BasePool := (.leaf ⟨((-5695, -340,
    1360), (-1292, -935, -5644), (544, -5780, 833)), 2, 3, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0089 : BasePool := (.leaf ⟨((-5015, 2720, 1360),
    (-2720, -2839, -4352), (-1360, -4352, 3689)), 3, 5, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0090 : BasePool := (.node gPool2p42_pool42Part0088
    gPool2p42_pool42Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0091 : BasePool := (.node gPool2p42_pool42Part0087
    gPool2p42_pool42Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0092 : BasePool := (.node gPool2p42_pool42Part0084
    gPool2p42_pool42Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0093 : BasePool := (.node gPool2p42_pool42Part0077
    gPool2p42_pool42Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0094 : BasePool := (.leaf ⟨((-5085, -2370, -1710),
    (-1530,
    -765, 5610), (-2490, 5310, 45)), 0, 0, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0095 : BasePool := (.leaf ⟨((-1855, 4660, 3040), (4940,
    -95,
    3160), (2560, 3560, -3895)), 4, 0, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0096 : BasePool := (.node gPool2p42_pool42Part0094
    gPool2p42_pool42Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0097 : BasePool := (.leaf ⟨((5185, -2380, -1360), (1460,
    -65, 5680), (-2320, -5360, 535)), 4, 0, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0098 : BasePool := (.leaf ⟨((-2465, 2380, 4760), (4340,
    3935, 280), (-3080, 3640, -3415)), 2, 0, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0099 : BasePool := (.node gPool2p42_pool42Part0097
    gPool2p42_pool42Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0100 : BasePool := (.node gPool2p42_pool42Part0096
    gPool2p42_pool42Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0101 : BasePool := (.leaf ⟨((-1985, 2860, -4720), (5420,
    65,
    -2240), (-1040, -5120, -2665)), 2, 0, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0102 : BasePool := (.leaf ⟨((2585, 1820, -4940), (2860,
    4135, 3020), (4420, -3740, 935)), 2, 0, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0103 : BasePool := (.node gPool2p42_pool42Part0101
    gPool2p42_pool42Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0104 : BasePool := (.leaf ⟨((4385, 760, -3820), (520,
    -5815,
    -560), (-3860, 80, -4415)), 3, 0, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0105 : BasePool := (.leaf ⟨((-1985, -4720, 2860), (-1040,
    -2665, -5120), (5420, -2240, 65)), 3, 0, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0106 : BasePool := (.node gPool2p42_pool42Part0104
    gPool2p42_pool42Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0107 : BasePool := (.node gPool2p42_pool42Part0103
    gPool2p42_pool42Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0108 : BasePool := (.node gPool2p42_pool42Part0100
    gPool2p42_pool42Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0109 : BasePool := (.leaf ⟨((-2637, 4434, 2790), (-3570,
    765, -4590), (-3834, -3762, 2355)), 0, 1,
    10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0110 : BasePool := (.leaf ⟨((-4557, 3690, -126), (-1926,
    -2205, 5082), (3150, 3990, 2925)), 0, 2, 14,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0111 : BasePool := (.node gPool2p42_pool42Part0109
    gPool2p42_pool42Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0112 : BasePool := (.leaf ⟨((-2205, 3690, 3990), (5418,
    1155, 1926), (426, 4410, -3843)), 0, 3, 16,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0113 : BasePool := (.leaf ⟨((3645, 4590, -210), (2754,
    -2397, -4590), (-3678, 2754, -3645)), 0, 4, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0114 : BasePool := (.node gPool2p42_pool42Part0112
    gPool2p42_pool42Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0115 : BasePool := (.node gPool2p42_pool42Part0111
    gPool2p42_pool42Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0116 : BasePool := (.leaf ⟨((-2205, 3990, 3690), (426,
    -3843, 4410), (5418, 1926, 1155)), 0, 4, 14,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0117 : BasePool := (.leaf ⟨((5785, -740, 620), (-620,
    -5735,
    -1060), (740, 980, -5735)), 2, 0, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0118 : BasePool := (.node gPool2p42_pool42Part0116
    gPool2p42_pool42Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0119 : BasePool := (.leaf ⟨((1985, -5120, 2060), (-4960,
    -2615, -1720), (2420, -1160, -5215)), 3, 0, 7,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0120 : BasePool := (.leaf ⟨((5225, -2000, -1760), (-2000,
    -385, -5500), (1760, 5500, -1025)), 4, 0, 12,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0121 : BasePool := (.node gPool2p42_pool42Part0119
    gPool2p42_pool42Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0122 : BasePool := (.node gPool2p42_pool42Part0118
    gPool2p42_pool42Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0123 : BasePool := (.node gPool2p42_pool42Part0115
    gPool2p42_pool42Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0124 : BasePool := (.node gPool2p42_pool42Part0108
    gPool2p42_pool42Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0125 : BasePool := (.node gPool2p42_pool42Part0093
    gPool2p42_pool42Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0126 : BasePool := (.node gPool2p42_pool42Part0062
    gPool2p42_pool42Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0127 : BasePool := (.leaf ⟨((-4221, 3222, -2490), (-3978,
    -4029, 1530), (-870, 2790, 5085)), 0, 1, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0128 : BasePool := (.leaf ⟨((4995, 990, -2910), (-1458,
    -4125,
    -3906), (-2706, 4050, -3267)), 0, 3, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0129 : BasePool := (.node gPool2p42_pool42Part0127
    gPool2p42_pool42Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0130 : BasePool := (.leaf ⟨((-5373, 1710, 1614), (-1314,
    1155, -5598), (-1950, -5490, -675)), 0, 3, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0131 : BasePool := (.leaf ⟨((4557, -1926, 3150), (3690,
    2205,
    -3990), (126, 5082, 2925)), 0, 4, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0132 : BasePool := (.node gPool2p42_pool42Part0130
    gPool2p42_pool42Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0133 : BasePool := (.node gPool2p42_pool42Part0129
    gPool2p42_pool42Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0134 : BasePool := (.leaf ⟨((4275, 1950, -3510), (-546,
    -4797, -3330), (-3978, 2754, -3315)), 0, 4, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0135 : BasePool := (.leaf ⟨((4995, -2910, 990), (-2706,
    -3267, 4050), (-1458, -3906, -4125)), 0, 4, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0136 : BasePool := (.node gPool2p42_pool42Part0134
    gPool2p42_pool42Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0137 : BasePool := (.leaf ⟨((-5373, 1614, 1710),
    (-1950, -675, -5490), (-1314, -5598, 1155)), 0, 4, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0138 : BasePool := (.leaf ⟨((4995, -2910, -990),
    (-2706, -3267, -4050), (1458, 3906, -4125)), 0, 4, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0139 : BasePool := (.node gPool2p42_pool42Part0137
    gPool2p42_pool42Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0140 : BasePool := (.node gPool2p42_pool42Part0136
    gPool2p42_pool42Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0141 : BasePool := (.node gPool2p42_pool42Part0133
    gPool2p42_pool42Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0142 : BasePool := (.leaf ⟨((-3651, 4518, 810), (-1782,
    -2349, 5070), (4230, 2910, 2835)), 0, 4, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0143 : BasePool := (.leaf ⟨((765,
    -4590, -3570), (5310, 2019, -1458), (2370, -3042, 4419)), 0, 5, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0144 : BasePool := (.node gPool2p42_pool42Part0142
    gPool2p42_pool42Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0145 : BasePool := (.leaf ⟨((-4125, 1458, 3906), (-990,
    4995, -2910), (-4050, -2706, -3267)), 0, 6, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0146 : BasePool := (.leaf ⟨((5609, 1712, -80), (-80, 535,
    5840), (1712, -5584, 535)), 2, 1, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0147 : BasePool := (.node gPool2p42_pool42Part0145
    gPool2p42_pool42Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0148 : BasePool := (.node gPool2p42_pool42Part0144
    gPool2p42_pool42Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0149 : BasePool := (.leaf ⟨((-4223, 1936, -3580), (4064,
    1727, -3860), (-220, -5260, -2585)), 2, 1, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0150 : BasePool := (.leaf ⟨((2975, -3400, -3740), (2408,
    4769, -2420), (4444, -308, 3815)), 2, 1, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0151 : BasePool := (.node gPool2p42_pool42Part0149
    gPool2p42_pool42Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0152 : BasePool := (.leaf ⟨((4279, 2872, -2800), (3400,
    -425, 4760), (2128, -5096, -1975)), 2, 1, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0153 : BasePool := (.leaf ⟨((-4415, -560, -3820), (-3040,
    -3073, 3964), (-2380, 4964, 2023)), 2, 6, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0154 : BasePool := (.node gPool2p42_pool42Part0152
    gPool2p42_pool42Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0155 : BasePool := (.node gPool2p42_pool42Part0151
    gPool2p42_pool42Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0156 : BasePool := (.node gPool2p42_pool42Part0148
    gPool2p42_pool42Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0157 : BasePool := (.node gPool2p42_pool42Part0141
    gPool2p42_pool42Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0158 : BasePool := (.leaf ⟨((1975, 616, -5488), (4760,
    -3145, 1360), (-2800, -4912,
    -1559)), 2, 6, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0159 : BasePool := (.leaf ⟨((2975, -3740, -3400), (-4444,
    -3815, 308), (-2408, 2420,
    -4769)), 3, 2, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0160 : BasePool := (.node gPool2p42_pool42Part0158
    gPool2p42_pool42Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0161 : BasePool := (.leaf ⟨((-4223, -3580, 1936), (220,
    2585, 5260), (-4064,
    3860, -1727)), 3, 2, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0162 : BasePool := (.leaf ⟨((4279, -2800, 2872), (-2128,
    1975, 5096), (-3400,
    -4760, 425)), 3, 2, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0163 : BasePool := (.node gPool2p42_pool42Part0161
    gPool2p42_pool42Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0164 : BasePool := (.node gPool2p42_pool42Part0160
    gPool2p42_pool42Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0165 : BasePool := (.leaf ⟨((3295, -4840, 340), (2104,
    1055,
    -5372),
    (4372, 3140, 2329)), 3, 3, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0166 : BasePool := (.leaf ⟨((3785, 40, -4480), (1064,
    -5705,
    848), (-4352,
    -1360, -3689)), 3, 3, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0167 : BasePool := (.node gPool2p42_pool42Part0165
    gPool2p42_pool42Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0168 : BasePool := (.leaf ⟨((-4711, 1948, 2900), (-1700,
    2975, -4760),
    (-3052, -4664, -1825)), 3, 4, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0169 : BasePool := (.leaf ⟨((-4415, -3820, -560), (-2380,
    2023, 4964),
    (-3040, 3964, -3073)), 3, 5, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0170 : BasePool := (.node gPool2p42_pool42Part0168
    gPool2p42_pool42Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0171 : BasePool := (.node gPool2p42_pool42Part0167
    gPool2p42_pool42Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0172 : BasePool := (.node gPool2p42_pool42Part0164
    gPool2p42_pool42Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0173 : BasePool := (.leaf ⟨((1975, -5488, 616),
    (-2800, -1559, -4912), (4760, 1360, -3145)), 3, 5, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0174 : BasePool := (.leaf ⟨((-5273, -964, -2380),
    (2564, -2273, -4760), (-140, -5320, 2465)), 4, 1, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0175 : BasePool := (.node gPool2p42_pool42Part0173
    gPool2p42_pool42Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0176 : BasePool := (.leaf ⟨((-3241, -4088,
    2680), (3400, 425, 4760), (-3512, 4184, 2135)), 4, 1, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0177 : BasePool := (.leaf ⟨((-2401, 3400, 4132),
    (5032, 2975, 476), (-1820, 3740, -4135)), 4, 2, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0178 : BasePool := (.node gPool2p42_pool42Part0176
    gPool2p42_pool42Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0179 : BasePool := (.node gPool2p42_pool42Part0175
    gPool2p42_pool42Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0180 : BasePool := (.leaf ⟨((-5273, -2380,
    -964), (-140, 2465, -5320), (2564, -4760, -2273)), 4, 2, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0181 : BasePool := (.leaf ⟨((-3241, 2680, -4088),
    (-3512, 2135, 4184), (3400, 4760, 425)), 4, 2, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0182 : BasePool := (.node gPool2p42_pool42Part0180
    gPool2p42_pool42Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0183 : BasePool := (.leaf ⟨((2111, -2720, -4748),
    (752, 5185, -2636), (5420, 340, 2215)), 4, 3, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0184 : BasePool := (.leaf ⟨((4951, 3080, 632), (-2632,
    3415,
    3976), (1720, -3640, 4265)), 4, 3, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0185 : BasePool := (.node gPool2p42_pool42Part0183
    gPool2p42_pool42Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0186 : BasePool := (.node gPool2p42_pool42Part0182
    gPool2p42_pool42Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0187 : BasePool := (.node gPool2p42_pool42Part0179
    gPool2p42_pool42Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0188 : BasePool := (.node gPool2p42_pool42Part0172
    gPool2p42_pool42Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0189 : BasePool := (.node gPool2p42_pool42Part0157
    gPool2p42_pool42Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0190 : BasePool := (.leaf ⟨((-3607, -4400, -1424), (80,
    -1865, 5560), (-4624, 3400, 1207)), 4, 3, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0191 : BasePool := (.leaf ⟨((4951, 632, 3080), (-1720,
    -4265, 3640), (2632, -3976, -3415)), 4, 4, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0192 : BasePool := (.node gPool2p42_pool42Part0190
    gPool2p42_pool42Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0193 : BasePool := (.leaf ⟨((-3607, -1424, -4400), (4624,
    -1207, -3400), (-80, -5560, 1865)), 4, 4, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0194 : BasePool := (.leaf ⟨((-5215, -2648, 436), (-2680,
    5089, -1148), (140, -1220, -5735)), 4, 5, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0195 : BasePool := (.node gPool2p42_pool42Part0193
    gPool2p42_pool42Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0196 : BasePool := (.node gPool2p42_pool42Part0192
    gPool2p42_pool42Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0197 : BasePool := (.leaf ⟨((-5735, 1148, -436), (-1220,
    -5089, 2648), (140, 2680, 5215)), 4, 5, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0198 : BasePool := (.leaf ⟨((2465, -4760, 2380), (3080,
    -863, -4916), (4340, 3316, 2137)), 4, 6, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0199 : BasePool := (.node gPool2p42_pool42Part0197
    gPool2p42_pool42Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0200 : BasePool := (.leaf ⟨((3145, 4760, -1360), (4760,
    -2465, 2380), (1360, -2380, -5185)), 4, 0, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0201 : BasePool := (.leaf ⟨((935, 340, 5780), (-1292,
    -5695,
    544), (5644, -1360, -833)), 3, 2, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0202 : BasePool := (.node gPool2p42_pool42Part0200
    gPool2p42_pool42Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0203 : BasePool := (.node gPool2p42_pool42Part0199
    gPool2p42_pool42Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0204 : BasePool := (.node gPool2p42_pool42Part0196
    gPool2p42_pool42Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0205 : BasePool := (.leaf ⟨((4505, 1972, 3196), (340,
    -5185,
    2720), (3740, -1904, -4097)), 4, 5, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0206 : BasePool := (.leaf ⟨((1855, -4940, -2560), (4660,
    -95, 3560), (-3040, -3160, 3895)), 2, 0, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0207 : BasePool := (.node gPool2p42_pool42Part0205
    gPool2p42_pool42Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0208 : BasePool := (.leaf ⟨((1855, -2560, -4940), (-3040,
    3895, -3160), (4660, 3560, -95)), 3, 0, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0209 : BasePool := (.leaf ⟨((-985, -4340, 3820), (-3580,
    -2585, -3860), (4540, -2980, -2215)), 4, 0, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0210 : BasePool := (.node gPool2p42_pool42Part0208
    gPool2p42_pool42Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0211 : BasePool := (.node gPool2p42_pool42Part0207
    gPool2p42_pool42Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0212 : BasePool := (.leaf ⟨((-4865, -3040, 1220), (320,
    -2615, -5240), (3260, -4280, 2335)), 4, 0, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0213 : BasePool := (.leaf ⟨((-4865, 1220, -3040), (3260,
    2335, -4280), (320, -5240, -2615)), 4, 0, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0214 : BasePool := (.node gPool2p42_pool42Part0212
    gPool2p42_pool42Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0215 : BasePool := (.leaf ⟨((-1025, 5500, 1760), (4708,
    1831, -2980), (-3344, 892, -4735)), 2, 4, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0216 : BasePool := (.leaf ⟨((-1025, -1892, 5456), (-5500,
    -1369, -1508), (1760, -5380, -1535)), 2, 6, 12,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0217 : BasePool := (.node gPool2p42_pool42Part0215
    gPool2p42_pool42Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0218 : BasePool := (.node gPool2p42_pool42Part0214
    gPool2p42_pool42Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0219 : BasePool := (.node gPool2p42_pool42Part0211
    gPool2p42_pool42Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0220 : BasePool := (.node gPool2p42_pool42Part0204
    gPool2p42_pool42Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0221 : BasePool := (.leaf ⟨((-1025, 1760, 5500), (-3344,
    -4735, 892), (4708,
    -2980, 1831)), 3, 3, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0222 : BasePool := (.leaf ⟨((4279, -2320, -3272), (-3728,
    -535, -4496), (1480, 5360,
    -1865)), 3, 3, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0223 : BasePool := (.node gPool2p42_pool42Part0221
    gPool2p42_pool42Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0224 : BasePool := (.leaf ⟨((-3937, -3740, -2216), (2140,
    935, -5380), (3784,
    -4420, 737)), 4, 2, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0225 : BasePool := (.leaf ⟨((2239, -4480, -3052), (3248,
    -1535, 4636), (-4340, -3460,
    1895)), 4, 3, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0226 : BasePool := (.node gPool2p42_pool42Part0224
    gPool2p42_pool42Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0227 : BasePool := (.node gPool2p42_pool42Part0223
    gPool2p42_pool42Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0228 : BasePool := (.leaf ⟨((2881, -3820, 3392), (5108,
    2215, -1844), (-80,
    3860, 4415)), 4, 3, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0229 : BasePool := (.leaf ⟨((2881, 3392, -3820), (80,
    -4415,
    -3860), (-5108, 1844,
    -2215)), 4, 4, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0230 : BasePool := (.node gPool2p42_pool42Part0228
    gPool2p42_pool42Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0231 : BasePool := (.leaf ⟨((5185, 2720, -340), (-80,
    -577,
    -5836), (-2740, 5164,
    -473)), 4, 5, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0232 : BasePool := (.leaf ⟨((-3315, -4590, 1530), (-2754,
    3315, 3978), (-3978, 1530,
    -4029)), 0, 2, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0233 : BasePool := (.node gPool2p42_pool42Part0231
    gPool2p42_pool42Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0234 : BasePool := (.node gPool2p42_pool42Part0230
    gPool2p42_pool42Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0235 : BasePool := (.node gPool2p42_pool42Part0227
    gPool2p42_pool42Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0236 : BasePool := (.leaf ⟨((-5267, -506, -2530), (-2530,
    -115,
    5290), (-506, 5842, -115)), 2, 1, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0237 : BasePool := (.leaf ⟨((-5805, 210, -810), (810,
    2835,
    -5070),
    (210, -5130, -2835)), 0, 0, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0238 : BasePool := (.node gPool2p42_pool42Part0236
    gPool2p42_pool42Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0239 : BasePool := (.leaf ⟨((-2835, 210, 5130), (-810,
    -5805, -210),
    (5070, -810, 2835)), 0, 0, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0240 : BasePool := (.leaf ⟨((-1825, -4760, 2900), (-5240,
    425, -2600), (1900,
    -3400, -4385)), 3, 0, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0241 : BasePool := (.node gPool2p42_pool42Part0239
    gPool2p42_pool42Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0242 : BasePool := (.node gPool2p42_pool42Part0238
    gPool2p42_pool42Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0243 : BasePool := (.leaf ⟨((2637, 5166, 870), (4770,
    -1965,
    -2790),
    (-2166, 1962, -5085)), 0, 1, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0244 : BasePool := (.leaf ⟨((-4557, -3690, -126), (1926,
    -2205, -5082),
    (3150, -3990, 2925)), 0, 2, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0245 : BasePool := (.node gPool2p42_pool42Part0243
    gPool2p42_pool42Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0246 : BasePool := (.leaf ⟨((1395, 5610, 990), (5082,
    -765,
    -2826),
    (-2574, 1530, -5043)), 0, 3, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0247 : BasePool := (.leaf ⟨((4797, 3330, -546), (-2754,
    3315, -3978), (-1950,
    3510, 4275)), 0, 3, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0248 : BasePool := (.node gPool2p42_pool42Part0246
    gPool2p42_pool42Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0249 : BasePool := (.node gPool2p42_pool42Part0245
    gPool2p42_pool42Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0250 : BasePool := (.node gPool2p42_pool42Part0242
    gPool2p42_pool42Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0251 : BasePool := (.node gPool2p42_pool42Part0235
    gPool2p42_pool42Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0252 : BasePool := (.node gPool2p42_pool42Part0220
    gPool2p42_pool42Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0253 : BasePool := (.node gPool2p42_pool42Part0189
    gPool2p42_pool42Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0254 : BasePool := (.node gPool2p42_pool42Part0126
    gPool2p42_pool42Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0255 : BasePool := (.leaf ⟨((1251, -18, -5730), (4482,
    -3651, 990), (-3570, -4590, -765)), 0, 4, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0256 : BasePool := (.leaf ⟨((-535,
    -4720, -3440), (-3568, 2999, -3560), (4624, 1768, -3145)), 2, 4, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0257 : BasePool := (.node gPool2p42_pool42Part0255
    gPool2p42_pool42Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0258 : BasePool := (.leaf ⟨((5215, -2420, 1160), (-2612,
    -5159, 980), (616, -1388, -5665)), 2, 4, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0259 : BasePool := (.leaf ⟨((191, 3040, 5012), (5488,
    -1855,
    916), (2060, 4660, -2905)), 3, 3, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0260 : BasePool := (.node gPool2p42_pool42Part0258
    gPool2p42_pool42Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0261 : BasePool := (.node gPool2p42_pool42Part0257
    gPool2p42_pool42Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0262 : BasePool := (.leaf ⟨((-535, -3440, -4720), (-4624,
    3145, -1768), (3568, 3560, -2999)), 3, 3, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0263 : BasePool := (.leaf ⟨((5215, 1160, -2420), (616,
    -5665, -1388), (-2612, 980, -5159)), 3, 3, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0264 : BasePool := (.node gPool2p42_pool42Part0262
    gPool2p42_pool42Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0265 : BasePool := (.leaf ⟨((-1753, -5420, -1396), (2060,
    -1985, 5120), (-5204, 1040, 2497)), 3, 3, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0266 : BasePool := (.leaf ⟨((991, 5588, -1480), (5780,
    -935,
    340), (88, -1516, -5665)), 4, 1, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0267 : BasePool := (.node gPool2p42_pool42Part0265
    gPool2p42_pool42Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0268 : BasePool := (.node gPool2p42_pool42Part0264
    gPool2p42_pool42Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0269 : BasePool := (.node gPool2p42_pool42Part0261
    gPool2p42_pool42Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0270 : BasePool := (.leaf ⟨((991, -1480, 5588), (88,
    -5665,
    -1516), (5780, 340, -935)), 4, 2, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0271 : BasePool := (.leaf ⟨((799, 4760, 3332), (2632,
    -3295,
    4076), (5180, 940, -2585)), 4, 2, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0272 : BasePool := (.node gPool2p42_pool42Part0270
    gPool2p42_pool42Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0273 : BasePool := (.leaf ⟨((-3383, 544, 4760), (-2720,
    -5015, -1360), (3944, -2992, 3145)), 2, 4, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0274 : BasePool := (.leaf ⟨((5785, -220, -940), (940,
    2585,
    5180), (220, -5260, 2585)), 4, 0, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0275 : BasePool := (.node gPool2p42_pool42Part0273
    gPool2p42_pool42Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0276 : BasePool := (.node gPool2p42_pool42Part0272
    gPool2p42_pool42Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0277 : BasePool := (.leaf ⟨((935, -4420, -3740), (3740,
    -2431, 3808), (-4420, -2992, 2431)), 2, 6, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0278 : BasePool := (.leaf ⟨((425, 4760, 3400), (5240,
    -1825,
    1900), (2600, 2900, -4385)), 2, 0, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0279 : BasePool := (.node gPool2p42_pool42Part0277
    gPool2p42_pool42Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0280 : BasePool := (.leaf ⟨((4415, 3040, -2380), (-2720,
    5015, 1360), (2740, 80, 5185)), 3, 0, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0281 : BasePool := (.leaf ⟨((-2663,
    -3916, -3460), (-4084, -863, 4120), (-3260, 4280, -2335)), 4, 4, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0282 : BasePool := (.node gPool2p42_pool42Part0280
    gPool2p42_pool42Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0283 : BasePool := (.node gPool2p42_pool42Part0279
    gPool2p42_pool42Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0284 : BasePool := (.node gPool2p42_pool42Part0276
    gPool2p42_pool42Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0285 : BasePool := (.node gPool2p42_pool42Part0269
    gPool2p42_pool42Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0286 : BasePool := (.leaf ⟨((4825, 2516, -2188), (-2740,
    5185, -80), (1900, 1088, 5441)), 4, 6, 3,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0287 : BasePool := (.leaf ⟨((-2615, 320, -5240), (-5248,
    -311, 2600), (-136, 5848, 425)), 3, 4, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0288 : BasePool := (.node gPool2p42_pool42Part0286
    gPool2p42_pool42Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0289 : BasePool := (.leaf ⟨((3425, -3428, -3304), (100,
    4121, -4172), (4760, 2380, 2465)), 3, 5, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0290 : BasePool := (.leaf ⟨((65, -5420, 2240), (2380,
    -2023,
    -4964), (5360, 964, 2177)), 3, 5, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0291 : BasePool := (.node gPool2p42_pool42Part0289
    gPool2p42_pool42Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0292 : BasePool := (.node gPool2p42_pool42Part0288
    gPool2p42_pool42Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0293 : BasePool := (.leaf ⟨((833, 5644, 1360), (-5780,
    935,
    -340), (-544, -1292, 5695)), 4, 1, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0294 : BasePool := (.leaf ⟨((2839, 2720, 4352), (-2720,
    5015, -1360), (-4352, -1360, 3689)), 4, 2, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0295 : BasePool := (.node gPool2p42_pool42Part0293
    gPool2p42_pool42Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0296 : BasePool := (.leaf ⟨((5085, -870, -2790), (270,
    5715,
    -1290), (2910, 990, 4995)), 0, 0, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0297 : BasePool := (.leaf ⟨((-2945, -4060, -3040),
    (-1060,
    -2945, 4960), (-4960, 3040, 745)), 4, 0, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0298 : BasePool := (.node gPool2p42_pool42Part0296
    gPool2p42_pool42Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0299 : BasePool := (.node gPool2p42_pool42Part0295
    gPool2p42_pool42Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0300 : BasePool := (.node gPool2p42_pool42Part0292
    gPool2p42_pool42Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0301 : BasePool := (.leaf ⟨((865, -1720, 5540), (-3560,
    4265, 1880), (-4580, -3640, -415)),
    4, 0, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0302 : BasePool := (.leaf ⟨((1965, 5310, 1530), (-2790,
    2355, -4590), (-4770, 810, 3315)), 0, 0, 4,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0303 : BasePool := (.node gPool2p42_pool42Part0301
    gPool2p42_pool42Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0304 : BasePool := (.leaf ⟨((1341, 3138, 4770), (-4638,
    -2259, 2790), (3330, -4410, 1965)), 0, 1, 5,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0305 : BasePool := (.leaf ⟨((1251, 18, 5730), (-4482,
    -3651,
    990), (3570, -4590, -765)), 0, 1, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0306 : BasePool := (.node gPool2p42_pool42Part0304
    gPool2p42_pool42Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0307 : BasePool := (.node gPool2p42_pool42Part0303
    gPool2p42_pool42Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0308 : BasePool := (.leaf ⟨((-5325, 2250, 990), (1206,
    333,
    5730), (2142, 5406, -765)), 0, 1, 16,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0309 : BasePool := (.leaf ⟨((1341, 4770, 3138), (-3330,
    -1965, 4410), (4638, -2790, 2259)), 0, 2, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0310 : BasePool := (.node gPool2p42_pool42Part0308
    gPool2p42_pool42Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0311 : BasePool := (.leaf ⟨((243, -630, -5826), (-5526,
    -1965, -18), (-1950, 5490, -675)), 0, 2, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0312 : BasePool := (.leaf ⟨((385, -5840, 380), (4720,
    535,
    3440), (-3460, 80, 4735)), 2, 0, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0313 : BasePool := (.node gPool2p42_pool42Part0311
    gPool2p42_pool42Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0314 : BasePool := (.node gPool2p42_pool42Part0310
    gPool2p42_pool42Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0315 : BasePool := (.node gPool2p42_pool42Part0307
    gPool2p42_pool42Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0316 : BasePool := (.node gPool2p42_pool42Part0300
    gPool2p42_pool42Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0317 : BasePool := (.node gPool2p42_pool42Part0285
    gPool2p42_pool42Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0318 : BasePool := (.leaf ⟨((-5375, 700, 2240), (-700,
    4865,
    -3200), (-2240, -3200,
    -4375)), 2, 0, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0319 : BasePool := (.leaf ⟨((-3175, -4100, -2740),
    (-3700,
    4135, -1900), (3260, 700,
    -4825)), 3, 0, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0320 : BasePool := (.node gPool2p42_pool42Part0318
    gPool2p42_pool42Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0321 : BasePool := (.leaf ⟨((-95, -3160, -4940), (-3560,
    -3895, 2560), (-4660,
    3040, -1855)), 3, 0, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0322 : BasePool := (.leaf ⟨((5225, -2000, 1760), (-2000,
    -385, 5500), (-1760, -5500,
    -1025)), 3, 0, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0323 : BasePool := (.node gPool2p42_pool42Part0321
    gPool2p42_pool42Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0324 : BasePool := (.node gPool2p42_pool42Part0320
    gPool2p42_pool42Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0325 : BasePool := (.leaf ⟨((4825, -1900, -2740), (700,
    -4135, 4100),
    (-3260, -3700, -3175)), 4, 0, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0326 : BasePool := (.leaf ⟨((4865, -320, -3260), (-3040,
    -2615, -4280),
    (-1220, 5240, -2335)), 4, 0, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0327 : BasePool := (.node gPool2p42_pool42Part0325
    gPool2p42_pool42Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0328 : BasePool := (.leaf ⟨((675, -1950, 5490), (-5826,
    -243, 630),
    (18, -5526, -1965)), 0, 1, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0329 : BasePool := (.leaf ⟨((5283, -870, -2394), (-1194,
    -5715, -558), (-2250,
    990, -5325)), 0, 3, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0330 : BasePool := (.node gPool2p42_pool42Part0328
    gPool2p42_pool42Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0331 : BasePool := (.node gPool2p42_pool42Part0327
    gPool2p42_pool42Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0332 : BasePool := (.node gPool2p42_pool42Part0324
    gPool2p42_pool42Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0333 : BasePool := (.leaf ⟨((5719, 1192, -520), (-1240,
    5705,
    -560), (392, 656, 5815)), 2, 1, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0334 : BasePool := (.leaf ⟨((-3425, -4700, -760), (3868,
    -2201, -3820),
    (2776, -2732, 4385)), 2, 1, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0335 : BasePool := (.node gPool2p42_pool42Part0333
    gPool2p42_pool42Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0336 : BasePool := (.leaf ⟨((5735, 980, -740), (1132,
    -2849,
    5000),
    (476, -5032, -2975)), 2, 1, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0337 : BasePool := (.leaf ⟨((-4511, 3748, -40), (-3740,
    -4505, -340), (-248,
    -236, 5855)), 2, 4, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0338 : BasePool := (.node gPool2p42_pool42Part0336
    gPool2p42_pool42Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0339 : BasePool := (.node gPool2p42_pool42Part0335
    gPool2p42_pool42Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0340 : BasePool := (.leaf ⟨((-2719, -3740, 3608), (1892,
    -4505,
    -3244), (4840, -340, 3295)), 3, 2, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0341 : BasePool := (.leaf ⟨((-1055, -4840, -3140),
    (-2104,
    3295,
    -4372), (5372, 340, -2329)), 3, 2, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0342 : BasePool := (.node gPool2p42_pool42Part0340
    gPool2p42_pool42Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0343 : BasePool := (.leaf ⟨((5719, -520, 1192), (392,
    5815,
    656), (-1240, -560, 5705)), 3, 2, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0344 : BasePool := (.leaf ⟨((-1631, -5560, -908), (392,
    -1055, 5756),
    (-5620, 1540, 665)), 3, 2, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0345 : BasePool := (.node gPool2p42_pool42Part0343
    gPool2p42_pool42Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0346 : BasePool := (.node gPool2p42_pool42Part0342
    gPool2p42_pool42Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0347 : BasePool := (.node gPool2p42_pool42Part0339
    gPool2p42_pool42Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0348 : BasePool := (.node gPool2p42_pool42Part0332
    gPool2p42_pool42Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0349 : BasePool := (.leaf ⟨((-5225, 1760,
    -2000), (-544, -5015, -2992), (-2608, -2480, 4631)), 3, 2, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0350 : BasePool := (.leaf ⟨((3745, 4340,
    1240), (-3596, 1895, 4228), (2728, -3460, 3871)), 3, 3, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0351 : BasePool := (.node gPool2p42_pool42Part0349
    gPool2p42_pool42Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0352 : BasePool := (.leaf ⟨((-3175,
    -3260, 3700), (-1636, -3455, -4448), (4652, -3440, 961)), 4, 2, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0353 : BasePool := (.leaf ⟨((289, -340,
    -5848), (-5548, -1895, -164), (-1880, 5540, -415)), 4, 2, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0354 : BasePool := (.node gPool2p42_pool42Part0352
    gPool2p42_pool42Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0355 : BasePool := (.node gPool2p42_pool42Part0351
    gPool2p42_pool42Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0356 : BasePool := (.leaf ⟨((-863, 4760, -3316), (3080,
    -2465, -4340), (-4916, -2380, -2137)), 4, 3, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0357 : BasePool := (.leaf ⟨((-2729, 4760, 2072), (2072,
    3145, -4496), (-4760, -1360, -3145)), 4, 3, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0358 : BasePool := (.node gPool2p42_pool42Part0356
    gPool2p42_pool42Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0359 : BasePool := (.leaf ⟨((-3689, -1360, 4352), (-848,
    5705, 1064), (-4480, 40, -3785)), 4, 3, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0360 : BasePool := (.leaf ⟨((-863, -3316, 4760), (4916,
    2137, 2380), (-3080, 4340, 2465)), 4, 4, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0361 : BasePool := (.node gPool2p42_pool42Part0359
    gPool2p42_pool42Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0362 : BasePool := (.node gPool2p42_pool42Part0358
    gPool2p42_pool42Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0363 : BasePool := (.node gPool2p42_pool42Part0355
    gPool2p42_pool42Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0364 : BasePool := (.leaf ⟨((-3689, 4352, -1360), (4480,
    3785, -40), (848, -1064, -5705)), 4, 4, 8,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0365 : BasePool := (.leaf ⟨((-985, 3580, 4540), (-452,
    -4639, 3560), (5764, 248, 1055)), 4, 4, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0366 : BasePool := (.node gPool2p42_pool42Part0364
    gPool2p42_pool42Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0367 : BasePool := (.leaf ⟨((-1207, 4624, 3400), (1360,
    -3145, 4760), (5576, 1768, -425)), 4, 1, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0368 : BasePool := (.leaf ⟨((-1207, 3400, 4624), (5576,
    -425, 1768), (1360, 4760, -3145)), 4, 2, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0369 : BasePool := (.node gPool2p42_pool42Part0367
    gPool2p42_pool42Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0370 : BasePool := (.node gPool2p42_pool42Part0366
    gPool2p42_pool42Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0371 : BasePool := (.leaf ⟨((2585, -2980, -4340), (3860,
    -2215, 3820), (-3580, -4540, 985)), 2, 0, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0372 : BasePool := (.leaf ⟨((2585, -4340, -2980), (-3580,
    985, -4540), (3860, 3820, -2215)), 3, 0, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0373 : BasePool := (.node gPool2p42_pool42Part0371
    gPool2p42_pool42Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0374 : BasePool := (.leaf ⟨((439, 752, -5800), (-80,
    -5815,
    -760), (-5848, 136, -425)), 4, 1, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0375 : BasePool := (.leaf ⟨((-703, 5296, -2420), (704,
    2497,
    5260), (5780, 340, -935)), 4, 1, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0376 : BasePool := (.node gPool2p42_pool42Part0374
    gPool2p42_pool42Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0377 : BasePool := (.node gPool2p42_pool42Part0373
    gPool2p42_pool42Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0378 : BasePool := (.node gPool2p42_pool42Part0370
    gPool2p42_pool42Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0379 : BasePool := (.node gPool2p42_pool42Part0363
    gPool2p42_pool42Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0380 : BasePool := (.node gPool2p42_pool42Part0348
    gPool2p42_pool42Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0381 : BasePool := (.node gPool2p42_pool42Part0317
    gPool2p42_pool42Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0382 : BasePool := (.leaf ⟨((439, -5800, 752), (-5848,
    -425,
    136), (-80, -760,
    -5815)), 4, 2, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0383 : BasePool := (.leaf ⟨((-45, 2490, -5310), (5514,
    1827,
    810), (1998, -4986, -2355)),
    0, 1, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0384 : BasePool := (.node gPool2p42_pool42Part0382
    gPool2p42_pool42Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0385 : BasePool := (.leaf ⟨((3267, 3906, 2910), (4050,
    -4125, 990), (2706, 1458, -4995)),
    0, 1, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0386 : BasePool := (.leaf ⟨((1055, 4760, -3260), (5768,
    -799, 700), (124, -3332, -4825)), 2, 4, 3,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0387 : BasePool := (.node gPool2p42_pool42Part0385
    gPool2p42_pool42Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0388 : BasePool := (.node gPool2p42_pool42Part0384
    gPool2p42_pool42Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0389 : BasePool := (.leaf ⟨((2663, 2516, -4580), (-2284,
    -4063, -3560), (-4700, 3400, -865)),
    2, 4, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0390 : BasePool := (.leaf ⟨((1865, 80, 5560), (2032,
    5449,
    -760), (-5176, 2168, 1705)), 2, 4, 11,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0391 : BasePool := (.node gPool2p42_pool42Part0389
    gPool2p42_pool42Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0392 : BasePool := (.leaf ⟨((3267, 2910, 3906), (2706,
    -4995, 1458), (4050, 990, -4125)), 0, 2, 11,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0393 : BasePool := (.leaf ⟨((2135, 1240, -5320), (-5416,
    1225, -1888), (712, 5600, 1591)), 3, 2, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0394 : BasePool := (.node gPool2p42_pool42Part0392
    gPool2p42_pool42Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0395 : BasePool := (.node gPool2p42_pool42Part0391
    gPool2p42_pool42Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0396 : BasePool := (.node gPool2p42_pool42Part0388
    gPool2p42_pool42Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0397 : BasePool := (.leaf ⟨((2663, -4580, 2516), (4700,
    865,
    -3400), (2284, 3560, 4063)), 3,
    3, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0398 : BasePool := (.leaf ⟨((-5267, -2530, 506), (506,
    115,
    5842), (-2530, 5290, 115)), 4, 3, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0399 : BasePool := (.node gPool2p42_pool42Part0397
    gPool2p42_pool42Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0400 : BasePool := (.leaf ⟨((-2835, -210, -5130), (810,
    -5805, -210), (-5070, -810, 2835)), 0, 0, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0401 : BasePool := (.leaf ⟨((-4735, 3440, -380), (80,
    -535,
    -5840), (-3460, -4720, 385)), 2, 0, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0402 : BasePool := (.node gPool2p42_pool42Part0400
    gPool2p42_pool42Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0403 : BasePool := (.node gPool2p42_pool42Part0399
    gPool2p42_pool42Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0404 : BasePool := (.leaf ⟨((-5085, -1710, -2370),
    (-2718,
    4515, 2574), (1074, 3330, -4707)), 0, 3, 7,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0405 : BasePool := (.leaf ⟨((243, 630, 5826), (5526,
    -1965,
    -18), (1950, 5490, -675)), 0, 3, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0406 : BasePool := (.node gPool2p42_pool42Part0404
    gPool2p42_pool42Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0407 : BasePool := (.leaf ⟨((-1155, -1710, 5490), (5742,
    -45, 1194), (-306, 5610, 1683)), 0, 3, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0408 : BasePool := (.leaf ⟨((-4125, 2646, 3222), (-2250,
    2403, -4854), (-3510, -4650, -675)), 0, 6, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0409 : BasePool := (.node gPool2p42_pool42Part0407
    gPool2p42_pool42Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0410 : BasePool := (.node gPool2p42_pool42Part0406
    gPool2p42_pool42Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0411 : BasePool := (.node gPool2p42_pool42Part0403
    gPool2p42_pool42Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0412 : BasePool := (.node gPool2p42_pool42Part0396
    gPool2p42_pool42Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0413 : BasePool := (.leaf ⟨((2835, 5070, -810), (2910,
    -2349, -4518), (-4230, 1782, -3651)),
    0, 6, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0414 : BasePool := (.leaf ⟨((425, 4760, 3400), (-4184,
    -2135, 3512), (4088, -2680, 3241)), 2, 3, 7,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0415 : BasePool := (.node gPool2p42_pool42Part0413
    gPool2p42_pool42Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0416 : BasePool := (.leaf ⟨((2975, 4760, -1700), (-3176,
    3295, 3668), (3932, -940, 4249)), 2, 3, 13,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0417 : BasePool := (.leaf ⟨((-4865, -1360, 2980), (3200,
    -833, 4844), (-700, 5644, 1433)), 3, 6, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0418 : BasePool := (.node gPool2p42_pool42Part0416
    gPool2p42_pool42Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0419 : BasePool := (.node gPool2p42_pool42Part0415
    gPool2p42_pool42Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0420 : BasePool := (.leaf ⟨((4265, 3640, -1720), (-1720,
    3913, 4016), (3640, -2416, 3913)), 3, 6,
    13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0421 : BasePool := (.leaf ⟨((-665, -4060, 4180), (2140,
    3743, 3976), (-5420, 1976, 1057)), 3, 6, 15,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0422 : BasePool := (.node gPool2p42_pool42Part0420
    gPool2p42_pool42Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0423 : BasePool := (.leaf ⟨((415, -1480, 5660), (-4792,
    3169, 1180), (-3356, -4708, -985)), 4, 1, 5,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0424 : BasePool := (.leaf ⟨((2975, -4760, -1700), (-4664,
    -1825, -3052), (1948, 2900, -4711)), 4, 2, 11,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0425 : BasePool := (.node gPool2p42_pool42Part0423
    gPool2p42_pool42Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0426 : BasePool := (.node gPool2p42_pool42Part0422
    gPool2p42_pool42Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0427 : BasePool := (.node gPool2p42_pool42Part0419
    gPool2p42_pool42Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0428 : BasePool := (.leaf ⟨((-5785, 940, 220), (884,
    5695,
    -1088), (-388, -1040,
    -5759)), 4, 2, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0429 : BasePool := (.leaf ⟨((-2201, 4700, 2732), (3868,
    3425, -2776), (-3820, 760,
    -4385)), 4, 2, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0430 : BasePool := (.node gPool2p42_pool42Part0428
    gPool2p42_pool42Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0431 : BasePool := (.leaf ⟨((-3425, -3868, -2776),
    (-4700,
    2201, 2732), (-760,
    3820, -4385)), 4, 6, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0432 : BasePool := (.leaf ⟨((-5695, -884, -1088), (-940,
    5785, 220), (1040, 388,
    -5759)), 4, 6, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0433 : BasePool := (.node gPool2p42_pool42Part0431
    gPool2p42_pool42Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0434 : BasePool := (.node gPool2p42_pool42Part0430
    gPool2p42_pool42Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0435 : BasePool := (.leaf ⟨((-1535, 1820, 5360), (5660,
    415,
    1480), (80,
    5560, -1865)), 4, 0, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0436 : BasePool := (.leaf ⟨((-4505, 340, 3740), (3460,
    -1895, 4340), (1460, 5540,
    1255)), 2, 0, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0437 : BasePool := (.node gPool2p42_pool42Part0435
    gPool2p42_pool42Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0438 : BasePool := (.leaf ⟨((-985, 4540, -3580), (3820,
    -2215, -3860), (-4340,
    -2980, -2585)), 3, 0, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0439 : BasePool := (.leaf ⟨((45, 5310, -2490), (-4734,
    -1437, -3150), (-3462,
    2034, 4275)), 0, 1, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0440 : BasePool := (.node gPool2p42_pool42Part0438
    gPool2p42_pool42Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0441 : BasePool := (.node gPool2p42_pool42Part0437
    gPool2p42_pool42Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0442 : BasePool := (.node gPool2p42_pool42Part0434
    gPool2p42_pool42Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0443 : BasePool := (.node gPool2p42_pool42Part0427
    gPool2p42_pool42Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0444 : BasePool := (.node gPool2p42_pool42Part0412
    gPool2p42_pool42Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0445 : BasePool := (.leaf ⟨((4735, 2980,
    1760), (-892, -1831, 5500), (3344, -4708, -1025)), 2, 1, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0446 : BasePool := (.leaf ⟨((1591, 5320, -1888),
    (712, -2135, -5416), (-5600, 1240, -1225)), 2, 3, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0447 : BasePool := (.node gPool2p42_pool42Part0445
    gPool2p42_pool42Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0448 : BasePool := (.leaf ⟨((2465, 4760, 2380),
    (-3304, 3425, -3428), (-4172, 100, 4121)), 2, 3, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0449 : BasePool := (.leaf ⟨((865, 3560, -4580), (-5464,
    -1055, -1852), (-1948, 4540, 3161)), 3, 2, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0450 : BasePool := (.node gPool2p42_pool42Part0448
    gPool2p42_pool42Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0451 : BasePool := (.node gPool2p42_pool42Part0447
    gPool2p42_pool42Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0452 : BasePool := (.leaf ⟨((95, 5644, -1592),
    (-4940, 935, 3020), (3160, 1292, 4769)), 4, 6, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0453 : BasePool := (.leaf ⟨((1485, 5670, -210), (-1386,
    573, 5670), (5502, -1386, 1485)), 0, 4, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0454 : BasePool := (.node gPool2p42_pool42Part0452
    gPool2p42_pool42Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0455 : BasePool := (.leaf ⟨((985, 5780, -140), (-4340,
    833, 3856), (3820, -544, 4417)), 3, 6, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0456 : BasePool := (.leaf ⟨((415, -1480, -5660), (-1880,
    -5407,
    1276), (-5540, 1724, -857)), 3, 6, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0457 : BasePool := (.node gPool2p42_pool42Part0455
    gPool2p42_pool42Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0458 : BasePool := (.node gPool2p42_pool42Part0454
    gPool2p42_pool42Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0459 : BasePool := (.node gPool2p42_pool42Part0451
    gPool2p42_pool42Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0460 : BasePool := (.leaf ⟨((1705, 4904,
    2728), (-2840, -1705, 4840), (4840, -2728, 1879)), 3, 6, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0461 : BasePool := (.leaf ⟨((2135, 5320, 1240),
    (4760, -2465, 2380), (2680, 140, -5215)), 4, 0, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0462 : BasePool := (.node gPool2p42_pool42Part0460
    gPool2p42_pool42Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0463 : BasePool := (.leaf ⟨((1255, -5540, 1460),
    (5596, 865, -1528), (1228, 1720, 5471)), 2, 3, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0464 : BasePool := (.leaf ⟨((115, -5842, -506), (-5290,
    115, -2530), (2530, 506, -5267)), 3, 5, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0465 : BasePool := (.node gPool2p42_pool42Part0463
    gPool2p42_pool42Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0466 : BasePool := (.node gPool2p42_pool42Part0462
    gPool2p42_pool42Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0467 : BasePool := (.leaf ⟨((-5695, -544, -1292),
    (1360, -833, -5644), (340, -5780, 935)), 2, 5, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0468 : BasePool := (.leaf ⟨((-1207, 5576, 1360), (-3400,
    425, -4760), (-4624, -1768, 3145)), 2, 4, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0469 : BasePool := (.node gPool2p42_pool42Part0467
    gPool2p42_pool42Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0470 : BasePool := (.leaf ⟨((2835, -5070, -810),
    (-5130, -2835, -210), (-210, 810, -5805)), 0, 0, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0471 : BasePool := (.leaf ⟨((935, 4420, -3740), (-3740,
    -2431, -3808), (-4420, 2992, 2431)), 4, 5, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0472 : BasePool := (.node gPool2p42_pool42Part0470
    gPool2p42_pool42Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0473 : BasePool := (.node gPool2p42_pool42Part0469
    gPool2p42_pool42Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0474 : BasePool := (.node gPool2p42_pool42Part0466
    gPool2p42_pool42Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0475 : BasePool := (.node gPool2p42_pool42Part0459
    gPool2p42_pool42Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0476 : BasePool := (.leaf ⟨((-1155, 5490, 1710), (-5598,
    -675, -1614), (-1314, -1950, 5373)), 0, 2, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0477 : BasePool := (.leaf ⟨((1965, -4770, -2790), (-5166,
    -2637, 870), (-1962, 2166, -5085)), 0, 4, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0478 : BasePool := (.node gPool2p42_pool42Part0476
    gPool2p42_pool42Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0479 : BasePool := (.leaf ⟨((5185, 1360, -2380), (2320,
    535,
    5360), (1460, -5680, -65)), 2, 0, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0480 : BasePool := (.leaf ⟨((-95, 3160, 4940), (3560,
    -3895,
    2560), (4660, 3040, -1855)), 2, 0, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0481 : BasePool := (.node gPool2p42_pool42Part0479
    gPool2p42_pool42Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0482 : BasePool := (.node gPool2p42_pool42Part0478
    gPool2p42_pool42Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0483 : BasePool := (.leaf ⟨((1869, -4158, 3690), (-2142,
    -4131, -3570), (5130, -210, -2835)), 0, 1, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0484 : BasePool := (.leaf ⟨((-1965, 5526, 18), (630, 243,
    -5826), (-5490, -1950, -675)), 0, 5, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0485 : BasePool := (.node gPool2p42_pool42Part0483
    gPool2p42_pool42Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0486 : BasePool := (.leaf ⟨((-1965, -5166, 1962), (-4770,
    2637, 2166), (-2790, -870, -5085)), 0, 5, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0487 : BasePool := (.leaf ⟨((2835, -810, 5070), (4230,
    3651,
    -1782), (-2910, 4518, 2349)), 0, 5, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0488 : BasePool := (.node gPool2p42_pool42Part0486
    gPool2p42_pool42Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0489 : BasePool := (.node gPool2p42_pool42Part0485
    gPool2p42_pool42Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0490 : BasePool := (.node gPool2p42_pool42Part0482
    gPool2p42_pool42Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0491 : BasePool := (.leaf ⟨((5407, -1724, -1480), (-1276,
    857, -5660), (1880, 5540, 415)), 2, 1,
    10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0492 : BasePool := (.leaf ⟨((-4865, 2980, -1360), (-700,
    1433, 5644), (3200, 4844, -833)), 2, 5, 4,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0493 : BasePool := (.node gPool2p42_pool42Part0491
    gPool2p42_pool42Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0494 : BasePool := (.leaf ⟨((4265, -1720, 3640), (3640,
    3913, -2416), (-1720, 4016, 3913)), 2, 5,
    10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0495 : BasePool := (.leaf ⟨((-665, 4180, -4060), (-5420,
    1057, 1976), (2140, 3976, 3743)), 2, 5, 12,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0496 : BasePool := (.node gPool2p42_pool42Part0494
    gPool2p42_pool42Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0497 : BasePool := (.node gPool2p42_pool42Part0493
    gPool2p42_pool42Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0498 : BasePool := (.leaf ⟨((5215, -2612, -616), (2420,
    5159, -1388), (1160, 980, 5665)), 2,
    5, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0499 : BasePool := (.leaf ⟨((5527, -1936, -320), (1136,
    2377, 5240), (-1600, -5000, 2615)), 3, 4, 11,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0500 : BasePool := (.node gPool2p42_pool42Part0498
    gPool2p42_pool42Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0501 : BasePool := (.leaf ⟨((2615, -4280, 3040), (-2888,
    -4009, -3160), (4384, -88, -3895)), 4, 1, 9,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0502 : BasePool := (.leaf ⟨((5375, 700, -2240), (-1372,
    5479, -1580), (1904, 1972, 5185)), 4, 1, 12,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0503 : BasePool := (.node gPool2p42_pool42Part0501
    gPool2p42_pool42Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0504 : BasePool := (.node gPool2p42_pool42Part0500
    gPool2p42_pool42Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0505 : BasePool := (.node gPool2p42_pool42Part0497
    gPool2p42_pool42Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0506 : BasePool := (.node gPool2p42_pool42Part0490
    gPool2p42_pool42Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0507 : BasePool := (.node gPool2p42_pool42Part0475
    gPool2p42_pool42Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0508 : BasePool := (.node gPool2p42_pool42Part0444
    gPool2p42_pool42Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0509 : BasePool := (.node gPool2p42_pool42Part0381
    gPool2p42_pool42Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p42_pool42Part0510 : BasePool := (.node gPool2p42_pool42Part0254
    gPool2p42_pool42Part0509)

/-- Generated certificate root. -/
noncomputable def pool42 : BasePool := gPool2p42_pool42Part0510

theorem pool42_ok : poolValid 17 23 dirs17 dirs23 pool42 = true := by
  decide +kernel

end Sun273568.Quad.Geo2
