/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable2

/-! # Quad Geo Pool2p58 -/

@[expose] public section

namespace Sun273568.Quad.Geo2
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool58` for the quad geo pool2p58 case. -/
noncomputable abbrev gPool2p58_pool58_part_0000 : BasePool := (.leaf ⟨((-1955, 5474, 782), (1610,
    1357, -5474), (-5290, -1610, -1955)), 4, 5, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0001 : BasePool := (.leaf ⟨((-3145, -4840, 1040), (4760,
    -3295, -940), (1360, 340, 5695)), 1, 0, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0002 : BasePool := (.node gPool2p58_pool58_part_0000
    gPool2p58_pool58_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0003 : BasePool := (.leaf ⟨((3383, 2720, 3944), (-1760,
    -3785, 4120), (4456, -3560, -1367)), 1, 2, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0004 : BasePool := (.leaf ⟨((-289, 4652, 3560), (340,
    -3545,
    4660), (5848, 436, -95)), 1, 4, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0005 : BasePool := (.node gPool2p58_pool58_part_0003
    gPool2p58_pool58_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0006 : BasePool := (.node gPool2p58_pool58_part_0002
    gPool2p58_pool58_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0007 : BasePool := (.leaf ⟨((2615, -1720, -4960),
    (-3400, -4777, -136), (-4000, 2936, -3127)), 1, 5, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0008 : BasePool := (.leaf ⟨((4385, 3860, -520),
    (-2900, 2713, -4316), (-2600, 3484, 3937)), 1, 5, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0009 : BasePool := (.node gPool2p58_pool58_part_0007
    gPool2p58_pool58_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0010 : BasePool := (.leaf ⟨((-4415, -1004,
    -3728), (-2740, -3175, 4100), (-2720, 4828, 1921)), 1, 6, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0011 : BasePool := (.leaf ⟨((-4415, -3824,
    532), (-3040, 2945, -4060), (2380, -3332, -4199)), 1, 6, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0012 : BasePool := (.node gPool2p58_pool58_part_0010
    gPool2p58_pool58_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0013 : BasePool := (.node gPool2p58_pool58_part_0009
    gPool2p58_pool58_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0014 : BasePool := (.node gPool2p58_pool58_part_0006
    gPool2p58_pool58_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0015 : BasePool := (.leaf ⟨((935, -5644, 1292), (5260,
    1375,
    2200), (-2420, 808, 5281)), 1, 6, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0016 : BasePool := (.leaf ⟨((-1865, 5560, -80), (3400,
    1207,
    4624), (4400, 1424, -3607)), 1, 6, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0017 : BasePool := (.node gPool2p58_pool58_part_0015
    gPool2p58_pool58_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0018 : BasePool := (.leaf ⟨((-2975, 5032, -476), (3400,
    2401, 4132), (3740, 1820, -4135)), 1, 6, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0019 : BasePool := (.leaf ⟨((5159,
    1700, 2212), (2788, -2975, -4216), (-100, 4760, -3425)), 2, 2, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0020 : BasePool := (.node gPool2p58_pool58_part_0018
    gPool2p58_pool58_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0021 : BasePool := (.node gPool2p58_pool58_part_0017
    gPool2p58_pool58_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0022 : BasePool := (.leaf ⟨((2111, 5420, -752), (4748,
    -2215, -2636), (-2720, 340, -5185)), 2, 2, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0023 : BasePool := (.leaf ⟨((737,
    -4420, 3784), (5380, -935, -2140), (2216, 3740, 3937)), 2, 3, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0024 : BasePool := (.node gPool2p58_pool58_part_0022
    gPool2p58_pool58_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0025 : BasePool := (.leaf ⟨((-863,
    -4760, -3316), (-3080, -2465, 4340), (-4916, 2380, -2137)), 2, 3, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0026 : BasePool := (.leaf ⟨((-3145,
    4760, 1360), (3736, 1225, 4352), (3248, 3200, -3689)), 2, 3, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0027 : BasePool := (.node gPool2p58_pool58_part_0025
    gPool2p58_pool58_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0028 : BasePool := (.node gPool2p58_pool58_part_0024
    gPool2p58_pool58_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0029 : BasePool := (.node gPool2p58_pool58_part_0021
    gPool2p58_pool58_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0030 : BasePool := (.node gPool2p58_pool58_part_0014
    gPool2p58_pool58_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0031 : BasePool := (.leaf ⟨((-2719, 1892, 4840), (3740,
    4505, 340), (-3608, 3244, -3295)), 2, 4, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0032 : BasePool := (.leaf ⟨((359, -5812, 700), (-5420,
    -65,
    2240), (-2212, -784, -5375)), 2, 4, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0033 : BasePool := (.node gPool2p58_pool58_part_0031
    gPool2p58_pool58_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0034 : BasePool := (.leaf ⟨((1225, -4352, -3736), (3200,
    3689, -3248), (4760, -1360, 3145)), 2, 5, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0035 : BasePool := (.leaf ⟨((4505, -2788, -2516), (-3460,
    -4609, -1088), (-1460, 2320, -5185)), 2, 6, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0036 : BasePool := (.node gPool2p58_pool58_part_0034
    gPool2p58_pool58_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0037 : BasePool := (.node gPool2p58_pool58_part_0033
    gPool2p58_pool58_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0038 : BasePool := (.leaf ⟨((-385, 5600, -1700), (-5840,
    -257, 476), (380, 1724, 5593)), 2, 6, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0039 : BasePool := (.leaf ⟨((-65, 5680, 1460), (-5120,
    -767,
    2756), (2860, -1244, 4967)), 2, 6, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0040 : BasePool := (.node gPool2p58_pool58_part_0038
    gPool2p58_pool58_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0041 : BasePool := (.leaf ⟨((2215, -3860, -3820), (-5420,
    -1313, -1816), (340, 4216, -4063)), 2, 6, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0042 : BasePool := (.leaf ⟨((1943, -5360, 1376), (2320,
    -535, -5360), (5024, 2320, 1943)), 3, 3, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0043 : BasePool := (.node gPool2p58_pool58_part_0041
    gPool2p58_pool58_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0044 : BasePool := (.node gPool2p58_pool58_part_0040
    gPool2p58_pool58_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0045 : BasePool := (.node gPool2p58_pool58_part_0037
    gPool2p58_pool58_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0046 : BasePool := (.leaf ⟨((1481, 4792, -3040), (-1720,
    -2615, -4960), (-5408, 2144, 745)), 3, 4,
    13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0047 : BasePool := (.leaf ⟨((-1433, 4844, 2980), (5644,
    833,
    1360), (700, 3200, -4865)), 3, 4, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0048 : BasePool := (.node gPool2p58_pool58_part_0046
    gPool2p58_pool58_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0049 : BasePool := (.leaf ⟨((-865, 5800, -100), (-5800,
    -863, 116), (100, 116, 5863)), 3, 5, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0050 : BasePool := (.leaf ⟨((-65, -5044, 2992), (2860,
    2585,
    4420), (-5120, 1508, 2431)), 3, 6, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0051 : BasePool := (.node gPool2p58_pool58_part_0049
    gPool2p58_pool58_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0052 : BasePool := (.node gPool2p58_pool58_part_0048
    gPool2p58_pool58_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0053 : BasePool := (.leaf ⟨((-4385, -3400, 1900), (-3880,
    4063, -1684), (-340, -2516, -5287)), 3, 6, 2,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0054 : BasePool := (.leaf ⟨((-2585, -4420, 2860), (-4420,
    3553, 1496), (-2860, -1496, -4897)), 3, 6, 2,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0055 : BasePool := (.node gPool2p58_pool58_part_0053
    gPool2p58_pool58_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0056 : BasePool := (.leaf ⟨((-865, 3400, 4700), (3560,
    4063,
    -2284), (-4580, 2516, -2663)), 3, 6, 3,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0057 : BasePool := (.leaf ⟨((4415, 3136, 2252), (560,
    -3905,
    4340), (3820, -3052, -3239)), 3, 6, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0058 : BasePool := (.node gPool2p58_pool58_part_0056
    gPool2p58_pool58_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0059 : BasePool := (.node gPool2p58_pool58_part_0055
    gPool2p58_pool58_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0060 : BasePool := (.node gPool2p58_pool58_part_0052
    gPool2p58_pool58_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0061 : BasePool := (.node gPool2p58_pool58_part_0045
    gPool2p58_pool58_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0062 : BasePool := (.node gPool2p58_pool58_part_0030
    gPool2p58_pool58_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0063 : BasePool := (.leaf ⟨((65, -3668, -4576), (2380,
    4199,
    -3332), (5360,
    -1820, 1535)), 3, 6, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0064 : BasePool := (.leaf ⟨((-457, -1760, -5576), (-2720,
    5015, -1360), (5176, 2480,
    -1207)), 4, 2, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0065 : BasePool := (.node gPool2p58_pool58_part_0063
    gPool2p58_pool58_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0066 : BasePool := (.leaf ⟨((2327, -5120, -1664), (5120,
    2665, -1040), (1664,
    -1040, 5527)), 4, 2, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0067 : BasePool := (.leaf ⟨((1855, -3040, -4660), (2416,
    4865, -2212), (5012, -1220,
    2791)), 4, 2, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0068 : BasePool := (.node gPool2p58_pool58_part_0066
    gPool2p58_pool58_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0069 : BasePool := (.node gPool2p58_pool58_part_0065
    gPool2p58_pool58_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0070 : BasePool := (.leaf ⟨((-3367, -4580, 1444), (-1820,
    -415, -5560),
    (4444, -3640, -1183)), 4, 2, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0071 : BasePool := (.leaf ⟨((2465, -4340, -3080), (-5236,
    -2585, -548),
    (-952, 2980, -4961)), 4, 2, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0072 : BasePool := (.node gPool2p58_pool58_part_0070
    gPool2p58_pool58_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0073 : BasePool := (.leaf ⟨((3175, 3260, -3700), (4924,
    -2335,
    2168), (-268, -4280, -4001)), 4, 3, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0074 : BasePool := (.leaf ⟨((-4865, -3040, 1220), (-2416,
    1855,
    -5012), (2212, -4660, -2791)), 4, 3, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0075 : BasePool := (.node gPool2p58_pool58_part_0073
    gPool2p58_pool58_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0076 : BasePool := (.node gPool2p58_pool58_part_0072
    gPool2p58_pool58_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0077 : BasePool := (.node gPool2p58_pool58_part_0069
    gPool2p58_pool58_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0078 : BasePool := (.leaf ⟨((2359, -3712,
    -3880), (-3200, -4375, 2240), (-4312, 1216, -3785)), 4, 4, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0079 : BasePool := (.leaf ⟨((-1705, 4840,
    -2840), (-2728, 1879, 4840), (4904, 2728, 1705)), 4, 4, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0080 : BasePool := (.node gPool2p58_pool58_part_0078
    gPool2p58_pool58_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0081 : BasePool := (.leaf ⟨((5375, 784,
    2212), (-2240, 65, 5420), (700, -5812, 359)), 4, 5, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0082 : BasePool := (.leaf ⟨((-5015, -544, -2992),
    (1760, -5225, -2000), (-2480, -2608, 4631)), 4, 5, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0083 : BasePool := (.node gPool2p58_pool58_part_0081
    gPool2p58_pool58_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0084 : BasePool := (.node gPool2p58_pool58_part_0080
    gPool2p58_pool58_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0085 : BasePool := (.leaf ⟨((1825,
    -1624, -5332), (4760, -2465, 2380), (-2900, -5068, 551)), 4, 5, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0086 : BasePool := (.leaf ⟨((-425,
    -5224, -2632), (4760, 1225, -3200), (3400, -2368, 4151)), 4, 5, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0087 : BasePool := (.node gPool2p58_pool58_part_0085
    gPool2p58_pool58_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0088 : BasePool := (.leaf ⟨((-5185, -2240, -1580),
    (-1360,
    -833, 5644), (-2380, 5356, 217)), 4, 6, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0089 : BasePool := (.leaf ⟨((-2465, -1624, -5068), (4760,
    1825, -2900), (2380, -5332, 551)), 4, 6, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0090 : BasePool := (.node gPool2p58_pool58_part_0088
    gPool2p58_pool58_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0091 : BasePool := (.node gPool2p58_pool58_part_0087
    gPool2p58_pool58_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0092 : BasePool := (.node gPool2p58_pool58_part_0084
    gPool2p58_pool58_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0093 : BasePool := (.node gPool2p58_pool58_part_0077
    gPool2p58_pool58_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0094 : BasePool := (.leaf ⟨((745, 3040, -4960), (544,
    -5015,
    -2992), (-5792, -80, -919)), 2,
    3, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0095 : BasePool := (.leaf ⟨((5081, 2380, 1708), (-1708,
    5185, -2144), (-2380, 1360, 5185)), 4, 2, 2,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0096 : BasePool := (.node gPool2p58_pool58_part_0094
    gPool2p58_pool58_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0097 : BasePool := (.leaf ⟨((1535, 3460, 4480), (4636,
    1895,
    -3052), (-3248, 4340, -2239)), 4, 2, 5,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0098 : BasePool := (.leaf ⟨((3383, -2720, -3944), (1760,
    -3785, 4120), (-4456, -3560, -1367)), 4, 3, 5,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0099 : BasePool := (.node gPool2p58_pool58_part_0097
    gPool2p58_pool58_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0100 : BasePool := (.node gPool2p58_pool58_part_0096
    gPool2p58_pool58_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0101 : BasePool := (.leaf ⟨((4825, -700, 3260), (3332,
    799,
    -4760), (124, 5768, 1055)), 4,
    4, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0102 : BasePool := (.leaf ⟨((-2777, -4564, 2420), (5164,
    -2527, 1160), (140, 2680, 5215)), 4, 4, 16,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0103 : BasePool := (.node gPool2p58_pool58_part_0101
    gPool2p58_pool58_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0104 : BasePool := (.leaf ⟨((-4993, -80, -3076), (-1760,
    -4735, 2980), (-2524, 3460, 4007)), 3, 3,
    12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0105 : BasePool := (.leaf ⟨((4631, 2480, 2608), (2992,
    -5015, -544), (2000, 1760, -5225)), 2, 2, 15,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0106 : BasePool := (.node gPool2p58_pool58_part_0104
    gPool2p58_pool58_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0107 : BasePool := (.node gPool2p58_pool58_part_0103
    gPool2p58_pool58_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0108 : BasePool := (.node gPool2p58_pool58_part_0100
    gPool2p58_pool58_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0109 : BasePool := (.leaf ⟨((-2135, 2200, 5000), (4760,
    3383, 544), (-2680, 4256,
    -3017)), 2, 5, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0110 : BasePool := (.leaf ⟨((-1985, 5420, -1040), (-2060,
    -1753, -5204), (-5120, -1396,
    2497)), 3, 5, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0111 : BasePool := (.node gPool2p58_pool58_part_0109
    gPool2p58_pool58_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0112 : BasePool := (.leaf ⟨((2665, -3472, 3904), (4720,
    3479, -128), (-2240, 3200,
    4375)), 3, 5, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0113 : BasePool := (.leaf ⟨((-5785, 220, 940), (-740,
    2657,
    -5176), (-620, -5224, -2593)),
    4, 6, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0114 : BasePool := (.node gPool2p58_pool58_part_0112
    gPool2p58_pool58_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0115 : BasePool := (.node gPool2p58_pool58_part_0111
    gPool2p58_pool58_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0116 : BasePool := (.leaf ⟨((2135, 4760, 2680), (4184,
    425,
    -4088), (-3512, 3400,
    -3241)), 2, 2, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0117 : BasePool := (.leaf ⟨((3239, 1348, 4700), (-3140,
    4895, 760), (-3748, -2936, 3425)),
    3, 4, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0118 : BasePool := (.node gPool2p58_pool58_part_0116
    gPool2p58_pool58_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0119 : BasePool := (.leaf ⟨((4903, 380, -3196), (-2140,
    4735, -2720), (2404, 3440, 4097)),
    4, 2, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0120 : BasePool := (.leaf ⟨((-3607, -80, 4624), (-4400,
    1865, -3400), (-1424, -5560, -1207)), 4, 2,
    4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0121 : BasePool := (.node gPool2p58_pool58_part_0119
    gPool2p58_pool58_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0122 : BasePool := (.node gPool2p58_pool58_part_0118
    gPool2p58_pool58_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0123 : BasePool := (.node gPool2p58_pool58_part_0115
    gPool2p58_pool58_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0124 : BasePool := (.node gPool2p58_pool58_part_0108
    gPool2p58_pool58_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0125 : BasePool := (.node gPool2p58_pool58_part_0093
    gPool2p58_pool58_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0126 : BasePool := (.node gPool2p58_pool58_part_0062
    gPool2p58_pool58_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0127 : BasePool := (.leaf ⟨((-2249, -1768, 5120), (4840,
    -3145, 1040), (2432, 4624, 2665)), 4, 4, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0128 : BasePool := (.leaf ⟨((5665, 1388, 616), (980,
    -5159,
    2612), (1160, -2420, -5215)), 3, 6, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0129 : BasePool := (.node gPool2p58_pool58_part_0127
    gPool2p58_pool58_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0130 : BasePool := (.leaf ⟨((1705, -3944, 3992), (4840,
    3145,
    1040), (-2840, 2992, 4169)), 2, 6, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0131 : BasePool := (.leaf ⟨((1895, 340, -5540), (5548,
    -289,
    1880),
    (-164, -5848, -415)), 4, 4, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0132 : BasePool := (.node gPool2p58_pool58_part_0130
    gPool2p58_pool58_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0133 : BasePool := (.node gPool2p58_pool58_part_0129
    gPool2p58_pool58_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0134 : BasePool := (.leaf ⟨((-5635, 1150, 1150), (-230,
    -4669,
    3542), (1610, 3358, 4531)), 4, 6, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0135 : BasePool := (.leaf ⟨((1869, -3690, -4158), (-5130,
    -2835, 210),
    (-2142, 3570, -4131)), 0, 2, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0136 : BasePool := (.node gPool2p58_pool58_part_0134
    gPool2p58_pool58_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0137 : BasePool := (.leaf ⟨((-1985, -1424, -5332),
    (-4960,
    2945,
    1060), (2420, 4868, -2201)), 2, 5, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0138 : BasePool := (.leaf ⟨((5185, -2320, 1460), (-2720,
    -3967, 3356),
    (-340, -3644, -4583)), 4, 6, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0139 : BasePool := (.node gPool2p58_pool58_part_0137
    gPool2p58_pool58_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0140 : BasePool := (.node gPool2p58_pool58_part_0136
    gPool2p58_pool58_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0141 : BasePool := (.node gPool2p58_pool58_part_0133
    gPool2p58_pool58_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0142 : BasePool := (.leaf ⟨((-535, -5680, -1360),
    (-1360, -1207, 5576), (-5680, 824, -1207)), 1, 6, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0143 : BasePool := (.leaf ⟨((4415, -3040, -2380),
    (-560, 3073, -4964), (3820, 3964, 2023)), 1, 6, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0144 : BasePool := (.node gPool2p58_pool58_part_0142
    gPool2p58_pool58_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0145 : BasePool := (.leaf ⟨((665, 5780, -740),
    (-5620, 833, 1456), (1540, 544, 5633)), 2, 6, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0146 : BasePool := (.leaf ⟨((3785, 2240, 3880), (4480,
    -1847, -3304), (-40, 5096, -2903)), 2, 6, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0147 : BasePool := (.node gPool2p58_pool58_part_0145
    gPool2p58_pool58_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0148 : BasePool := (.node gPool2p58_pool58_part_0144
    gPool2p58_pool58_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0149 : BasePool := (.leaf ⟨((-4063, -2516,
    -3400), (-2284, -2663, 4700), (-3560, 4580, 865)), 3, 4, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0150 : BasePool := (.leaf ⟨((2359, -4312,
    -3200), (-3880, -3785, 2240), (-3712, 1216, -4375)), 3, 4, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0151 : BasePool := (.node gPool2p58_pool58_part_0149
    gPool2p58_pool58_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0152 : BasePool := (.leaf ⟨((-865,
    -4700, -3400), (4580, -2663, 2516), (-3560, -2284, 4063)), 3, 5, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0153 : BasePool := (.leaf ⟨((-1985, 1424,
    5332), (4960, 2945, 1060), (-2420, 4868, -2201)), 3, 5, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0154 : BasePool := (.node gPool2p58_pool58_part_0152
    gPool2p58_pool58_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0155 : BasePool := (.node gPool2p58_pool58_part_0151
    gPool2p58_pool58_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0156 : BasePool := (.node gPool2p58_pool58_part_0148
    gPool2p58_pool58_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0157 : BasePool := (.node gPool2p58_pool58_part_0141
    gPool2p58_pool58_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0158 : BasePool := (.leaf ⟨((-65, -5680, -1460), (5120,
    -767, 2756), (-2860, -1244, 4967)), 3, 6, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0159 : BasePool := (.leaf ⟨((1985, -5492, 544), (5420,
    1831,
    -1292), (1040, 940, 5695)), 4, 5, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0160 : BasePool := (.node gPool2p58_pool58_part_0158
    gPool2p58_pool58_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0161 : BasePool := (.leaf ⟨((3785, 4480, 40), (2240,
    -1847,
    -5096), (-3880, 3304, -2903)), 4, 5, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0162 : BasePool := (.leaf ⟨((-935, -5380, -2140), (4420,
    737, -3784), (3740, -2216, 3937)), 4, 5, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0163 : BasePool := (.node gPool2p58_pool58_part_0161
    gPool2p58_pool58_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0164 : BasePool := (.node gPool2p58_pool58_part_0160
    gPool2p58_pool58_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0165 : BasePool := (.leaf ⟨((-4417, 140, -3856), (3820,
    985,
    -4340), (544, -5780, -833)), 1, 2, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0166 : BasePool := (.leaf ⟨((-3785, -2240, -3880), (1216,
    4375, -3712), (4312, -3200, -2359)), 2, 2, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0167 : BasePool := (.node gPool2p58_pool58_part_0165
    gPool2p58_pool58_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0168 : BasePool := (.leaf ⟨((5695, -1360, -340), (-1376,
    -5695, -268), (-268, 340, -5849)), 4, 2, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0169 : BasePool := (.leaf ⟨((425, 5576, -1768), (3400,
    1207,
    4624), (4760, -1360, -3145)), 1, 6, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0170 : BasePool := (.node gPool2p58_pool58_part_0168
    gPool2p58_pool58_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0171 : BasePool := (.node gPool2p58_pool58_part_0167
    gPool2p58_pool58_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0172 : BasePool := (.node gPool2p58_pool58_part_0164
    gPool2p58_pool58_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0173 : BasePool := (.leaf ⟨((-4419, 3042, 2370), (1458,
    -2019, 5310), (3570, 4590, 765)), 0,
    4, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0174 : BasePool := (.leaf ⟨((-1629, -522, 5610), (3978,
    4029, 1530), (-3990, 4230, -765)), 0, 1, 1,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0175 : BasePool := (.node gPool2p58_pool58_part_0173
    gPool2p58_pool58_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0176 : BasePool := (.leaf ⟨((3479, 3200, 3472), (128,
    -4375,
    3904), (4720, -2240, -2665)), 2, 2, 8,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0177 : BasePool := (.leaf ⟨((-1943, 4624, -3040), (3824,
    -1207, -4280), (-4000, -3400, -2615)), 2, 4, 2,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0178 : BasePool := (.node gPool2p58_pool58_part_0176
    gPool2p58_pool58_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0179 : BasePool := (.node gPool2p58_pool58_part_0175
    gPool2p58_pool58_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0180 : BasePool := (.leaf ⟨((-745, 3040, -4960), (-5408,
    1481, 1720), (2144, 4792, 2615)),
    3, 1, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0181 : BasePool := (.leaf ⟨((3689, 4480, 848), (4352,
    -3785,
    1064), (1360, -40, -5705)), 3, 3, 17,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0182 : BasePool := (.node gPool2p58_pool58_part_0180
    gPool2p58_pool58_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0183 : BasePool := (.leaf ⟨((-425, 4184, -4088), (4760,
    -2135, -2680), (-3400, -3512, -3241)), 3, 5,
    17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0184 : BasePool := (.leaf ⟨((-5185, -224, 2732), (-1360,
    -4865, -2980), (2380, -3268, 4249)), 3, 6, 17,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0185 : BasePool := (.node gPool2p58_pool58_part_0183
    gPool2p58_pool58_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0186 : BasePool := (.node gPool2p58_pool58_part_0182
    gPool2p58_pool58_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0187 : BasePool := (.node gPool2p58_pool58_part_0179
    gPool2p58_pool58_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0188 : BasePool := (.node gPool2p58_pool58_part_0172
    gPool2p58_pool58_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0189 : BasePool := (.node gPool2p58_pool58_part_0157
    gPool2p58_pool58_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0190 : BasePool := (.leaf ⟨((-961, 3700, -4448), (4652,
    3175, 1636),
    (3440, -3260, -3455)), 4, 2, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0191 : BasePool := (.leaf ⟨((-3479, -4720, 128), (3472,
    -2665, -3904),
    (3200, -2240, 4375)), 4, 2, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0192 : BasePool := (.node gPool2p58_pool58_part_0190
    gPool2p58_pool58_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0193 : BasePool := (.leaf ⟨((-4961, 548, 3080), (-2980,
    -2585,
    -4340), (952, -5236, 2465)), 4, 4, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0194 : BasePool := (.leaf ⟨((-865, 5464, 1948), (3560,
    -1055, 4540),
    (4580, 1852, -3161)), 4, 6, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0195 : BasePool := (.node gPool2p58_pool58_part_0193
    gPool2p58_pool58_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0196 : BasePool := (.node gPool2p58_pool58_part_0192
    gPool2p58_pool58_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0197 : BasePool := (.leaf ⟨((4895, 2968, 1276), (-2840,
    2849,
    4268), (1540, -4180, 3815)), 4, 6, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0198 : BasePool := (.leaf ⟨((3059, 2438, -4370), (4738,
    -3059, 1610),
    (-1610, -4370, -3565)), 2, 4, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0199 : BasePool := (.node gPool2p58_pool58_part_0197
    gPool2p58_pool58_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0200 : BasePool := (.leaf ⟨((737, 3784, -4420), (-2216,
    -3937,
    -3740), (-5380, 2140, 935)), 3, 4, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0201 : BasePool := (.leaf ⟨((2465, 4760, 2380), (-3080,
    -863, 4916),
    (4340, -3316, 2137)), 2, 5, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0202 : BasePool := (.node gPool2p58_pool58_part_0200
    gPool2p58_pool58_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0203 : BasePool := (.node gPool2p58_pool58_part_0199
    gPool2p58_pool58_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0204 : BasePool := (.node gPool2p58_pool58_part_0196
    gPool2p58_pool58_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0205 : BasePool := (.leaf ⟨((2431, 2992, -4420),
    (1600, 4225, 3740), (5092, -2756, 935)), 2, 4, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0206 : BasePool := (.leaf ⟨((1207, -1360, 5576), (-5680,
    535, 1360), (-824, -5680, -1207)), 4, 2, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0207 : BasePool := (.node gPool2p58_pool58_part_0205
    gPool2p58_pool58_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0208 : BasePool := (.leaf ⟨((935, 340, 5780), (-3796,
    -4385, 872), (4372, -3880, -479)), 3, 2, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0209 : BasePool := (.leaf ⟨((-5065, 1160, -2720), (-2936,
    -2615,
    4352), (-352, 5120, 2839)), 2, 2, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0210 : BasePool := (.node gPool2p58_pool58_part_0208
    gPool2p58_pool58_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0211 : BasePool := (.node gPool2p58_pool58_part_0207
    gPool2p58_pool58_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0212 : BasePool := (.leaf ⟨((-2849, -2840, 4268), (2968,
    -4895, -1276), (4180, 1540, 3815)), 2, 2, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0213 : BasePool := (.leaf ⟨((2335, 3460, -4120), (3196,
    -4505,
    -1972), (-4328, -1460, -3679)), 2, 2, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0214 : BasePool := (.node gPool2p58_pool58_part_0212
    gPool2p58_pool58_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0215 : BasePool := (.leaf ⟨((2945, -1060, 4960), (4,
    -5735,
    -1228), (5072, 620, -2879)), 2, 2, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0216 : BasePool := (.leaf ⟨((-1921, -5380, -1328), (4828,
    -935,
    -3196), (2720, -2140, 4735)), 2, 2, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0217 : BasePool := (.node gPool2p58_pool58_part_0215
    gPool2p58_pool58_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0218 : BasePool := (.node gPool2p58_pool58_part_0214
    gPool2p58_pool58_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0219 : BasePool := (.node gPool2p58_pool58_part_0211
    gPool2p58_pool58_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0220 : BasePool := (.node gPool2p58_pool58_part_0204
    gPool2p58_pool58_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0221 : BasePool := (.leaf ⟨((1559,
    -1360, 5488), (4912, 3145, -616), (-2800, 4760, 1975)), 2, 3, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0222 : BasePool := (.leaf ⟨((-5833, -280,
    544), (280, 3415, 4760), (-544, 4760, -3383)), 2, 3, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0223 : BasePool := (.node gPool2p58_pool58_part_0221
    gPool2p58_pool58_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0224 : BasePool := (.leaf ⟨((3943, -4340,
    -124), (4340, 3935, 280), (-124, -280, 5857)), 2, 3, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0225 : BasePool := (.leaf ⟨((-2329, 5372, 340),
    (-5380, -2335, 40), (172, -296, 5855)), 2, 4, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0226 : BasePool := (.node gPool2p58_pool58_part_0224
    gPool2p58_pool58_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0227 : BasePool := (.node gPool2p58_pool58_part_0223
    gPool2p58_pool58_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0228 : BasePool := (.leaf ⟨((-865, 4700,
    3400), (-4580, -2663, 2516), (3560, -2284, 4063)), 2, 5, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0229 : BasePool := (.leaf ⟨((-2905, -4444,
    -2492), (3460, 385, -4720), (3740, -3808, 2431)), 2, 5, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0230 : BasePool := (.node gPool2p58_pool58_part_0228
    gPool2p58_pool58_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0231 : BasePool := (.leaf ⟨((217, -2380,
    5356), (-1580, -5185, -2240), (5644, -1360, -833)), 3, 2, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0232 : BasePool := (.leaf ⟨((289, -2452, 5320),
    (-5780, -985, -140), (952, -5236, -2465)), 3, 4, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0233 : BasePool := (.node gPool2p58_pool58_part_0231
    gPool2p58_pool58_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0234 : BasePool := (.node gPool2p58_pool58_part_0230
    gPool2p58_pool58_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0235 : BasePool := (.node gPool2p58_pool58_part_0227
    gPool2p58_pool58_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0236 : BasePool := (.leaf ⟨((3145, -4912, 616), (1360,
    1559,
    5488), (-4760, -2800, 1975)), 3, 6, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0237 : BasePool := (.leaf ⟨((5479,
    -1372, 1580), (700, 5375, 2240), (-1972, -1904, 5185)), 4, 4, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0238 : BasePool := (.node gPool2p58_pool58_part_0236
    gPool2p58_pool58_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0239 : BasePool := (.leaf ⟨((-5273,
    964, -2380), (-2564, -2273, 4760), (-140, 5320, 2465)), 2, 4, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0240 : BasePool := (.leaf ⟨((-1631, -3400,
    4492), (-3592, -2975, -3556), (4340, -3740, -1255)), 3, 2, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0241 : BasePool := (.node gPool2p58_pool58_part_0239
    gPool2p58_pool58_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0242 : BasePool := (.node gPool2p58_pool58_part_0238
    gPool2p58_pool58_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0243 : BasePool := (.leaf ⟨((-1921, 2980, -4672), (-5372,
    -2215, 796), (-1360, 4540, 3455)), 3, 3, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0244 : BasePool := (.leaf ⟨((-1895, -3460, 4340), (4636,
    1535, 3248), (-3052, 4480, 2239)), 4, 2, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0245 : BasePool := (.node gPool2p58_pool58_part_0243
    gPool2p58_pool58_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0246 : BasePool := (.leaf ⟨((863, -5684, -1160), (-5684,
    -1063, 980), (-1160, 980, -5665)), 4, 4, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0247 : BasePool := (.leaf ⟨((2023, 236, -5500), (5236,
    1727,
    2000), (1700, -5600, 385)), 4, 4, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0248 : BasePool := (.node gPool2p58_pool58_part_0246
    gPool2p58_pool58_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0249 : BasePool := (.node gPool2p58_pool58_part_0245
    gPool2p58_pool58_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0250 : BasePool := (.node gPool2p58_pool58_part_0242
    gPool2p58_pool58_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0251 : BasePool := (.node gPool2p58_pool58_part_0235
    gPool2p58_pool58_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0252 : BasePool := (.node gPool2p58_pool58_part_0220
    gPool2p58_pool58_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0253 : BasePool := (.node gPool2p58_pool58_part_0189
    gPool2p58_pool58_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0254 : BasePool := (.node gPool2p58_pool58_part_0126
    gPool2p58_pool58_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0255 : BasePool := (.leaf ⟨((-3073, 560, -4964), (3040,
    -4415, -2380),
    (-3964, -3820, 2023)), 2, 2, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0256 : BasePool := (.leaf ⟨((5215, 1160, 2420), (616,
    -5665,
    1388), (2612,
    -980, -5159)), 4, 2, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0257 : BasePool := (.node gPool2p58_pool58_part_0255
    gPool2p58_pool58_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0258 : BasePool := (.leaf ⟨((4505, -3196, 1972), (3140,
    4895, 760), (-2060,
    472, 5471)), 2, 5, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0259 : BasePool := (.leaf ⟨((2975, 2788, -4216), (1700,
    -5159, -2212), (-4760, -100,
    -3425)), 3, 5, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0260 : BasePool := (.node gPool2p58_pool58_part_0258
    gPool2p58_pool58_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0261 : BasePool := (.node gPool2p58_pool58_part_0257
    gPool2p58_pool58_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0262 : BasePool := (.leaf ⟨((-1921, -4672, 2980), (-1360,
    3455, 4540),
    (-5372, 796, -2215)), 2, 4, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0263 : BasePool := (.leaf ⟨((-1601, -3532, 4400), (340,
    4505, 3740), (-5632,
    1276, -1025)), 4, 4, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0264 : BasePool := (.node gPool2p58_pool58_part_0262
    gPool2p58_pool58_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0265 : BasePool := (.leaf ⟨((-765, 5178, -2646), (5610,
    -45,
    -1710), (-1530,
    -2754, -4947)), 0, 5, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0266 : BasePool := (.leaf ⟨((-2585, 5260, -220), (2356,
    1375, 5192), (4708, 2200,
    -2719)), 2, 3, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0267 : BasePool := (.node gPool2p58_pool58_part_0265
    gPool2p58_pool58_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0268 : BasePool := (.node gPool2p58_pool58_part_0264
    gPool2p58_pool58_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0269 : BasePool := (.node gPool2p58_pool58_part_0261
    gPool2p58_pool58_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0270 : BasePool := (.leaf ⟨((-385, -1700, 5600), (380,
    5593,
    1724), (-5840, 476, -257)), 3, 5, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0271 : BasePool := (.leaf ⟨((-407, 560, -5824), (-560,
    -5815, -520),
    (-5824, 520, 457)), 4, 3, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0272 : BasePool := (.node gPool2p58_pool58_part_0270
    gPool2p58_pool58_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0273 : BasePool := (.leaf ⟨((-5033, -2056, -2200),
    (-2744,
    1367, 5000),
    (-1240, 5320, -2135)), 4, 4, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0274 : BasePool := (.leaf ⟨((3295, 3608, 3244), (-4840,
    2719, 1892), (-340,
    -3740, 4505)), 3, 5, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0275 : BasePool := (.node gPool2p58_pool58_part_0273
    gPool2p58_pool58_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0276 : BasePool := (.node gPool2p58_pool58_part_0272
    gPool2p58_pool58_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0277 : BasePool := (.leaf ⟨((4639, -3460, -952), (-1148,
    -2905,
    4964), (-3400, -3740, -2975)), 4, 3, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0278 : BasePool := (.leaf ⟨((-3455, -4540, -1360), (-796,
    2215,
    -5372), (4672, -2980, -1921)), 4, 3, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0279 : BasePool := (.node gPool2p58_pool58_part_0277
    gPool2p58_pool58_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0280 : BasePool := (.leaf ⟨((-4865, 2980, 1360), (-3268,
    -4249, -2380), (-224, -2732, 5185)), 1, 1, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0281 : BasePool := (.leaf ⟨((2359, 3712, 3880), (3200,
    -4375,
    2240), (4312, 1216, -3785)), 1, 1, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0282 : BasePool := (.node gPool2p58_pool58_part_0280
    gPool2p58_pool58_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0283 : BasePool := (.node gPool2p58_pool58_part_0279
    gPool2p58_pool58_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0284 : BasePool := (.node gPool2p58_pool58_part_0276
    gPool2p58_pool58_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0285 : BasePool := (.node gPool2p58_pool58_part_0269
    gPool2p58_pool58_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0286 : BasePool := (.leaf ⟨((-4199,
    2380, -3332), (532, -4415, -3824), (-4060, -3040, 2945)), 1, 2, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0287 : BasePool := (.leaf ⟨((2497, 5296,
    -340), (704, -703, -5780), (-5260, 2420, -935)), 2, 1, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0288 : BasePool := (.node gPool2p58_pool58_part_0286
    gPool2p58_pool58_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0289 : BasePool := (.leaf ⟨((-3647, 4180,
    1904), (-2420, -3815, 3740), (3904, 1540, 4097)), 2, 2, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0290 : BasePool := (.leaf ⟨((3689, -4480, -848),
    (-4352, -3785, 1064), (-1360, -40, -5705)), 2, 2, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0291 : BasePool := (.node gPool2p58_pool58_part_0289
    gPool2p58_pool58_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0292 : BasePool := (.node gPool2p58_pool58_part_0288
    gPool2p58_pool58_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0293 : BasePool := (.leaf ⟨((919,
    -5792, 80), (4960, 745, -3040), (2992, 544, 5015)), 2, 4, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0294 : BasePool := (.leaf ⟨((2839, -4352,
    2720), (2560, 3895, 3560), (-4448, -536, 3785)), 2, 4, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0295 : BasePool := (.node gPool2p58_pool58_part_0293
    gPool2p58_pool58_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0296 : BasePool := (.leaf ⟨((1367, -4456,
    -3560), (3944, 3383, -2720), (4120, -1760, 3785)), 2, 4, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0297 : BasePool := (.leaf ⟨((-1129, 5728, 560),
    (5600, 1225, -1240), (-1328, 296, -5705)), 3, 1, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0298 : BasePool := (.node gPool2p58_pool58_part_0296
    gPool2p58_pool58_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0299 : BasePool := (.node gPool2p58_pool58_part_0295
    gPool2p58_pool58_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0300 : BasePool := (.node gPool2p58_pool58_part_0292
    gPool2p58_pool58_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0301 : BasePool := (.leaf ⟨((289,
    -5320, 2452), (952, 2465, 5236), (-5780, 140, 985)), 3, 2, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0302 : BasePool := (.leaf ⟨((3169, -4792,
    1180), (-1480, 415, 5660), (-4708, -3356, -985)), 3, 4, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0303 : BasePool := (.node gPool2p58_pool58_part_0301
    gPool2p58_pool58_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0304 : BasePool := (.leaf ⟨((-415, 5416,
    -2212), (5560, 1055, 1540), (1820, -1988, -5209)), 3, 5, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0305 : BasePool := (.leaf ⟨((-3607, 4624, -80),
    (1424, 1207, 5560), (4400, 3400, -1865)), 4, 1, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0306 : BasePool := (.node gPool2p58_pool58_part_0304
    gPool2p58_pool58_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0307 : BasePool := (.node gPool2p58_pool58_part_0303
    gPool2p58_pool58_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0308 : BasePool := (.leaf ⟨((-961, -4448,
    3700), (3440, -3455, -3260), (4652, 1636, 3175)), 4, 1, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0309 : BasePool := (.leaf ⟨((2215, -2980, -4540),
    (5372, 1921, 1360), (796, -4672, 3455)), 4, 1, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0310 : BasePool := (.node gPool2p58_pool58_part_0308
    gPool2p58_pool58_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0311 : BasePool := (.leaf ⟨((5185, -2380, -1360),
    (-2732, -4249, -2980), (224, 3268, -4865)), 4, 4, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0312 : BasePool := (.leaf ⟨((415, -4828, -3304), (4580,
    2329, -2828), (3640, -2380, 3935)), 4, 5, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0313 : BasePool := (.node gPool2p58_pool58_part_0311
    gPool2p58_pool58_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0314 : BasePool := (.node gPool2p58_pool58_part_0310
    gPool2p58_pool58_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0315 : BasePool := (.node gPool2p58_pool58_part_0307
    gPool2p58_pool58_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0316 : BasePool := (.node gPool2p58_pool58_part_0300
    gPool2p58_pool58_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0317 : BasePool := (.node gPool2p58_pool58_part_0285
    gPool2p58_pool58_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0318 : BasePool := (.leaf ⟨((-665, -4060, -4180), (2140,
    3743, -3976), (5420, -1976, 1057)), 4, 5, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0319 : BasePool := (.leaf ⟨((-2273, -4760, -2564), (5320,
    -2465, -140), (-964, -2380, 5273)), 1, 2, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0320 : BasePool := (.node gPool2p58_pool58_part_0318
    gPool2p58_pool58_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0321 : BasePool := (.leaf ⟨((-4583, -340, -3644), (1460,
    5185, -2320), (3356, -2720, -3967)), 3, 2, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0322 : BasePool := (.leaf ⟨((-4417, -2480, -2956), (3200,
    -4865, -700), (-2156, -2140, 5017)), 3, 2, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0323 : BasePool := (.node gPool2p58_pool58_part_0321
    gPool2p58_pool58_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0324 : BasePool := (.node gPool2p58_pool58_part_0320
    gPool2p58_pool58_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0325 : BasePool := (.leaf ⟨((-353, -796, 5800), (5596,
    -1753, 100), (1720, 5540, 865)), 3, 4, 8,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0326 : BasePool := (.leaf ⟨((1865, -3272, -4496), (1480,
    -4279, 3728), (-5360, -2320, -535)), 4, 5, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0327 : BasePool := (.node gPool2p58_pool58_part_0325
    gPool2p58_pool58_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0328 : BasePool := (.leaf ⟨((4385, -3560, -1580), (2600,
    4447, -2804), (2900, 1396, 4903)), 4, 5, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0329 : BasePool := (.leaf ⟨((1869, 4158, 3690), (2142,
    -4131, 3570), (5130, 210, -2835)), 0, 4, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0330 : BasePool := (.node gPool2p58_pool58_part_0328
    gPool2p58_pool58_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0331 : BasePool := (.node gPool2p58_pool58_part_0327
    gPool2p58_pool58_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0332 : BasePool := (.node gPool2p58_pool58_part_0324
    gPool2p58_pool58_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0333 : BasePool := (.leaf ⟨((4609, 2320, -2788), (-1088,
    5185, 2516), (3460, -1460, 4505)),
    2, 2, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0334 : BasePool := (.leaf ⟨((2215, 4748, -2636), (5420,
    -2111, 752), (-340, -2720, -5185)), 3, 5,
    11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0335 : BasePool := (.node gPool2p58_pool58_part_0333
    gPool2p58_pool58_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0336 : BasePool := (.leaf ⟨((-3415, 3640, -3080), (-280,
    -3935, -4340), (-4760, -2380, 2465)), 4,
    0, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0337 : BasePool := (.leaf ⟨((-1055, -1540, -5560),
    (-1988,
    -5209, 1820), (-5416, 2212, 415)), 4, 1,
    9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0338 : BasePool := (.node gPool2p58_pool58_part_0336
    gPool2p58_pool58_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0339 : BasePool := (.node gPool2p58_pool58_part_0335
    gPool2p58_pool58_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0340 : BasePool := (.leaf ⟨((2303, 2980, -4496), (5180,
    -2585, 940), (-1504, -4340,
    -3647)), 4, 2, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0341 : BasePool := (.leaf ⟨((-1855, 2416, -5012), (3040,
    4865, 1220), (4660, -2212,
    -2791)), 4, 5, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0342 : BasePool := (.node gPool2p58_pool58_part_0340
    gPool2p58_pool58_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0343 : BasePool := (.leaf ⟨((5757, -810, -774), (774,
    5805,
    -318), (810, 210,
    5805)), 0, 2, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0344 : BasePool := (.leaf ⟨((1481, -4792, -3040), (1720,
    -2615, 4960), (-5408, -2144,
    745)), 1, 1, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0345 : BasePool := (.node gPool2p58_pool58_part_0343
    gPool2p58_pool58_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0346 : BasePool := (.node gPool2p58_pool58_part_0342
    gPool2p58_pool58_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0347 : BasePool := (.node gPool2p58_pool58_part_0339
    gPool2p58_pool58_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0348 : BasePool := (.node gPool2p58_pool58_part_0332
    gPool2p58_pool58_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0349 : BasePool := (.leaf ⟨((985, -5780, -140), (4340,
    833,
    -3856), (3820, 544, 4417)), 1, 5, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0350 : BasePool := (.leaf ⟨((2615, -1600, 5000), (-320,
    5527, 1936),
    (-5240, -1136, 2377)), 1, 5, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0351 : BasePool := (.node gPool2p58_pool58_part_0349
    gPool2p58_pool58_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0352 : BasePool := (.leaf ⟨((3895, -4328, -704), (3560,
    3671, -2872),
    (2560, 1480, 5065)), 1, 5, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0353 : BasePool := (.leaf ⟨((4415, -3136, 2252), (-560,
    -3905, -4340), (3820,
    3052, -3239)), 1, 5, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0354 : BasePool := (.node gPool2p58_pool58_part_0352
    gPool2p58_pool58_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0355 : BasePool := (.node gPool2p58_pool58_part_0351
    gPool2p58_pool58_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0356 : BasePool := (.leaf ⟨((65, 3668, -4576), (-2380,
    4199,
    3332),
    (5360, 1820, 1535)), 1, 5, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0357 : BasePool := (.leaf ⟨((-935, -5660, -1220), (-3740,
    -353, 4504),
    (-4420, 1496, -3553)), 1, 6, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0358 : BasePool := (.node gPool2p58_pool58_part_0356
    gPool2p58_pool58_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0359 : BasePool := (.leaf ⟨((-5537, 1720, 884), (-1240,
    -5215,
    2380), (1484, 2060, 5287)), 2, 2, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0360 : BasePool := (.leaf ⟨((4009, -4280, -88), (-2888,
    -2615, -4384),
    (3160, 3040, -3895)), 2, 2, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0361 : BasePool := (.node gPool2p58_pool58_part_0359
    gPool2p58_pool58_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0362 : BasePool := (.node gPool2p58_pool58_part_0358
    gPool2p58_pool58_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0363 : BasePool := (.node gPool2p58_pool58_part_0355
    gPool2p58_pool58_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0364 : BasePool := (.leaf ⟨((2377, -5000, -1936),
    (-5240, -2615, 320), (-1136, 1600, -5527)), 2, 3, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0365 : BasePool := (.leaf ⟨((-3073, -3040, 3964),
    (-560, -4415, -3820), (4964, -2380, 2023)), 2, 3, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0366 : BasePool := (.node gPool2p58_pool58_part_0364
    gPool2p58_pool58_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0367 : BasePool := (.leaf ⟨((-4447, 3560,
    1396), (-2600, -4385, 2900), (2804, 1580, 4903)), 2, 3, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0368 : BasePool := (.leaf ⟨((863, 4280, 3916),
    (4120, 2335, -3460), (-4084, 3260, -2663)), 2, 3, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0369 : BasePool := (.node gPool2p58_pool58_part_0367
    gPool2p58_pool58_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0370 : BasePool := (.node gPool2p58_pool58_part_0366
    gPool2p58_pool58_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0371 : BasePool := (.leaf ⟨((-2791,
    1220, -5012), (2212, -4865, -2416), (-4660, -3040, 1855)), 2, 3, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0372 : BasePool := (.leaf ⟨((-385,
    -5500, -2000), (-1700, 2023, -5236), (5600, 236, -1727)), 2, 5, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0373 : BasePool := (.node gPool2p58_pool58_part_0371
    gPool2p58_pool58_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0374 : BasePool := (.leaf ⟨((-5185, 2240, -1580), (1360,
    -833, -5644), (-2380, -5356, 217)), 2, 5, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0375 : BasePool := (.leaf ⟨((2945, 4868, -1424), (-1060,
    2201, 5332), (4960, -2420, 1985)), 2, 6, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0376 : BasePool := (.node gPool2p58_pool58_part_0374
    gPool2p58_pool58_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0377 : BasePool := (.node gPool2p58_pool58_part_0373
    gPool2p58_pool58_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0378 : BasePool := (.node gPool2p58_pool58_part_0370
    gPool2p58_pool58_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0379 : BasePool := (.node gPool2p58_pool58_part_0363
    gPool2p58_pool58_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0380 : BasePool := (.node gPool2p58_pool58_part_0348
    gPool2p58_pool58_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0381 : BasePool := (.node gPool2p58_pool58_part_0317
    gPool2p58_pool58_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0382 : BasePool := (.leaf ⟨((4265, -3976, -632), (3640,
    3415, 3080), (-1720,
    -2632, 4951)), 2, 6, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0383 : BasePool := (.leaf ⟨((5015, -3040, -80), (-2720,
    -4553, 2504), (-1360, -2104,
    -5303)), 2, 6, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0384 : BasePool := (.node gPool2p58_pool58_part_0382
    gPool2p58_pool58_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0385 : BasePool := (.leaf ⟨((-833, 5780, 544), (5620,
    665,
    1540), (1456, 740,
    -5633)), 3, 3, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0386 : BasePool := (.leaf ⟨((-2905, 4444, 2492), (-3460,
    385, -4720), (-3740, -3808,
    2431)), 3, 5, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0387 : BasePool := (.node gPool2p58_pool58_part_0385
    gPool2p58_pool58_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0388 : BasePool := (.node gPool2p58_pool58_part_0384
    gPool2p58_pool58_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0389 : BasePool := (.leaf ⟨((935, 5644, 1292), (-5260,
    1375,
    -2200),
    (-2420, -808, 5281)), 3, 5, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0390 : BasePool := (.leaf ⟨((2615, -4280, -3040), (3400,
    -1207, 4624),
    (-4000, -3824, 1943)), 3, 5, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0391 : BasePool := (.node gPool2p58_pool58_part_0389
    gPool2p58_pool58_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0392 : BasePool := (.leaf ⟨((4505, -2516, -2788), (-2060,
    1985,
    -5120), (3140, 4912, 641)), 3, 5, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0393 : BasePool := (.leaf ⟨((-1985, 1040, -5420), (5120,
    2497, -1396),
    (2060, -5204, -1753)), 3, 6, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0394 : BasePool := (.node gPool2p58_pool58_part_0392
    gPool2p58_pool58_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0395 : BasePool := (.node gPool2p58_pool58_part_0391
    gPool2p58_pool58_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0396 : BasePool := (.node gPool2p58_pool58_part_0388
    gPool2p58_pool58_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0397 : BasePool := (.leaf ⟨((4385, -3860, -520),
    (2900, 2713, 4316), (-2600, -3484, 3937)), 3, 6, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0398 : BasePool := (.leaf ⟨((-1631, 392, -5620), (5560,
    1055, -1540), (908, -5756, -665)), 4, 1, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0399 : BasePool := (.node gPool2p58_pool58_part_0397
    gPool2p58_pool58_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0400 : BasePool := (.leaf ⟨((-3905, 4340, 560), (2156,
    1255, 5308), (3808, 3740, -2431)), 4, 2, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0401 : BasePool := (.leaf ⟨((2111, -5420, -752), (-4748,
    -2215,
    2636), (-2720, -340, -5185)), 4, 2, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0402 : BasePool := (.node gPool2p58_pool58_part_0400
    gPool2p58_pool58_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0403 : BasePool := (.node gPool2p58_pool58_part_0399
    gPool2p58_pool58_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0404 : BasePool := (.leaf ⟨((1895, -164, 5548),
    (-5540, -415, 1880), (340, -5848, -289)), 4, 5, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0405 : BasePool := (.leaf ⟨((-1535, 3332, -4576), (1820,
    -4199, -3668), (-5360, -2380, 65)), 4, 6, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0406 : BasePool := (.node gPool2p58_pool58_part_0404
    gPool2p58_pool58_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0407 : BasePool := (.leaf ⟨((985, 4340, -3820), (-5780,
    833, -544), (140, 3856, 4417)), 4, 6, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0408 : BasePool := (.leaf ⟨((2023, -236, 5500), (-5236,
    1727,
    2000), (-1700, -5600, 385)), 1, 1, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0409 : BasePool := (.node gPool2p58_pool58_part_0407
    gPool2p58_pool58_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0410 : BasePool := (.node gPool2p58_pool58_part_0406
    gPool2p58_pool58_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0411 : BasePool := (.node gPool2p58_pool58_part_0403
    gPool2p58_pool58_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0412 : BasePool := (.node gPool2p58_pool58_part_0396
    gPool2p58_pool58_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0413 : BasePool := (.leaf ⟨((191,
    3040, -5012), (5488, -1855, -916), (-2060, -4660, -2905)), 4, 2, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0414 : BasePool := (.leaf ⟨((3935,
    -4340, 280), (1484, 985, -5588), (4088, 3820, 1759)), 4, 2, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0415 : BasePool := (.node gPool2p58_pool58_part_0413
    gPool2p58_pool58_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0416 : BasePool := (.leaf ⟨((1559,
    2800, 4912), (5488, -1975, -616), (1360, 4760, -3145)), 4, 2, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0417 : BasePool := (.leaf ⟨((4063, -3880,
    -1684), (-3400, -4385, 1900), (-2516, -340, -5287)), 4, 3, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0418 : BasePool := (.node gPool2p58_pool58_part_0416
    gPool2p58_pool58_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0419 : BasePool := (.node gPool2p58_pool58_part_0415
    gPool2p58_pool58_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0420 : BasePool := (.leaf ⟨((-65, 5680, -1460), (-1312,
    1409, 5540), (5716, 388, 1255)), 1, 1, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0421 : BasePool := (.leaf ⟨((-5209,
    1540, 2212), (-1988, 1055, -5416), (-1820, -5560, -415)), 4, 3, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0422 : BasePool := (.node gPool2p58_pool58_part_0420
    gPool2p58_pool58_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0423 : BasePool := (.leaf ⟨((-4441, -380, -3812), (-2012,
    -4735, 2816), (-3260, 3440, 3455)), 4, 3, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0424 : BasePool := (.leaf ⟨((-2615, -4960, -1720),
    (-5120,
    1985, 2060), (-1160, 2420, -5215)), 4, 0, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0425 : BasePool := (.node gPool2p58_pool58_part_0423
    gPool2p58_pool58_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0426 : BasePool := (.node gPool2p58_pool58_part_0422
    gPool2p58_pool58_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0427 : BasePool := (.node gPool2p58_pool58_part_0419
    gPool2p58_pool58_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0428 : BasePool := (.leaf ⟨((2975, -4828, 1496), (4900,
    2329, -2228), (1240, 2380, 5215)), 1, 5, 3,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0429 : BasePool := (.leaf ⟨((1535, -5380, 1760), (5660,
    1433, -556), (80, 1844, 5567)), 1, 5, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0430 : BasePool := (.node gPool2p58_pool58_part_0428
    gPool2p58_pool58_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0431 : BasePool := (.leaf ⟨((985, 3820, -4340), (140,
    -4417,
    -3856), (-5780, 544, -833)), 1, 5, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0432 : BasePool := (.leaf ⟨((3073, 4720, -1636), (-3200,
    385, -4900), (-3836, 3460, 2777)), 2, 2, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0433 : BasePool := (.node gPool2p58_pool58_part_0431
    gPool2p58_pool58_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0434 : BasePool := (.node gPool2p58_pool58_part_0430
    gPool2p58_pool58_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0435 : BasePool := (.leaf ⟨((3391, -4660, 1088), (4588,
    3545, 884), (-1360, 340, 5695)), 4, 2, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0436 : BasePool := (.leaf ⟨((4631, -2480, 2608), (-2992,
    -5015, 544), (2000, -1760, -5225)), 4, 2, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0437 : BasePool := (.node gPool2p58_pool58_part_0435
    gPool2p58_pool58_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0438 : BasePool := (.leaf ⟨((4415, 2740, -2720), (1004,
    3175, 4828), (3728, -4100, 1921)), 4, 3, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0439 : BasePool := (.leaf ⟨((2329, 4580, 2828), (-4828,
    415,
    3304), (2380, -3640, 3935)), 4, 3, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0440 : BasePool := (.node gPool2p58_pool58_part_0438
    gPool2p58_pool58_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0441 : BasePool := (.node gPool2p58_pool58_part_0437
    gPool2p58_pool58_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0442 : BasePool := (.node gPool2p58_pool58_part_0434
    gPool2p58_pool58_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0443 : BasePool := (.node gPool2p58_pool58_part_0427
    gPool2p58_pool58_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0444 : BasePool := (.node gPool2p58_pool58_part_0412
    gPool2p58_pool58_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0445 : BasePool := (.leaf ⟨((-3145, -3944, 2992), (3560,
    -4265, -1880), (3440,
    808, 4681)), 4, 6, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0446 : BasePool := (.leaf ⟨((2585, -4940, -1820), (4420,
    935, 3740), (-2860, -3020,
    4135)), 4, 0, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0447 : BasePool := (.node gPool2p58_pool58_part_0445
    gPool2p58_pool58_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0448 : BasePool := (.leaf ⟨((665, -5780, -740), (-2140,
    -935, 5380), (-5420, -340,
    -2215)), 4, 0, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0449 : BasePool := (.leaf ⟨((-4225, 2992, -2756), (1600,
    -2431, -5092), (-3740, -4420,
    935)), 4, 6, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0450 : BasePool := (.node gPool2p58_pool58_part_0448
    gPool2p58_pool58_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0451 : BasePool := (.node gPool2p58_pool58_part_0447
    gPool2p58_pool58_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0452 : BasePool := (.leaf ⟨((3267, 3906, -2910), (4050,
    -4125, -990), (-2706,
    -1458, -4995)), 0, 1, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0453 : BasePool := (.leaf ⟨((-3679, -1972, -4120), (1460,
    4505, -3460), (4328,
    -3196, -2335)), 1, 1, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0454 : BasePool := (.node gPool2p58_pool58_part_0452
    gPool2p58_pool58_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0455 : BasePool := (.leaf ⟨((-4121, 100, 4172), (-3428,
    -3425, -3304),
    (2380, -4760, 2465)), 2, 2, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0456 : BasePool := (.leaf ⟨((1985, 5492, 544), (-5420,
    1831,
    1292), (1040,
    -940, 5695)), 2, 6, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0457 : BasePool := (.node gPool2p58_pool58_part_0455
    gPool2p58_pool58_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0458 : BasePool := (.node gPool2p58_pool58_part_0454
    gPool2p58_pool58_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0459 : BasePool := (.node gPool2p58_pool58_part_0451
    gPool2p58_pool58_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0460 : BasePool := (.leaf ⟨((95, -52, -5864), (4940,
    3161,
    52), (3160, -4940, 95)), 2, 6, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0461 : BasePool := (.leaf ⟨((-935, 5380, -2140), (-4420,
    737, 3784),
    (3740, 2216, 3937)), 2, 6, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0462 : BasePool := (.node gPool2p58_pool58_part_0460
    gPool2p58_pool58_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0463 : BasePool := (.leaf ⟨((4033, 140, -4256), (980,
    -5735,
    740),
    (-4144, -1220, -3967)), 3, 2, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0464 : BasePool := (.leaf ⟨((5215, -1240, 2380), (1720,
    5537, -884),
    (-2060, 1484, 5287)), 3, 5, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0465 : BasePool := (.node gPool2p58_pool58_part_0463
    gPool2p58_pool58_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0466 : BasePool := (.node gPool2p58_pool58_part_0462
    gPool2p58_pool58_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0467 : BasePool := (.leaf ⟨((2585, -5180, -940), (-2980,
    -2303, 4496), (-4340, -1504, -3647)), 3, 5, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0468 : BasePool := (.leaf ⟨((2335, 4280, -3260), (4120,
    863,
    4084), (3460, -3916, -2663)), 3, 5, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0469 : BasePool := (.node gPool2p58_pool58_part_0467
    gPool2p58_pool58_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0470 : BasePool := (.leaf ⟨((3785, -2240, 3880), (-4480,
    -1847, 3304), (-40, -5096, -2903)), 4, 5, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0471 : BasePool := (.leaf ⟨((-2335, 4924, -2168), (3260,
    3175,
    3700), (4280, 268, -4001)), 4, 5, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0472 : BasePool := (.node gPool2p58_pool58_part_0470
    gPool2p58_pool58_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0473 : BasePool := (.node gPool2p58_pool58_part_0469
    gPool2p58_pool58_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0474 : BasePool := (.node gPool2p58_pool58_part_0466
    gPool2p58_pool58_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0475 : BasePool := (.node gPool2p58_pool58_part_0459
    gPool2p58_pool58_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0476 : BasePool := (.leaf ⟨((3743,
    -3976, -2140), (1976, -1057, 5420), (-4060, -4180, 665)), 1, 1, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0477 : BasePool := (.leaf ⟨((-4505,
    -3740, 340), (3748, -4511, 40), (236, 248, 5855)), 1, 1, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0478 : BasePool := (.node gPool2p58_pool58_part_0476
    gPool2p58_pool58_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0479 : BasePool := (.leaf ⟨((5281, 808,
    -2420), (-2200, -1375, -5260), (-1292, 5644, -935)), 1, 1, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0480 : BasePool := (.leaf ⟨((2975, 4760,
    -1700), (4664, -1825, 3052), (1948, -2900, -4711)), 2, 2, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0481 : BasePool := (.node gPool2p58_pool58_part_0479
    gPool2p58_pool58_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0482 : BasePool := (.node gPool2p58_pool58_part_0478
    gPool2p58_pool58_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0483 : BasePool := (.leaf ⟨((4169, 2000, -3608), (-208,
    5225, 2656), (4120, -1760, 3785)), 2, 2, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0484 : BasePool := (.leaf ⟨((-5857, 280, 124), (-280,
    -3935,
    -4340), (-124, -4340, 3943)), 4, 2, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0485 : BasePool := (.node gPool2p58_pool58_part_0483
    gPool2p58_pool58_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0486 : BasePool := (.leaf ⟨((-5325, 2250, -990), (1206,
    333,
    -5730), (-2142, -5406, -765)), 0, 1, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0487 : BasePool := (.leaf ⟨((-765, -5178, 2646), (-5610,
    -45, -1710), (1530, -2754, -4947)), 0, 5, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0488 : BasePool := (.node gPool2p58_pool58_part_0486
    gPool2p58_pool58_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0489 : BasePool := (.node gPool2p58_pool58_part_0485
    gPool2p58_pool58_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0490 : BasePool := (.node gPool2p58_pool58_part_0482
    gPool2p58_pool58_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0491 : BasePool := (.leaf ⟨((-3241, 3512, -3400), (-2680,
    2135, 4760), (4088, 4184, 425)), 1, 1, 1,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0492 : BasePool := (.leaf ⟨((2215, -5420, 340), (3860,
    1313,
    -4216), (3820, 1816, 4063)), 1, 5, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0493 : BasePool := (.node gPool2p58_pool58_part_0491
    gPool2p58_pool58_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0494 : BasePool := (.leaf ⟨((-289, -3052, -5000), (-5780,
    -665, 740), (-952, 4964, -2975)), 2, 1, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0495 : BasePool := (.leaf ⟨((-2719, -4840, -1892), (3608,
    -3295, 3244), (-3740, 340, 4505)), 2, 2, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0496 : BasePool := (.node gPool2p58_pool58_part_0494
    gPool2p58_pool58_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0497 : BasePool := (.node gPool2p58_pool58_part_0493
    gPool2p58_pool58_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0498 : BasePool := (.leaf ⟨((-961, -3700, -4448), (-4652,
    3175, -1636), (3440, 3260, -3455)), 2, 2,
    8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0499 : BasePool := (.leaf ⟨((-289, 5780, 952), (3052,
    -665,
    4964), (5000, 740, -2975)), 2, 3, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0500 : BasePool := (.node gPool2p58_pool58_part_0498
    gPool2p58_pool58_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0501 : BasePool := (.leaf ⟨((2497, 340, -5296), (-5260,
    935,
    -2420), (704, 5780, 703)), 2, 3, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0502 : BasePool := (.leaf ⟨((2201, -3868, 3820), (4700,
    3425, 760), (-2732, 2776, 4385)), 2, 4, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0503 : BasePool := (.node gPool2p58_pool58_part_0501
    gPool2p58_pool58_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0504 : BasePool := (.node gPool2p58_pool58_part_0500
    gPool2p58_pool58_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0505 : BasePool := (.node gPool2p58_pool58_part_0497
    gPool2p58_pool58_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0506 : BasePool := (.node gPool2p58_pool58_part_0490
    gPool2p58_pool58_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0507 : BasePool := (.node gPool2p58_pool58_part_0475
    gPool2p58_pool58_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0508 : BasePool := (.node gPool2p58_pool58_part_0444
    gPool2p58_pool58_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0509 : BasePool := (.node gPool2p58_pool58_part_0381
    gPool2p58_pool58_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p58_pool58_part_0510 : BasePool := (.node gPool2p58_pool58_part_0254
    gPool2p58_pool58_part_0509)

/-- Generated certificate root. -/
noncomputable def pool58 : BasePool := gPool2p58_pool58_part_0510

theorem pool58_ok : poolValid 17 23 dirs17 dirs23 pool58 = true := by
  decide +kernel

end Sun273568.Quad.Geo2
