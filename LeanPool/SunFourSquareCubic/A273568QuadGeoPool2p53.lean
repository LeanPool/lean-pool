/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable2

/-! # Quad Geo Pool2p53 -/

@[expose] public section

namespace Sun273568.Quad.Geo2
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool53` for the quad geo pool2p53 case. -/
noncomputable abbrev gPool2p53_pool53_part_0000 : BasePool := (.leaf ⟨((865, 3400, 4700), (-5800,
    425,
    760), (100, -4760, 3425)), 2, 0, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0001 : BasePool := (.leaf ⟨((-1485, -3570, 4410), (3234,
    3213, 3690),
    (-4662, 3366, 1155)), 0, 4, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0002 : BasePool := (.node gPool2p53_pool53_part_0000
    gPool2p53_pool53_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0003 : BasePool := (.leaf ⟨((5695, -340, 1360), (940,
    -3295,
    -4760),
    (1040, 4840, -3145)), 3, 0, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0004 : BasePool := (.leaf ⟨((-1367, -3944, -4120), (4456,
    -3383, 1760),
    (-3560, -2720, 3785)), 2, 4, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0005 : BasePool := (.node gPool2p53_pool53_part_0003
    gPool2p53_pool53_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0006 : BasePool := (.node gPool2p53_pool53_part_0002
    gPool2p53_pool53_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0007 : BasePool := (.leaf ⟨((2303, 4496, 2980), (1504,
    -3647,
    4340), (5180, -940, -2585)), 2, 4, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0008 : BasePool := (.leaf ⟨((385, 3460, -4720), (-4900,
    2777, 1636),
    (3200, 3836, 3073)), 2, 5, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0009 : BasePool := (.node gPool2p53_pool53_part_0007
    gPool2p53_pool53_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0010 : BasePool := (.leaf ⟨((2355, -1998, 4986), (5310,
    45,
    -2490),
    (810, 5514, 1827)), 0, 5, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0011 : BasePool := (.leaf ⟨((-5785, -52, 964), (620,
    4289,
    3952), (-740, 4000,
    -4225)), 2, 5, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0012 : BasePool := (.node gPool2p53_pool53_part_0010
    gPool2p53_pool53_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0013 : BasePool := (.node gPool2p53_pool53_part_0009
    gPool2p53_pool53_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0014 : BasePool := (.node gPool2p53_pool53_part_0006
    gPool2p53_pool53_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0015 : BasePool := (.leaf ⟨((2023, -2380, -4964), (5420,
    -65,
    2240), (-964, -5360, 2177)), 3, 3, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0016 : BasePool := (.leaf ⟨((-679, 3260, 4828), (5572,
    -1055, 1496),
    (1700, 4760, -2975)), 2, 2, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0017 : BasePool := (.node gPool2p53_pool53_part_0015
    gPool2p53_pool53_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0018 : BasePool := (.leaf ⟨((4279, 2128, -3400), (2800,
    1975, 4760),
    (2872, -5096, 425)), 2, 4, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0019 : BasePool := (.leaf ⟨((-5849, -268, 340), (-340,
    5695,
    -1360), (-268,
    -1376, -5695)), 3, 4, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0020 : BasePool := (.node gPool2p53_pool53_part_0018
    gPool2p53_pool53_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0021 : BasePool := (.node gPool2p53_pool53_part_0017
    gPool2p53_pool53_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0022 : BasePool := (.leaf ⟨((-3679, 1972, -4120), (-1460,
    4505,
    3460), (4328, 3196, -2335)), 3, 4, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0023 : BasePool := (.leaf ⟨((3105, 2760, 4140), (-1656,
    5175, -2208),
    (-4692, 0, 3519)), 0, 2, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0024 : BasePool := (.node gPool2p53_pool53_part_0022
    gPool2p53_pool53_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0025 : BasePool := (.leaf ⟨((-4135, -3740, -1820),
    (-3020,
    935, 4940),
    (-2860, 4420, -2585)), 4, 0, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0026 : BasePool := (.leaf ⟨((4225, 740, 4000), (-3740,
    2975,
    3400), (-1600,
    -5000, 2615)), 3, 0, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0027 : BasePool := (.node gPool2p53_pool53_part_0025
    gPool2p53_pool53_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0028 : BasePool := (.node gPool2p53_pool53_part_0024
    gPool2p53_pool53_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0029 : BasePool := (.node gPool2p53_pool53_part_0021
    gPool2p53_pool53_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0030 : BasePool := (.node gPool2p53_pool53_part_0014
    gPool2p53_pool53_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0031 : BasePool := (.leaf ⟨((4385, -1580, -3560),
    (-340, 5185, -2720), (3880, 2240, 3785)), 4, 0, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0032 : BasePool := (.leaf ⟨((-1975, 2800, 4760), (2800,
    4865, -1700), (-4760, 1700, -2975)), 3, 0, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0033 : BasePool := (.node gPool2p53_pool53_part_0031
    gPool2p53_pool53_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0034 : BasePool := (.leaf ⟨((3411, 102, -4770), (-1302,
    5661, -810), (4590, 1530, 3315)), 0, 4, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0035 : BasePool := (.leaf ⟨((-765, 3570, 4590), (-654,
    -4653,
    3510), (5778, -54, 1005)), 0, 4, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0036 : BasePool := (.node gPool2p53_pool53_part_0034
    gPool2p53_pool53_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0037 : BasePool := (.node gPool2p53_pool53_part_0033
    gPool2p53_pool53_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0038 : BasePool := (.leaf ⟨((-1965, -5094, -2142),
    (1530, 1683, -5406), (5310, -2370, 765)), 0, 5, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0039 : BasePool := (.leaf ⟨((819, -3558, 4590), (-4758,
    -3069, -1530), (3330, -3510, -3315)), 0, 1, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0040 : BasePool := (.node gPool2p53_pool53_part_0038
    gPool2p53_pool53_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0041 : BasePool := (.leaf ⟨((669, 990, 5742), (990,
    -5715, 870), (5742, 870, -819)), 0, 2, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0042 : BasePool := (.leaf ⟨((-45, 1194, 5742), (-5610,
    -1683,
    306), (1710, -5490, 1155)), 0, 5, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0043 : BasePool := (.node gPool2p53_pool53_part_0041
    gPool2p53_pool53_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0044 : BasePool := (.node gPool2p53_pool53_part_0040
    gPool2p53_pool53_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0045 : BasePool := (.node gPool2p53_pool53_part_0037
    gPool2p53_pool53_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0046 : BasePool := (.leaf ⟨((-5085, 2490,
    -1530), (870, 4221, 3978), (2790, 3222, -4029)), 0, 5, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0047 : BasePool := (.leaf ⟨((-4609, 1088, -3460),
    (2320, 5185, -1460), (2788, -2516, -4505)), 1, 1, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0048 : BasePool := (.node gPool2p53_pool53_part_0046
    gPool2p53_pool53_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0049 : BasePool := (.leaf ⟨((-3145, -1360,
    4760), (3248, 3689, 3200), (-3736, 4352, -1225)), 1, 1, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0050 : BasePool := (.leaf ⟨((-415, 1880, 5540),
    (5848, 289, 340), (-164, 5548, -1895)), 1, 1, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0051 : BasePool := (.node gPool2p53_pool53_part_0049
    gPool2p53_pool53_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0052 : BasePool := (.node gPool2p53_pool53_part_0048
    gPool2p53_pool53_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0053 : BasePool := (.leaf ⟨((745, 4960,
    3040), (-5792, 919, -80), (-544, -2992, 5015)), 1, 1, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0054 : BasePool := (.leaf ⟨((4825, 1900, 2740),
    (2188, -5441, -80), (2516, 1088, -5185)), 1, 1, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0055 : BasePool := (.node gPool2p53_pool53_part_0053
    gPool2p53_pool53_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0056 : BasePool := (.leaf ⟨((-1855, -2560,
    4940), (-5552, 511, -1820), (364, -5252, -2585)), 1, 4, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0057 : BasePool := (.leaf ⟨((-863, 4084, 4120),
    (3916, -2663, 3460), (4280, 3260, -2335)), 1, 4, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0058 : BasePool := (.node gPool2p53_pool53_part_0056
    gPool2p53_pool53_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0059 : BasePool := (.node gPool2p53_pool53_part_0055
    gPool2p53_pool53_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0060 : BasePool := (.node gPool2p53_pool53_part_0052
    gPool2p53_pool53_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0061 : BasePool := (.node gPool2p53_pool53_part_0045
    gPool2p53_pool53_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0062 : BasePool := (.node gPool2p53_pool53_part_0030
    gPool2p53_pool53_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0063 : BasePool := (.leaf ⟨((-359, 2212, -5420), (-700,
    5375, 2240), (5812, 784, -65)), 1, 4, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0064 : BasePool := (.leaf ⟨((2377, -1136, -5240), (1936,
    5527, -320), (5000, -1600, 2615)), 1, 4, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0065 : BasePool := (.node gPool2p53_pool53_part_0063
    gPool2p53_pool53_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0066 : BasePool := (.leaf ⟨((2839, -4352, -2720), (2560,
    3895, -3560), (4448, 536, 3785)), 1, 4, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0067 : BasePool := (.leaf ⟨((-3145, -1768, -4624),
    (-3560,
    -2999, 3568), (-3440, 4720, 535)), 1, 5, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0068 : BasePool := (.node gPool2p53_pool53_part_0066
    gPool2p53_pool53_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0069 : BasePool := (.node gPool2p53_pool53_part_0065
    gPool2p53_pool53_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0070 : BasePool := (.leaf ⟨((1055, 1988, -5416), (-1540,
    -5209, -2212), (-5560, 1820, -415)), 1, 5,
    14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0071 : BasePool := (.leaf ⟨((5695, -128, 1396), (-1360,
    -1921, 5372), (340, -5540, -1895)), 1, 5, 17,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0072 : BasePool := (.node gPool2p53_pool53_part_0070
    gPool2p53_pool53_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0073 : BasePool := (.leaf ⟨((985, 5236, 2452), (140,
    2465,
    -5320), (-5780, 952, 289)), 1, 6, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0074 : BasePool := (.leaf ⟨((-65, -1460, 5680), (-2860,
    4967, 1244), (-5120, -2756, -767)), 1, 6, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0075 : BasePool := (.node gPool2p53_pool53_part_0073
    gPool2p53_pool53_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0076 : BasePool := (.node gPool2p53_pool53_part_0072
    gPool2p53_pool53_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0077 : BasePool := (.node gPool2p53_pool53_part_0069
    gPool2p53_pool53_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0078 : BasePool := (.leaf ⟨((3785, -1216, -4312), (-2240,
    4375, -3200), (3880, 3712, 2359)),
    1, 6, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0079 : BasePool := (.leaf ⟨((1975, 5488, 616), (2800,
    -1559,
    4912), (4760, -1360, -3145)), 1, 6,
    14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0080 : BasePool := (.node gPool2p53_pool53_part_0078
    gPool2p53_pool53_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0081 : BasePool := (.leaf ⟨((1825, -536, 5548), (-5240,
    1825, 1900), (-1900, -5548, 89)), 1, 6,
    15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0082 : BasePool := (.leaf ⟨((-4951, -1768, -2600), (2600,
    425, -5240), (1768, -5576, 425)), 2, 1, 3,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0083 : BasePool := (.node gPool2p53_pool53_part_0081
    gPool2p53_pool53_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0084 : BasePool := (.node gPool2p53_pool53_part_0080
    gPool2p53_pool53_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0085 : BasePool := (.leaf ⟨((4505, 3740, 340), (1892,
    -2719,
    4840), (3244, -3608, -3295)),
    2, 1, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0086 : BasePool := (.leaf ⟨((-3145, 1040, 4840), (2992,
    -4169, 2840), (3944, 3992, 1705)), 2, 1,
    18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0087 : BasePool := (.node gPool2p53_pool53_part_0085
    gPool2p53_pool53_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0088 : BasePool := (.leaf ⟨((5471, 1460, 1528), (1228,
    1255,
    -5596), (-1720, 5540, 865)), 2, 2,
    5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0089 : BasePool := (.leaf ⟨((-1895, 3460, 4340), (-4636,
    1535, -3248), (-3052, -4480, 2239)), 2, 2, 11,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0090 : BasePool := (.node gPool2p53_pool53_part_0088
    gPool2p53_pool53_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0091 : BasePool := (.node gPool2p53_pool53_part_0087
    gPool2p53_pool53_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0092 : BasePool := (.node gPool2p53_pool53_part_0084
    gPool2p53_pool53_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0093 : BasePool := (.node gPool2p53_pool53_part_0077
    gPool2p53_pool53_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0094 : BasePool := (.leaf ⟨((287, 4100, -4184), (700,
    4135,
    4100), (5816,
    -700, -287)), 2, 2, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0095 : BasePool := (.leaf ⟨((4265, 3944, 808), (-3560,
    3145,
    3440), (1880, -2992,
    4681)), 2, 6, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0096 : BasePool := (.node gPool2p53_pool53_part_0094
    gPool2p53_pool53_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0097 : BasePool := (.leaf ⟨((-4865, -1220, -3040), (1700,
    -5593, -476), (-2800,
    -1276, 4993)), 2, 6, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0098 : BasePool := (.leaf ⟨((-4097, 1904, -3740), (-3904,
    -3647, 2420), (-1540,
    4180, 3815)), 3, 1, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0099 : BasePool := (.node gPool2p53_pool53_part_0097
    gPool2p53_pool53_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0100 : BasePool := (.node gPool2p53_pool53_part_0096
    gPool2p53_pool53_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0101 : BasePool := (.leaf ⟨((-935, 1220, -5660), (4828,
    3329, -80),
    (3196, -4672, -1535)), 3, 1, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0102 : BasePool := (.leaf ⟨((-5015, -1360, -2720),
    (-2384,
    5015, 1888),
    (1888, 2720, -4841)), 3, 2, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0103 : BasePool := (.node gPool2p53_pool53_part_0101
    gPool2p53_pool53_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0104 : BasePool := (.leaf ⟨((3241, 1112, -4760), (-40,
    -5705, -1360),
    (-4888, 784, -3145)), 3, 4, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0105 : BasePool := (.leaf ⟨((4735, 2720, 2140), (-1328,
    -1921, 5380), (3196,
    -4828, -935)), 3, 4, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0106 : BasePool := (.node gPool2p53_pool53_part_0104
    gPool2p53_pool53_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0107 : BasePool := (.node gPool2p53_pool53_part_0103
    gPool2p53_pool53_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0108 : BasePool := (.node gPool2p53_pool53_part_0100
    gPool2p53_pool53_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0109 : BasePool := (.leaf ⟨((425, 3400, 4760), (5752,
    -1111,
    280), (1064, 4648, -3415)), 3, 4, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0110 : BasePool := (.leaf ⟨((1207, -5176, -2480), (-5576,
    -457,
    -1760), (1360, 2720, -5015)), 3, 4, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0111 : BasePool := (.node gPool2p53_pool53_part_0109
    gPool2p53_pool53_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0112 : BasePool := (.leaf ⟨((535, -4720, -3440), (3440,
    -2537, 4016), (-4720, -2384, 2537)), 3, 6, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0113 : BasePool := (.leaf ⟨((5695, 1292, 544), (-340,
    3481,
    -4708), (-1360, 4540, 3455)), 3, 6, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0114 : BasePool := (.node gPool2p53_pool53_part_0112
    gPool2p53_pool53_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0115 : BasePool := (.node gPool2p53_pool53_part_0111
    gPool2p53_pool53_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0116 : BasePool := (.leaf ⟨((-3295, 940, -4760),
    (3668, 4249, -1700), (3176, -3932, -2975)), 4, 1, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0117 : BasePool := (.leaf ⟨((-4265, 1880, 3560), (-808,
    4681, -3440), (-3944, -2992, -3145)), 4, 1, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0118 : BasePool := (.node gPool2p53_pool53_part_0116
    gPool2p53_pool53_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0119 : BasePool := (.leaf ⟨((-359, -2212, 5420),
    (700, 5375, 2240), (-5812, 784, -65)), 4, 1, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0120 : BasePool := (.leaf ⟨((-2585, 1820, 4940), (5252,
    511,
    2560), (364, 5552, -1855)), 4, 1, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0121 : BasePool := (.node gPool2p53_pool53_part_0119
    gPool2p53_pool53_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0122 : BasePool := (.node gPool2p53_pool53_part_0118
    gPool2p53_pool53_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0123 : BasePool := (.node gPool2p53_pool53_part_0115
    gPool2p53_pool53_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0124 : BasePool := (.node gPool2p53_pool53_part_0108
    gPool2p53_pool53_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0125 : BasePool := (.node gPool2p53_pool53_part_0093
    gPool2p53_pool53_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0126 : BasePool := (.node gPool2p53_pool53_part_0062
    gPool2p53_pool53_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0127 : BasePool := (.leaf ⟨((-1921, -1328, 5380), (2720,
    4735, 2140), (-4828, 3196, -935)), 4, 1, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0128 : BasePool := (.leaf ⟨((-1255, -4340, -3740),
    (-2156,
    3905, -3808), (5308, 560, -2431)), 4, 2, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0129 : BasePool := (.node gPool2p53_pool53_part_0127
    gPool2p53_pool53_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0130 : BasePool := (.leaf ⟨((703, -1900, 5504), (3700,
    -4135, -1900), (4496, 3700, 703)), 4, 2, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0131 : BasePool := (.leaf ⟨((2399, 4660, 2632), (-5068,
    2905, -524), (-1720, -2060, 5215)), 4, 2, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0132 : BasePool := (.node gPool2p53_pool53_part_0130
    gPool2p53_pool53_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0133 : BasePool := (.node gPool2p53_pool53_part_0129
    gPool2p53_pool53_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0134 : BasePool := (.leaf ⟨((-2719, -3608, -3740), (4840,
    -3295, -340), (-1892, -3244, 4505)), 4, 4, 1,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0135 : BasePool := (.leaf ⟨((-5833, 544, 280), (544,
    3383,
    4760), (280, 4760, -3415)), 4, 4, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0136 : BasePool := (.node gPool2p53_pool53_part_0134
    gPool2p53_pool53_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0137 : BasePool := (.leaf ⟨((2585, 4420, 2860), (-1508,
    -2431, 5120), (5044, -2992, 65)), 4, 4, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0138 : BasePool := (.leaf ⟨((2177, 964, -5360), (4964,
    2023,
    2380), (2240, -5420, -65)), 4, 4, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0139 : BasePool := (.node gPool2p53_pool53_part_0137
    gPool2p53_pool53_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0140 : BasePool := (.node gPool2p53_pool53_part_0136
    gPool2p53_pool53_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0141 : BasePool := (.node gPool2p53_pool53_part_0133
    gPool2p53_pool53_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0142 : BasePool := (.leaf ⟨((2497, -1396, 5120), (-5204,
    -1753, 2060), (1040, -5420, -1985)), 4, 4, 12,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0143 : BasePool := (.leaf ⟨((-3679, -4328, -1460),
    (-4120,
    2335, 3460), (-1972, 3196, -4505)), 4, 4, 14,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0144 : BasePool := (.node gPool2p53_pool53_part_0142
    gPool2p53_pool53_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0145 : BasePool := (.leaf ⟨((3175, -1636, 4652), (3260,
    -3455, -3440), (3700, 4448, -961)), 4, 5,
    11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0146 : BasePool := (.leaf ⟨((2215, -3820, 3860), (340,
    -4063, -4216), (5420, 1816, -1313)), 4, 6, 12,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0147 : BasePool := (.node gPool2p53_pool53_part_0145
    gPool2p53_pool53_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0148 : BasePool := (.node gPool2p53_pool53_part_0144
    gPool2p53_pool53_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0149 : BasePool := (.leaf ⟨((-2615, 320, 5240), (1600,
    -5527, 1136), (5000, 1936, 2377)), 4,
    6, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0150 : BasePool := (.leaf ⟨((-65, -2380, -5360), (3668,
    -4199, 1820), (-4576, -3332, 1535)), 3, 4, 3,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0151 : BasePool := (.node gPool2p53_pool53_part_0149
    gPool2p53_pool53_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0152 : BasePool := (.leaf ⟨((5225, 2000, 1760), (-208,
    4169,
    -4120), (-2656, 3608, 3785)), 1, 4, 13,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0153 : BasePool := (.leaf ⟨((2975, -3400, 3740), (-3400,
    1865, 4400), (-3740, -4400, -1025)), 1, 0, 18,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0154 : BasePool := (.node gPool2p53_pool53_part_0152
    gPool2p53_pool53_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0155 : BasePool := (.node gPool2p53_pool53_part_0151
    gPool2p53_pool53_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0156 : BasePool := (.node gPool2p53_pool53_part_0148
    gPool2p53_pool53_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0157 : BasePool := (.node gPool2p53_pool53_part_0141
    gPool2p53_pool53_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0158 : BasePool := (.leaf ⟨((4385, 340, 3880), (-1580,
    -5185, 2240), (3560,
    -2720, -3785)), 4, 0, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0159 : BasePool := (.leaf ⟨((-4947, 2646, -1710), (1530,
    -765, -5610), (-2754,
    -5178, -45)), 0, 4, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0160 : BasePool := (.node gPool2p53_pool53_part_0158
    gPool2p53_pool53_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0161 : BasePool := (.leaf ⟨((-2397, -2754, 4590), (270,
    -5085, -2910),
    (5346, -978, 2205)), 0, 4, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0162 : BasePool := (.leaf ⟨((5215, 1240, 2380), (-1720,
    5537, 884), (-2060,
    -1484, 5287)), 1, 6, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0163 : BasePool := (.node gPool2p53_pool53_part_0161
    gPool2p53_pool53_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0164 : BasePool := (.node gPool2p53_pool53_part_0160
    gPool2p53_pool53_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0165 : BasePool := (.leaf ⟨((3295, -3668, -3176), (940,
    4249,
    -3932), (4760, 1700, 2975)), 1, 6, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0166 : BasePool := (.leaf ⟨((5449, 2168, -80), (760,
    -1705,
    5560),
    (2032, -5176, -1865)), 3, 4, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0167 : BasePool := (.node gPool2p53_pool53_part_0165
    gPool2p53_pool53_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0168 : BasePool := (.leaf ⟨((-3073, -4964, -560), (-3964,
    2023,
    3820), (-3040, 2380, -4415)), 4, 1, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0169 : BasePool := (.leaf ⟨((-5441, 1088, -1900), (80,
    5185,
    2740),
    (2188, 2516, -4825)), 4, 4, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0170 : BasePool := (.node gPool2p53_pool53_part_0168
    gPool2p53_pool53_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0171 : BasePool := (.node gPool2p53_pool53_part_0167
    gPool2p53_pool53_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0172 : BasePool := (.node gPool2p53_pool53_part_0164
    gPool2p53_pool53_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0173 : BasePool := (.leaf ⟨((935, 3196, 4828),
    (-2140, 4735, -2720), (-5380, -1328, 1921)), 4, 5, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0174 : BasePool := (.leaf ⟨((-935, 2756, -5092), (3740,
    4225, 1600), (4420, -2992, -2431)), 4, 5, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0175 : BasePool := (.node gPool2p53_pool53_part_0173
    gPool2p53_pool53_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0176 : BasePool := (.leaf ⟨((-865, 1720, 5540), (-5800,
    -353, -796), (100, -5596, 1753)), 3, 6, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0177 : BasePool := (.leaf ⟨((-1255, 5596, -1228), (5540,
    865,
    -1720), (-1460, -1528, -5471)), 3, 6, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0178 : BasePool := (.node gPool2p53_pool53_part_0176
    gPool2p53_pool53_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0179 : BasePool := (.node gPool2p53_pool53_part_0175
    gPool2p53_pool53_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0180 : BasePool := (.leaf ⟨((1975, -5488, -616),
    (-2800, -1559, 4912), (-4760, -1360, -3145)), 4, 6, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0181 : BasePool := (.leaf ⟨((-3425, 2936, -3748),
    (-760, -4895, -3140), (-4700, -1348, 3239)), 4, 6, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0182 : BasePool := (.node gPool2p53_pool53_part_0180
    gPool2p53_pool53_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0183 : BasePool := (.leaf ⟨((4385, 1580,
    3560), (340, 5185, -2720), (-3880, 2240, 3785)), 1, 0, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0184 : BasePool := (.leaf ⟨((-2397, 2754, -4590),
    (-270, -5085, -2910), (-5346, -978, 2205)), 0, 1, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0185 : BasePool := (.node gPool2p53_pool53_part_0183
    gPool2p53_pool53_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0186 : BasePool := (.node gPool2p53_pool53_part_0182
    gPool2p53_pool53_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0187 : BasePool := (.node gPool2p53_pool53_part_0179
    gPool2p53_pool53_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0188 : BasePool := (.node gPool2p53_pool53_part_0172
    gPool2p53_pool53_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0189 : BasePool := (.node gPool2p53_pool53_part_0157
    gPool2p53_pool53_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0190 : BasePool := (.leaf ⟨((819, 3558, -4590), (4758,
    -3069, -1530), (-3330, -3510, -3315)), 0, 4, 1,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0191 : BasePool := (.leaf ⟨((-4125, -4050, 990), (-306,
    1683, 5610), (-4158, 3894, -1395)), 0, 4, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0192 : BasePool := (.node gPool2p53_pool53_part_0190
    gPool2p53_pool53_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0193 : BasePool := (.leaf ⟨((-4895, 760, -3140), (-2840,
    1705, 4840), (1540, 5560, -1055)), 1, 0, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0194 : BasePool := (.leaf ⟨((-1975, -2800, -4760),
    (-2800,
    4865, -1700), (4760, 1700, -2975)), 2, 0, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0195 : BasePool := (.node gPool2p53_pool53_part_0193
    gPool2p53_pool53_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0196 : BasePool := (.node gPool2p53_pool53_part_0192
    gPool2p53_pool53_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0197 : BasePool := (.leaf ⟨((2585, -4420, -2860), (1508,
    -2431, 5120), (-5044, -2992, 65)), 1, 1,
    2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0198 : BasePool := (.leaf ⟨((-2905, 2060, -4660), (5012,
    191, -3040), (-916, -5488, -1855)), 1, 1, 10,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0199 : BasePool := (.node gPool2p53_pool53_part_0197
    gPool2p53_pool53_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0200 : BasePool := (.leaf ⟨((2329, 172, 5380), (-340,
    5855,
    -40), (-5372, -296, 2335)), 1, 1, 18,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0201 : BasePool := (.leaf ⟨((-3295, -940, 4760), (-3668,
    4249, -1700), (-3176, -3932, -2975)), 1, 4, 4,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0202 : BasePool := (.node gPool2p53_pool53_part_0200
    gPool2p53_pool53_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0203 : BasePool := (.node gPool2p53_pool53_part_0199
    gPool2p53_pool53_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0204 : BasePool := (.node gPool2p53_pool53_part_0196
    gPool2p53_pool53_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0205 : BasePool := (.leaf ⟨((-2975, -1700, -4760),
    (-2788,
    5159, -100), (4216, 2212,
    -3425)), 1, 4, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0206 : BasePool := (.leaf ⟨((2215, -2636, -4748), (-340,
    -5185, 2720), (-5420, -752,
    -2111)), 1, 5, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0207 : BasePool := (.node gPool2p53_pool53_part_0205
    gPool2p53_pool53_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0208 : BasePool := (.leaf ⟨((-5281, 1292, 2200), (2420,
    935,
    5260), (808, 5644,
    -1375)), 2, 1, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0209 : BasePool := (.leaf ⟨((5303, -1360, 2104), (-80,
    -5015, -3040), (2504, 2720,
    -4553)), 2, 2, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0210 : BasePool := (.node gPool2p53_pool53_part_0208
    gPool2p53_pool53_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0211 : BasePool := (.node gPool2p53_pool53_part_0207
    gPool2p53_pool53_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0212 : BasePool := (.leaf ⟨((-3241, -2680, -4088), (3512,
    2135, -4184),
    (3400, -4760, 425)), 2, 2, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0213 : BasePool := (.leaf ⟨((-4057, 2420, -3476), (-2860,
    1985, 4720), (3124,
    4960, -193)), 2, 2, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0214 : BasePool := (.node gPool2p53_pool53_part_0212
    gPool2p53_pool53_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0215 : BasePool := (.leaf ⟨((-3161, -1948, 4540), (4580,
    865, 3560), (-1852,
    5464, 1055)), 3, 1, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0216 : BasePool := (.leaf ⟨((-2585, 3332, -4076), (5180,
    799, -2632), (-940, -4760,
    -3295)), 3, 6, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0217 : BasePool := (.node gPool2p53_pool53_part_0215
    gPool2p53_pool53_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0218 : BasePool := (.node gPool2p53_pool53_part_0214
    gPool2p53_pool53_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0219 : BasePool := (.node gPool2p53_pool53_part_0211
    gPool2p53_pool53_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0220 : BasePool := (.node gPool2p53_pool53_part_0204
    gPool2p53_pool53_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0221 : BasePool := (.leaf ⟨((2335, 1220, 5240), (-1468,
    -5351, 1900), (5176, -2068, -1825)), 4, 4, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0222 : BasePool := (.leaf ⟨((2329, -172, -5380), (340,
    5855,
    -40), (5372, -296, 2335)), 4, 4, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0223 : BasePool := (.node gPool2p53_pool53_part_0221
    gPool2p53_pool53_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0224 : BasePool := (.leaf ⟨((-4225, 4000, -740), (3952,
    4289,
    620), (964, -52, -5785)), 4, 4, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0225 : BasePool := (.leaf ⟨((-1895, 3596, -4228), (-4340,
    -3745, -1240),
    (-3460, 2728, 3871)), 4, 6, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0226 : BasePool := (.node gPool2p53_pool53_part_0224
    gPool2p53_pool53_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0227 : BasePool := (.node gPool2p53_pool53_part_0223
    gPool2p53_pool53_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0228 : BasePool := (.leaf ⟨((3565, 1610, 4370), (4370,
    -3059, -2438), (1610, 4738, -3059)), 4, 6, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0229 : BasePool := (.leaf ⟨((-4553, 2504, -2720), (2104,
    5303,
    1360), (3040, 80, -5015)), 3, 4, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0230 : BasePool := (.node gPool2p53_pool53_part_0228
    gPool2p53_pool53_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0231 : BasePool := (.leaf ⟨((3175, -1636, -4652), (3260,
    -3455,
    3440), (-3700, -4448, -961)), 3, 6, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0232 : BasePool := (.leaf ⟨((-4865, -3040, 1220), (-2800,
    4993,
    1276), (-1700, 476, -5593)), 4, 6, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0233 : BasePool := (.node gPool2p53_pool53_part_0231
    gPool2p53_pool53_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0234 : BasePool := (.node gPool2p53_pool53_part_0230
    gPool2p53_pool53_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0235 : BasePool := (.node gPool2p53_pool53_part_0227
    gPool2p53_pool53_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0236 : BasePool := (.leaf ⟨((4097, -3904,
    -1540), (-1904, -3647, 4180), (-3740, -2420, -3815)), 1, 1, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0237 : BasePool := (.leaf ⟨((767, -1244,
    5680), (-2756, 4967, 1460), (-5120, -2860, 65)), 4, 1, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0238 : BasePool := (.node gPool2p53_pool53_part_0236
    gPool2p53_pool53_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0239 : BasePool := (.leaf ⟨((-415, -1880,
    -5540), (-5848, 289, 340), (164, 5548, -1895)), 4, 4, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0240 : BasePool := (.leaf ⟨((-2905, -2060, 4660),
    (-5012, 191, -3040), (916, -5488, -1855)), 4, 4, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0241 : BasePool := (.node gPool2p53_pool53_part_0239
    gPool2p53_pool53_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0242 : BasePool := (.node gPool2p53_pool53_part_0238
    gPool2p53_pool53_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0243 : BasePool := (.leaf ⟨((4097,
    3904, 1540), (1904, -3647, 4180), (3740, -2420, -3815)), 4, 4, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0244 : BasePool := (.leaf ⟨((-4895, -760,
    3140), (2840, 1705, 4840), (-1540, 5560, -1055)), 4, 0, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0245 : BasePool := (.node gPool2p53_pool53_part_0243
    gPool2p53_pool53_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0246 : BasePool := (.leaf ⟨((-3383, -544,
    4760), (2720, -5015, 1360), (3944, 2992, 3145)), 4, 1, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0247 : BasePool := (.leaf ⟨((-65, -1460, -5680),
    (2380, 5185, -1360), (5360, -2320, 535)), 2, 0, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0248 : BasePool := (.node gPool2p53_pool53_part_0246
    gPool2p53_pool53_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0249 : BasePool := (.node gPool2p53_pool53_part_0245
    gPool2p53_pool53_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0250 : BasePool := (.node gPool2p53_pool53_part_0242
    gPool2p53_pool53_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0251 : BasePool := (.node gPool2p53_pool53_part_0235
    gPool2p53_pool53_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0252 : BasePool := (.node gPool2p53_pool53_part_0220
    gPool2p53_pool53_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0253 : BasePool := (.node gPool2p53_pool53_part_0189
    gPool2p53_pool53_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0254 : BasePool := (.node gPool2p53_pool53_part_0126
    gPool2p53_pool53_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0255 : BasePool := (.leaf ⟨((1535, -80, 5660), (-5360,
    1865,
    1480), (-1820, -5560, 415)), 3,
    0, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0256 : BasePool := (.leaf ⟨((-2975, 4760, -1700), (1240,
    -1225, -5600), (-4900, -3200, -385)), 3, 0,
    12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0257 : BasePool := (.node gPool2p53_pool53_part_0255
    gPool2p53_pool53_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0258 : BasePool := (.leaf ⟨((665, 5420, -2140), (740,
    -2215,
    -5380), (-5780, 340, -935)), 1, 0,
    15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0259 : BasePool := (.leaf ⟨((665, -5420, 2140), (-740,
    -2215, -5380), (5780, 340, -935)), 4, 0, 10,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0260 : BasePool := (.node gPool2p53_pool53_part_0258
    gPool2p53_pool53_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0261 : BasePool := (.node gPool2p53_pool53_part_0257
    gPool2p53_pool53_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0262 : BasePool := (.leaf ⟨((3411, -102, 4770), (1302,
    5661,
    -810), (-4590, 1530, 3315)), 0,
    1, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0263 : BasePool := (.leaf ⟨((1485, 4410, -3570), (-4410,
    3219, 2142), (3570, 2142, 4131)), 0, 5, 4,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0264 : BasePool := (.node gPool2p53_pool53_part_0262
    gPool2p53_pool53_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0265 : BasePool := (.leaf ⟨((-65, 2380, -5360), (-3668,
    -4199, -1820), (-4576, 3332, 1535)), 1, 1,
    3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0266 : BasePool := (.leaf ⟨((703, -4496, 3700), (-5504,
    703,
    1900), (-1900, -3700, -4135)), 1, 1, 10,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0267 : BasePool := (.node gPool2p53_pool53_part_0265
    gPool2p53_pool53_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0268 : BasePool := (.node gPool2p53_pool53_part_0264
    gPool2p53_pool53_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0269 : BasePool := (.node gPool2p53_pool53_part_0261
    gPool2p53_pool53_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0270 : BasePool := (.leaf ⟨((2497, 1396, -5120), (5204,
    -1753, 2060), (-1040, -5420,
    -1985)), 1, 1, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0271 : BasePool := (.leaf ⟨((-935, -3740, 4420), (2756,
    -4225, -2992), (5092, 1600,
    2431)), 1, 2, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0272 : BasePool := (.node gPool2p53_pool53_part_0270
    gPool2p53_pool53_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0273 : BasePool := (.leaf ⟨((353, -1720, -5596), (5800,
    865,
    100), (796, -5540,
    1753)), 1, 2, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0274 : BasePool := (.leaf ⟨((-2335, -40, -5380), (-296,
    -5855, 172), (-5372, 340, 2329)), 1,
    2, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0275 : BasePool := (.node gPool2p53_pool53_part_0273
    gPool2p53_pool53_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0276 : BasePool := (.node gPool2p53_pool53_part_0272
    gPool2p53_pool53_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0277 : BasePool := (.leaf ⟨((-3425, 760, -4700), (2776,
    -4385, -2732), (-3868, -3820,
    2201)), 1, 2, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0278 : BasePool := (.leaf ⟨((3545, -340, -4660), (884,
    -5695, 1088), (-4588, -1360,
    -3391)), 1, 3, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0279 : BasePool := (.node gPool2p53_pool53_part_0277
    gPool2p53_pool53_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0280 : BasePool := (.leaf ⟨((-1975, 4760, -2800), (-616,
    -3145, -4912), (-5488,
    -1360, 1559)), 1, 3, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0281 : BasePool := (.leaf ⟨((3295, 940, -4760), (4076,
    2585,
    3332), (2632, -5180,
    799)), 1, 3, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0282 : BasePool := (.node gPool2p53_pool53_part_0280
    gPool2p53_pool53_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0283 : BasePool := (.node gPool2p53_pool53_part_0279
    gPool2p53_pool53_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0284 : BasePool := (.node gPool2p53_pool53_part_0276
    gPool2p53_pool53_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0285 : BasePool := (.node gPool2p53_pool53_part_0269
    gPool2p53_pool53_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0286 : BasePool := (.leaf ⟨((-1129, 560, -5728), (-1328,
    -5705, -296), (-5600, 1240, 1225)), 1, 3, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0287 : BasePool := (.leaf ⟨((-2585, -4340, 2980), (-5236,
    2465,
    -952), (-548, -3080, -4961)), 1, 3, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0288 : BasePool := (.node gPool2p53_pool53_part_0286
    gPool2p53_pool53_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0289 : BasePool := (.leaf ⟨((-1601, -2480, 5068), (1568,
    4865, 2876), (-5420, 2140, -665)), 1, 3, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0290 : BasePool := (.leaf ⟨((-985, 4340, -3820), (-1484,
    -3935,
    -4088), (-5588, 280, 1759)), 1, 3, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0291 : BasePool := (.node gPool2p53_pool53_part_0289
    gPool2p53_pool53_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0292 : BasePool := (.node gPool2p53_pool53_part_0288
    gPool2p53_pool53_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0293 : BasePool := (.leaf ⟨((-385, -4900, 3200),
    (-3460, 2777, 3836), (-4720, -1636, -3073)), 1, 5, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0294 : BasePool := (.leaf ⟨((415, 1480, -5660), (1880,
    -5407, -1276), (-5540, -1724, -857)), 1, 5, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0295 : BasePool := (.node gPool2p53_pool53_part_0293
    gPool2p53_pool53_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0296 : BasePool := (.leaf ⟨((985, 1180, -5660), (4540,
    -3713, 16), (-3580, -4384, -1537)), 1, 5, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0297 : BasePool := (.leaf ⟨((1055, 392, 5756), (-5560,
    1631,
    908), (-1540, -5620, 665)), 1, 5, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0298 : BasePool := (.node gPool2p53_pool53_part_0296
    gPool2p53_pool53_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0299 : BasePool := (.node gPool2p53_pool53_part_0295
    gPool2p53_pool53_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0300 : BasePool := (.node gPool2p53_pool53_part_0292
    gPool2p53_pool53_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0301 : BasePool := (.leaf ⟨((-2905, -916,
    5012), (4660, 1855, 3040), (-2060, 5488, -191)), 1, 5, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0302 : BasePool := (.leaf ⟨((-935, -2756, 5092),
    (-3740, 4225, 1600), (-4420, -2992, -2431)), 1, 5, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0303 : BasePool := (.node gPool2p53_pool53_part_0301
    gPool2p53_pool53_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0304 : BasePool := (.leaf ⟨((1985, -3712,
    -4084), (-4720, -3391, 788), (-2860, 3020, -4135)), 1, 6, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0305 : BasePool := (.leaf ⟨((1225, -296, 5728),
    (-1240, 5705, 560), (-5600, -1328, 1129)), 1, 6, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0306 : BasePool := (.node gPool2p53_pool53_part_0304
    gPool2p53_pool53_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0307 : BasePool := (.node gPool2p53_pool53_part_0303
    gPool2p53_pool53_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0308 : BasePool := (.leaf ⟨((-535,
    -5584, 1712), (5840, -535, 80), (80, 1712, 5609)), 1, 6, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0309 : BasePool := (.leaf ⟨((2215, 3820, -3860),
    (-340, -4063, -4216), (-5420, 1816, -1313)), 1, 6, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0310 : BasePool := (.node gPool2p53_pool53_part_0308
    gPool2p53_pool53_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0311 : BasePool := (.leaf ⟨((425, 5576,
    -1768), (-760, -1705, -5560), (-5800, 632, 599)), 1, 6, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0312 : BasePool := (.leaf ⟨((-5527, 1664,
    -1040), (-1664, -2327, 5120), (1040, 5120, 2665)), 2, 1, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0313 : BasePool := (.node gPool2p53_pool53_part_0311
    gPool2p53_pool53_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0314 : BasePool := (.node gPool2p53_pool53_part_0310
    gPool2p53_pool53_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0315 : BasePool := (.node gPool2p53_pool53_part_0307
    gPool2p53_pool53_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0316 : BasePool := (.node gPool2p53_pool53_part_0300
    gPool2p53_pool53_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0317 : BasePool := (.node gPool2p53_pool53_part_0285
    gPool2p53_pool53_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0318 : BasePool := (.leaf ⟨((1207, -1424, -5560), (-4624,
    -3607, -80), (-3400, 4400, -1865)), 2, 1,
    18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0319 : BasePool := (.leaf ⟨((3367, -1820, -4444), (-4580,
    415, -3640), (1444, 5560, -1183)), 2, 2, 13,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0320 : BasePool := (.node gPool2p53_pool53_part_0318
    gPool2p53_pool53_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0321 : BasePool := (.leaf ⟨((2359, 3880, -3712), (-4312,
    3785, 1216), (3200, 2240, 4375)), 2, 3, 13,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0322 : BasePool := (.leaf ⟨((535, -3728, 4496), (-2320,
    -4279, -3272), (5360, -1480, -1865)), 2, 5, 9,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0323 : BasePool := (.node gPool2p53_pool53_part_0321
    gPool2p53_pool53_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0324 : BasePool := (.node gPool2p53_pool53_part_0320
    gPool2p53_pool53_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0325 : BasePool := (.leaf ⟨((-1865, -80, -5560), (4400,
    -3607, -1424), (-3400, -4624,
    1207)), 2, 6, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0326 : BasePool := (.leaf ⟨((-935, -1292, -5644), (3020,
    4769, -1592), (4940, -3160,
    -95)), 2, 6, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0327 : BasePool := (.node gPool2p53_pool53_part_0325
    gPool2p53_pool53_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0328 : BasePool := (.leaf ⟨((-985, 3820, 4340), (5588,
    1759,
    -280), (-1484, 4088,
    -3935)), 3, 1, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0329 : BasePool := (.leaf ⟨((-4583, 3356, -1460), (-3644,
    -3967, 2320), (340, 2720,
    5185)), 3, 1, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0330 : BasePool := (.node gPool2p53_pool53_part_0328
    gPool2p53_pool53_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0331 : BasePool := (.node gPool2p53_pool53_part_0327
    gPool2p53_pool53_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0332 : BasePool := (.node gPool2p53_pool53_part_0324
    gPool2p53_pool53_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0333 : BasePool := (.leaf ⟨((-2537, 2384, 4720), (4016,
    -2537,
    3440), (3440, 4720, -535)), 3, 1, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0334 : BasePool := (.leaf ⟨((1855, -4660, 3040), (5012,
    2791, 1220),
    (-2416, 2212, 4865)), 3, 1, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0335 : BasePool := (.node gPool2p53_pool53_part_0333
    gPool2p53_pool53_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0336 : BasePool := (.leaf ⟨((3481, -340, 4708), (1292,
    5695,
    -544),
    (-4540, 1360, 3455)), 3, 2, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0337 : BasePool := (.leaf ⟨((5215, 2060, 1720), (-524,
    -2905, 5068), (2632,
    -4660, -2399)), 3, 2, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0338 : BasePool := (.node gPool2p53_pool53_part_0336
    gPool2p53_pool53_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0339 : BasePool := (.node gPool2p53_pool53_part_0335
    gPool2p53_pool53_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0340 : BasePool := (.leaf ⟨((-1225, -4760, 3200), (3736,
    -3145,
    -3248), (4352, 1360, 3689)), 3, 3, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0341 : BasePool := (.leaf ⟨((-1207, 3400, -4624), (5560,
    1865, -80),
    (1424, -4400, -3607)), 3, 3, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0342 : BasePool := (.node gPool2p53_pool53_part_0340
    gPool2p53_pool53_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0343 : BasePool := (.leaf ⟨((-5119, 1180, -2608), (-892,
    -5735,
    -844), (-2720, -340, 5185)), 3, 3, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0344 : BasePool := (.leaf ⟨((2329, -340, -5372), (4372,
    -3295, 2104),
    (-3140, -4840, -1055)), 3, 3, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0345 : BasePool := (.node gPool2p53_pool53_part_0343
    gPool2p53_pool53_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0346 : BasePool := (.node gPool2p53_pool53_part_0342
    gPool2p53_pool53_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0347 : BasePool := (.node gPool2p53_pool53_part_0339
    gPool2p53_pool53_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0348 : BasePool := (.node gPool2p53_pool53_part_0332
    gPool2p53_pool53_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0349 : BasePool := (.leaf ⟨((-289, -3560,
    4652), (-5848, -95, -436), (340, -4660, -3545)), 3, 3, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0350 : BasePool := (.leaf ⟨((-2615, -3400, 4000),
    (-1720, 4777, 2936), (-4960, 136, -3127)), 3, 5, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0351 : BasePool := (.node gPool2p53_pool53_part_0349
    gPool2p53_pool53_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0352 : BasePool := (.leaf ⟨((-4385, -2056,
    -3308), (-3560, 95, 4660), (-1580, 5492, -1319)), 3, 5, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0353 : BasePool := (.leaf ⟨((3415, 3080, 3640),
    (3080, 1993, -4576), (-3640, 4576, -457)), 3, 5, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0354 : BasePool := (.node gPool2p53_pool53_part_0352
    gPool2p53_pool53_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0355 : BasePool := (.node gPool2p53_pool53_part_0351
    gPool2p53_pool53_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0356 : BasePool := (.leaf ⟨((-5015,
    -1360, -2720), (-2480, -1207, 5176), (-1760, 5576, 457)), 3, 6, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0357 : BasePool := (.leaf ⟨((-65, -2380,
    -5360), (5420, 2023, -964), (2240, -4964, 2177)), 3, 6, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0358 : BasePool := (.node gPool2p53_pool53_part_0356
    gPool2p53_pool53_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0359 : BasePool := (.leaf ⟨((2465, 2380,
    4760), (140, -5273, 2564), (5320, -964, -2273)), 3, 6, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0360 : BasePool := (.leaf ⟨((-65, -784, 5812),
    (-2240, 5375, 700), (-5420, -2212, -359)), 3, 6, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0361 : BasePool := (.node gPool2p53_pool53_part_0359
    gPool2p53_pool53_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0362 : BasePool := (.node gPool2p53_pool53_part_0358
    gPool2p53_pool53_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0363 : BasePool := (.node gPool2p53_pool53_part_0355
    gPool2p53_pool53_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0364 : BasePool := (.leaf ⟨((865, -5596, 1528), (5540,
    1255,
    1460), (-1720, 1228, 5471)), 3, 6, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0365 : BasePool := (.leaf ⟨((-4865,
    320, -3260), (-2800, 2623, 4436), (1700, 5236, -2023)), 3, 6, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0366 : BasePool := (.node gPool2p53_pool53_part_0364
    gPool2p53_pool53_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0367 : BasePool := (.leaf ⟨((-3425, -2776, 3868), (-760,
    -4385, -3820), (4700, -2732, 2201)), 3, 6, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0368 : BasePool := (.leaf ⟨((-1255, 4492, -3556), (-4340,
    1631, 3592), (3740, 3400, 2975)), 3, 6, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0369 : BasePool := (.node gPool2p53_pool53_part_0367
    gPool2p53_pool53_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0370 : BasePool := (.node gPool2p53_pool53_part_0366
    gPool2p53_pool53_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0371 : BasePool := (.leaf ⟨((-703, -704, -5780), (-5296,
    2497, 340), (2420, 5260, -935)), 4, 1, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0372 : BasePool := (.leaf ⟨((-1975, -4760, 2800), (616,
    -3145, -4912), (5488, -1360, 1559)), 4, 2, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0373 : BasePool := (.node gPool2p53_pool53_part_0371
    gPool2p53_pool53_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0374 : BasePool := (.leaf ⟨((3545, 340, 4660), (-884,
    -5695,
    1088), (4588, -1360, -3391)), 4, 2, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0375 : BasePool := (.leaf ⟨((-2585, 4340, -2980), (5236,
    2465, -952), (548, -3080, -4961)), 4, 2, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0376 : BasePool := (.node gPool2p53_pool53_part_0374
    gPool2p53_pool53_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0377 : BasePool := (.node gPool2p53_pool53_part_0373
    gPool2p53_pool53_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0378 : BasePool := (.node gPool2p53_pool53_part_0370
    gPool2p53_pool53_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0379 : BasePool := (.node gPool2p53_pool53_part_0363
    gPool2p53_pool53_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0380 : BasePool := (.node gPool2p53_pool53_part_0348
    gPool2p53_pool53_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0381 : BasePool := (.node gPool2p53_pool53_part_0317
    gPool2p53_pool53_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0382 : BasePool := (.leaf ⟨((-4375, -2240, -3200),
    (-1216,
    -3785, 4312),
    (-3712, 3880, 2359)), 4, 2, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0383 : BasePool := (.leaf ⟨((-2137, -4340, 3316), (-2380,
    -2465, -4760),
    (4916, -3080, -863)), 4, 3, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0384 : BasePool := (.node gPool2p53_pool53_part_0382
    gPool2p53_pool53_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0385 : BasePool := (.leaf ⟨((4265, -3944, 808), (3560,
    3145,
    -3440),
    (1880, 2992, 4681)), 4, 5, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0386 : BasePool := (.leaf ⟨((-4225, -1808, -3644), (1600,
    -5569, 908), (-3740,
    -340, 4505)), 4, 5, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0387 : BasePool := (.node gPool2p53_pool53_part_0385
    gPool2p53_pool53_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0388 : BasePool := (.node gPool2p53_pool53_part_0384
    gPool2p53_pool53_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0389 : BasePool := (.leaf ⟨((-4735, -2012, -2816), (-380,
    -4441,
    3812), (-3440, 3260, 3455)), 4, 5, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0390 : BasePool := (.leaf ⟨((1705, 4904, -2728), (-2840,
    -1705,
    -4840), (-4840, 2728, 1879)), 4, 5, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0391 : BasePool := (.node gPool2p53_pool53_part_0389
    gPool2p53_pool53_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0392 : BasePool := (.leaf ⟨((2945, -4604, 2128), (4060,
    665,
    -4180), (3040, 3572, 3521)), 4, 5, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0393 : BasePool := (.leaf ⟨((665, -908, -5756), (5620,
    1631,
    392),
    (1540, -5560, 1055)), 4, 6, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0394 : BasePool := (.node gPool2p53_pool53_part_0392
    gPool2p53_pool53_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0395 : BasePool := (.node gPool2p53_pool53_part_0391
    gPool2p53_pool53_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0396 : BasePool := (.node gPool2p53_pool53_part_0388
    gPool2p53_pool53_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0397 : BasePool := (.leaf ⟨((-2135, -2200, 5000),
    (-4760, 3383, -544), (-2680, -4256, -3017)), 4, 6, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0398 : BasePool := (.leaf ⟨((4735, -3460, 80), (-2980,
    -4007, 3076), (-1760, -2524, -4993)), 4, 6, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0399 : BasePool := (.node gPool2p53_pool53_part_0397
    gPool2p53_pool53_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0400 : BasePool := (.leaf ⟨((-1055, -1852, -5464),
    (4540, 3161, -1948), (3560, -4580, 865)), 4, 6, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0401 : BasePool := (.leaf ⟨((1985, 3712, 4084), (4720,
    -3391, 788), (2860, 3020, -4135)), 4, 6, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0402 : BasePool := (.node gPool2p53_pool53_part_0400
    gPool2p53_pool53_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0403 : BasePool := (.node gPool2p53_pool53_part_0399
    gPool2p53_pool53_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0404 : BasePool := (.leaf ⟨((-1151, 4132, 4000),
    (-5380, -2215, 740), (2032, -3524, 4225)), 1, 1, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0405 : BasePool := (.leaf ⟨((863, 4280, -3916), (4120,
    2335, 3460), (4084, -3260, -2663)), 1, 2, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0406 : BasePool := (.node gPool2p53_pool53_part_0404
    gPool2p53_pool53_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0407 : BasePool := (.leaf ⟨((-5567, 1844, -80), (556,
    1433, -5660), (-1760, -5380, -1535)), 3, 1, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0408 : BasePool := (.leaf ⟨((4609, -2788, -2320), (3460,
    4505, 1460), (1088, -2516, 5185)), 4, 1, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0409 : BasePool := (.node gPool2p53_pool53_part_0407
    gPool2p53_pool53_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0410 : BasePool := (.node gPool2p53_pool53_part_0406
    gPool2p53_pool53_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0411 : BasePool := (.node gPool2p53_pool53_part_0403
    gPool2p53_pool53_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0412 : BasePool := (.node gPool2p53_pool53_part_0396
    gPool2p53_pool53_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0413 : BasePool := (.leaf ⟨((-5065, -2720, -1160), (-352,
    2839, -5120), (2936, -4352, -2615)), 4, 1, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0414 : BasePool := (.leaf ⟨((-1063, -5684, 980), (-5684,
    863, -1160), (980, -1160, -5665)), 3, 1, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0415 : BasePool := (.node gPool2p53_pool53_part_0413
    gPool2p53_pool53_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0416 : BasePool := (.leaf ⟨((4327, -2380, -3164), (-980,
    -5185, 2560), (-3836, -1360, -4223)), 3, 2, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0417 : BasePool := (.leaf ⟨((3785, 40, -4480), (-3880,
    -2903, -3304), (-2240, 5096, -1847)), 3, 5, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0418 : BasePool := (.node gPool2p53_pool53_part_0416
    gPool2p53_pool53_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0419 : BasePool := (.node gPool2p53_pool53_part_0415
    gPool2p53_pool53_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0420 : BasePool := (.leaf ⟨((1193, 5000, 2824), (1160,
    2615,
    -5120), (-5624, 1600, -457)), 2, 2, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0421 : BasePool := (.leaf ⟨((-2665, -1040, -5120),
    (-4624,
    3145, 1768), (2432, 4840, -2249)), 4, 2, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0422 : BasePool := (.node gPool2p53_pool53_part_0420
    gPool2p53_pool53_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0423 : BasePool := (.leaf ⟨((-1985, -4960, 2420), (1424,
    -2945, -4868), (5332, -1060, 2201)), 4, 2, 11,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0424 : BasePool := (.leaf ⟨((3383, 2200, -4256), (4760,
    -2135, 2680), (-544, -5000, -3017)), 4, 2, 18,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0425 : BasePool := (.node gPool2p53_pool53_part_0423
    gPool2p53_pool53_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0426 : BasePool := (.node gPool2p53_pool53_part_0422
    gPool2p53_pool53_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0427 : BasePool := (.node gPool2p53_pool53_part_0419
    gPool2p53_pool53_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0428 : BasePool := (.leaf ⟨((2975, 3400, -3740), (3400,
    1865, 4400), (3740, -4400,
    -1025)), 4, 0, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0429 : BasePool := (.leaf ⟨((-833, -544, 5780), (-1456,
    -5633, -740), (5620, -1540,
    665)), 4, 1, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0430 : BasePool := (.node gPool2p53_pool53_part_0428
    gPool2p53_pool53_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0431 : BasePool := (.leaf ⟨((-935, 5660, 1220), (-3196,
    -1535, 4672), (4828, 80,
    3329)), 4, 2, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0432 : BasePool := (.leaf ⟨((-985, -5780, -140), (5660,
    -935, -1220), (1180, -340, 5735)),
    4, 0, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0433 : BasePool := (.node gPool2p53_pool53_part_0431
    gPool2p53_pool53_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0434 : BasePool := (.node gPool2p53_pool53_part_0430
    gPool2p53_pool53_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0435 : BasePool := (.leaf ⟨((-2355, -2790, 4590), (-3834,
    -2637, -3570), (3762,
    -4434, -765)), 0, 1, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0436 : BasePool := (.leaf ⟨((4513, -2216, -3020), (-584,
    -5087, 2860), (-3700, -1900,
    -4135)), 1, 1, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0437 : BasePool := (.node gPool2p53_pool53_part_0435
    gPool2p53_pool53_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0438 : BasePool := (.leaf ⟨((-487, -5716, 1220), (2284,
    -1313, -5240), (5380, 40,
    2335)), 1, 1, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0439 : BasePool := (.leaf ⟨((-3161, 1852, -4580), (4540,
    -1055, -3560), (-1948, -5464,
    -865)), 1, 1, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0440 : BasePool := (.node gPool2p53_pool53_part_0438
    gPool2p53_pool53_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0441 : BasePool := (.node gPool2p53_pool53_part_0437
    gPool2p53_pool53_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0442 : BasePool := (.node gPool2p53_pool53_part_0434
    gPool2p53_pool53_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0443 : BasePool := (.node gPool2p53_pool53_part_0427
    gPool2p53_pool53_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0444 : BasePool := (.node gPool2p53_pool53_part_0412
    gPool2p53_pool53_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0445 : BasePool := (.leaf ⟨((4223, -220, 4064),
    (3580, -2585, -3860), (1936, 5260, -1727)), 1, 2, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0446 : BasePool := (.leaf ⟨((-2593, 5176, -940),
    (-5224, -2657, -220), (-620, 740, 5785)), 3, 1, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0447 : BasePool := (.node gPool2p53_pool53_part_0445
    gPool2p53_pool53_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0448 : BasePool := (.leaf ⟨((-1985, -4960,
    -2420), (1424, -2945, 4868), (-5332, 1060, 2201)), 3, 3, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0449 : BasePool := (.leaf ⟨((2359, 3200,
    -4312), (-3712, 4375, 1216), (3880, 2240, 3785)), 4, 3, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0450 : BasePool := (.node gPool2p53_pool53_part_0448
    gPool2p53_pool53_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0451 : BasePool := (.node gPool2p53_pool53_part_0447
    gPool2p53_pool53_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0452 : BasePool := (.leaf ⟨((-4385, -1900, -3400),
    (-3820,
    3097, 3196), (760, 4604, -3553)), 4, 5, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0453 : BasePool := (.leaf ⟨((1985, -4720, 2860), (-3712,
    -3391, -3020), (4084, -788, -4135)), 2, 1, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0454 : BasePool := (.node gPool2p53_pool53_part_0452
    gPool2p53_pool53_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0455 : BasePool := (.leaf ⟨((1111, -280, 5752), (4648,
    -3415, -1064), (3400, 4760, -425)), 3, 3, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0456 : BasePool := (.leaf ⟨((3785, 4480, 40), (4352,
    -3689,
    1360), (1064, -848, -5705)), 4, 1, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0457 : BasePool := (.node gPool2p53_pool53_part_0455
    gPool2p53_pool53_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0458 : BasePool := (.node gPool2p53_pool53_part_0454
    gPool2p53_pool53_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0459 : BasePool := (.node gPool2p53_pool53_part_0451
    gPool2p53_pool53_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0460 : BasePool := (.leaf ⟨((-5085, -2490, 1530), (-870,
    4221, 3978), (-2790, 3222, -4029)), 0, 5, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0461 : BasePool := (.leaf ⟨((-665, -1540, -5620), (5756,
    -1055, -392), (-908, -5560, 1631)), 4, 2, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0462 : BasePool := (.node gPool2p53_pool53_part_0460
    gPool2p53_pool53_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0463 : BasePool := (.leaf ⟨((5635, 230, 1610), (1150,
    -4669,
    -3358), (1150, 3542, -4531)), 4, 6, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0464 : BasePool := (.leaf ⟨((-95, -3560, 4660), (-3160,
    -3895, -3040), (4940, -2560, -1855)), 1, 0, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0465 : BasePool := (.node gPool2p53_pool53_part_0463
    gPool2p53_pool53_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0466 : BasePool := (.node gPool2p53_pool53_part_0462
    gPool2p53_pool53_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0467 : BasePool := (.leaf ⟨((-2327, -4736, 2560), (4736,
    -3127, -1480), (2560, 1480, 5065)), 1, 1,
    6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0468 : BasePool := (.leaf ⟨((2431, 5308, -560), (3740,
    -1255, 4340), (3808, -2156, -3905)), 1, 1, 17,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0469 : BasePool := (.node gPool2p53_pool53_part_0467
    gPool2p53_pool53_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0470 : BasePool := (.leaf ⟨((2665, 3904, 3472), (-2240,
    4375, -3200), (-4720, 128, 3479)), 1, 5, 10,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0471 : BasePool := (.leaf ⟨((-1985, 4912, -2516), (-5120,
    -641, 2788), (2060, 3140, 4505)), 1, 6, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0472 : BasePool := (.node gPool2p53_pool53_part_0470
    gPool2p53_pool53_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0473 : BasePool := (.node gPool2p53_pool53_part_0469
    gPool2p53_pool53_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0474 : BasePool := (.node gPool2p53_pool53_part_0466
    gPool2p53_pool53_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0475 : BasePool := (.node gPool2p53_pool53_part_0459
    gPool2p53_pool53_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0476 : BasePool := (.leaf ⟨((3295, -940, 4760), (-4076,
    2585, 3332), (-2632, -5180,
    799)), 4, 2, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0477 : BasePool := (.leaf ⟨((-1943, -3040, -4624),
    (-4000,
    -2615, 3400), (-3824, 4280,
    -1207)), 4, 2, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0478 : BasePool := (.node gPool2p53_pool53_part_0476
    gPool2p53_pool53_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0479 : BasePool := (.leaf ⟨((2023, -2380, 4964), (5420,
    -65,
    -2240), (964, 5360,
    2177)), 4, 2, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0480 : BasePool := (.leaf ⟨((-1985, 1040, 5420), (5120,
    2497, 1396), (-2060, 5204,
    -1753)), 4, 5, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0481 : BasePool := (.node gPool2p53_pool53_part_0479
    gPool2p53_pool53_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0482 : BasePool := (.node gPool2p53_pool53_part_0478
    gPool2p53_pool53_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0483 : BasePool := (.leaf ⟨((-4825, 124, -3332), (3260,
    -1055, -4760),
    (-700, -5768, 799)), 4, 6, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0484 : BasePool := (.leaf ⟨((-4505, 3740, -340), (1460,
    1255, -5540), (-3460,
    -4340, -1895)), 4, 0, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0485 : BasePool := (.node gPool2p53_pool53_part_0483
    gPool2p53_pool53_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0486 : BasePool := (.leaf ⟨((4865, -2800, 1700), (320,
    -2623, -5236),
    (3260, 4436, -2023)), 1, 6, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0487 : BasePool := (.leaf ⟨((5815, 752, -136), (-80,
    -439,
    -5848), (-760,
    5800, -425)), 4, 6, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0488 : BasePool := (.node gPool2p53_pool53_part_0486
    gPool2p53_pool53_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0489 : BasePool := (.node gPool2p53_pool53_part_0485
    gPool2p53_pool53_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0490 : BasePool := (.node gPool2p53_pool53_part_0482
    gPool2p53_pool53_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0491 : BasePool := (.leaf ⟨((-1985, -4912, 2516), (5120,
    -641, 2788), (-2060, 3140, 4505)), 4, 6, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0492 : BasePool := (.leaf ⟨((985, -5588, 1484), (3820,
    1759,
    4088), (-4340, 280, 3935)), 2, 6, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0493 : BasePool := (.node gPool2p53_pool53_part_0491
    gPool2p53_pool53_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0494 : BasePool := (.leaf ⟨((-4681, -1880, 2992), (-808,
    -4265,
    -3944), (3440, -3560, 3145)), 4, 2, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0495 : BasePool := (.leaf ⟨((-353, 5800, 796), (-1720,
    -865,
    5540),
    (5596, 100, 1753)), 1, 2, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0496 : BasePool := (.node gPool2p53_pool53_part_0494
    gPool2p53_pool53_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0497 : BasePool := (.node gPool2p53_pool53_part_0493
    gPool2p53_pool53_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0498 : BasePool := (.leaf ⟨((2135, 4760, -2680), (2200,
    -3383,
    -4256), (-5000, 544, -3017)), 1, 6, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0499 : BasePool := (.leaf ⟨((-5705, 1192, -656), (1240,
    5719, -392),
    (560, -520, -5815)), 1, 6, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0500 : BasePool := (.node gPool2p53_pool53_part_0498
    gPool2p53_pool53_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0501 : BasePool := (.leaf ⟨((2329, 5380, -172), (5372,
    -2335, -296),
    (-340, -40, -5855)), 2, 3, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0502 : BasePool := (.leaf ⟨((863, -3080, 4916), (4760,
    -2465, -2380), (3316,
    4340, 2137)), 3, 3, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0503 : BasePool := (.node gPool2p53_pool53_part_0501
    gPool2p53_pool53_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0504 : BasePool := (.node gPool2p53_pool53_part_0500
    gPool2p53_pool53_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0505 : BasePool := (.node gPool2p53_pool53_part_0497
    gPool2p53_pool53_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0506 : BasePool := (.node gPool2p53_pool53_part_0490
    gPool2p53_pool53_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0507 : BasePool := (.node gPool2p53_pool53_part_0475
    gPool2p53_pool53_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0508 : BasePool := (.node gPool2p53_pool53_part_0444
    gPool2p53_pool53_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0509 : BasePool := (.node gPool2p53_pool53_part_0381
    gPool2p53_pool53_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p53_pool53_part_0510 : BasePool := (.node gPool2p53_pool53_part_0254
    gPool2p53_pool53_part_0509)

/-- Generated certificate root. -/
noncomputable def pool53 : BasePool := gPool2p53_pool53_part_0510

theorem pool53_ok : poolValid 17 23 dirs17 dirs23 pool53 = true := by
  decide +kernel

end Sun273568.Quad.Geo2
