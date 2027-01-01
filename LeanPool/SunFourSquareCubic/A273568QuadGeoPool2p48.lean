/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable2

/-! # Quad Geo Pool2p48 -/

@[expose] public section

namespace Sun273568.Quad.Geo2
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool48` for the quad geo pool2p48 case. -/
noncomputable abbrev gPool2p48_pool48_part_0000 : BasePool := (.leaf ⟨((1225, -1240, 5600), (5416,
    2135, -712), (-1888, 5320, 1591)), 4, 2, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0001 : BasePool := (.leaf ⟨((-4415, 3860, 80), (-1844,
    -2215,
    5108), (3392, 3820, 2881)), 4, 2, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0002 : BasePool := (.node gPool2p48_pool48_part_0000
    gPool2p48_pool48_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0003 : BasePool := (.leaf ⟨((5593, 1220, -1276), (-1700,
    4865,
    -2800), (476, 3040, 4993)), 4, 2, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0004 : BasePool := (.leaf ⟨((2471, -4940, 1972), (5228,
    1855, -1904),
    (980, 2560, 5185)), 4, 3, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0005 : BasePool := (.node gPool2p48_pool48_part_0003
    gPool2p48_pool48_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0006 : BasePool := (.node gPool2p48_pool48_part_0002
    gPool2p48_pool48_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0007 : BasePool := (.leaf ⟨((5033, 1240, -2744), (-2200,
    -2135,
    -5000), (-2056, 5320, -1367)), 4, 3, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0008 : BasePool := (.leaf ⟨((4279, -2800, -2872), (-2128,
    1975,
    -5096), (3400, 4760, 425)), 4, 3, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0009 : BasePool := (.node gPool2p48_pool48_part_0007
    gPool2p48_pool48_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0010 : BasePool := (.leaf ⟨((679, -5572, 1700), (-3260,
    1055,
    4760), (-4828, -1496, -2975)), 4, 4, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0011 : BasePool := (.leaf ⟨((425, 3400, -4760), (5752,
    -1111, -280),
    (-1064, -4648, -3415)), 4, 4, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0012 : BasePool := (.node gPool2p48_pool48_part_0010
    gPool2p48_pool48_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0013 : BasePool := (.node gPool2p48_pool48_part_0009
    gPool2p48_pool48_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0014 : BasePool := (.node gPool2p48_pool48_part_0006
    gPool2p48_pool48_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0015 : BasePool := (.leaf ⟨((4681, -808, 3440),
    (1880, -4265, -3560), (2992, 3944, -3145)), 4, 4, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0016 : BasePool := (.leaf ⟨((-4865, -2980, -1360),
    (700, 1433, -5644), (3200, -4844, -833)), 4, 6, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0017 : BasePool := (.node gPool2p48_pool48_part_0015
    gPool2p48_pool48_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0018 : BasePool := (.leaf ⟨((-1705, 5176, -2168),
    (-5560, -1865, -80), (-760, 2032, 5449)), 4, 6, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0019 : BasePool := (.leaf ⟨((2465, -4760, 2380), (-5320,
    -2273, 964), (140, -2564, -5273)), 4, 6, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0020 : BasePool := (.node gPool2p48_pool48_part_0018
    gPool2p48_pool48_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0021 : BasePool := (.node gPool2p48_pool48_part_0017
    gPool2p48_pool48_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0022 : BasePool := (.leaf ⟨((5215, 524, -2632),
    (2060, 2905, 4660), (1720, -5068, 2399)), 4, 6, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0023 : BasePool := (.leaf ⟨((-4865, 3260, 320), (-1700,
    -2023, -5236), (-2800, -4436, 2623)), 4, 6, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0024 : BasePool := (.node gPool2p48_pool48_part_0022
    gPool2p48_pool48_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0025 : BasePool := (.leaf ⟨((-2465, 140, -5320),
    (2380, 5273, -964), (4760, -2564, -2273)), 4, 6, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0026 : BasePool := (.leaf ⟨((935, -2420, 5260), (5780,
    703, -704), (-340, 5296, 2497)), 4, 6, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0027 : BasePool := (.node gPool2p48_pool48_part_0025
    gPool2p48_pool48_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0028 : BasePool := (.node gPool2p48_pool48_part_0024
    gPool2p48_pool48_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0029 : BasePool := (.node gPool2p48_pool48_part_0021
    gPool2p48_pool48_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0030 : BasePool := (.node gPool2p48_pool48_part_0014
    gPool2p48_pool48_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0031 : BasePool := (.leaf ⟨((5015, 1360, -2720), (-1360,
    5695, 340), (2720, 340, 5185)), 4, 0, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0032 : BasePool := (.leaf ⟨((3645,
    -1290, -4410), (-2922, -4995, -954), (-3546, 2790, -3747)), 0, 3, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0033 : BasePool := (.node gPool2p48_pool48_part_0031
    gPool2p48_pool48_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0034 : BasePool := (.leaf ⟨((-425, -4760, 3400), (5848,
    -425, 136), (136, 3400, 4777)), 1, 3, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0035 : BasePool := (.leaf ⟨((535,
    5360, 2320), (-5680, -65, 1460), (1360, -2380, 5185)), 3, 0, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0036 : BasePool := (.node gPool2p48_pool48_part_0034
    gPool2p48_pool48_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0037 : BasePool := (.node gPool2p48_pool48_part_0033
    gPool2p48_pool48_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0038 : BasePool := (.leaf ⟨((-819, 4758, -3330), (3558,
    3069, 3510), (4590, -1530, -3315)), 0, 1, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0039 : BasePool := (.leaf ⟨((-333, 5730, -1206), (5406,
    765,
    2142), (2250, -990, -5325)), 0, 3, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0040 : BasePool := (.node gPool2p48_pool48_part_0038
    gPool2p48_pool48_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0041 : BasePool := (.leaf ⟨((-333, -5406, 2250), (-5730,
    765, 990), (-1206, -2142, -5325)), 0, 4, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0042 : BasePool := (.leaf ⟨((4653,
    -654, -3510), (3570, 765, 4590), (-54, -5778, 1005)), 0, 4, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0043 : BasePool := (.node gPool2p48_pool48_part_0041
    gPool2p48_pool48_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0044 : BasePool := (.node gPool2p48_pool48_part_0040
    gPool2p48_pool48_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0045 : BasePool := (.node gPool2p48_pool48_part_0037
    gPool2p48_pool48_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0046 : BasePool := (.leaf ⟨((-665, -5420, 2140), (5068,
    -1601, -2480), (2876, 1568, 4865)), 1, 1, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0047 : BasePool := (.leaf ⟨((-2839, 4448, -2560), (-2720,
    -3785, -3560), (-4352, -536, 3895)), 1, 1, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0048 : BasePool := (.node gPool2p48_pool48_part_0046
    gPool2p48_pool48_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0049 : BasePool := (.leaf ⟨((5185, -2240, -1580), (-1904,
    -5375, 1372), (-1972, -700, -5479)), 1, 3, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0050 : BasePool := (.leaf ⟨((4903, -380, -3196), (2140,
    4735, 2720), (2404, -3440, 4097)), 2, 2, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0051 : BasePool := (.node gPool2p48_pool48_part_0049
    gPool2p48_pool48_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0052 : BasePool := (.node gPool2p48_pool48_part_0048
    gPool2p48_pool48_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0053 : BasePool := (.leaf ⟨((-3479, 4720, 128), (-3472,
    -2665, 3904), (3200, 2240, 4375)), 2, 2, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0054 : BasePool := (.leaf ⟨((-1601, -5420, 1568), (5068,
    -665, 2876), (-2480, 2140, 4865)), 2, 3, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0055 : BasePool := (.node gPool2p48_pool48_part_0053
    gPool2p48_pool48_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0056 : BasePool := (.leaf ⟨((3175, -3260, -3700), (-4924,
    -2335, -2168), (-268, 4280, -4001)), 2, 3, 14,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0057 : BasePool := (.leaf ⟨((-2657, 220, -5224), (740,
    -5785, -620), (-5176, -940, 2593)), 2, 3, 15,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0058 : BasePool := (.node gPool2p48_pool48_part_0056
    gPool2p48_pool48_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0059 : BasePool := (.node gPool2p48_pool48_part_0055
    gPool2p48_pool48_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0060 : BasePool := (.node gPool2p48_pool48_part_0052
    gPool2p48_pool48_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0061 : BasePool := (.node gPool2p48_pool48_part_0045
    gPool2p48_pool48_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0062 : BasePool := (.node gPool2p48_pool48_part_0030
    gPool2p48_pool48_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0063 : BasePool := (.leaf ⟨((3545, -4660, 340), (-4588,
    -3391,
    1360), (-884, -1088, -5695)), 2, 4, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0064 : BasePool := (.leaf ⟨((-4735, 380, -3440), (-2012,
    4441, 3260),
    (2816, 3812, -3455)), 2, 4, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0065 : BasePool := (.node gPool2p48_pool48_part_0063
    gPool2p48_pool48_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0066 : BasePool := (.leaf ⟨((4199, 3668, -1820), (-2380,
    65,
    -5360),
    (-3332, 4576, 1535)), 2, 4, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0067 : BasePool := (.leaf ⟨((5015, 2384, 1888), (1360,
    -5015, 2720), (2720,
    -1888, -4841)), 2, 6, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0068 : BasePool := (.node gPool2p48_pool48_part_0066
    gPool2p48_pool48_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0069 : BasePool := (.node gPool2p48_pool48_part_0065
    gPool2p48_pool48_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0070 : BasePool := (.leaf ⟨((2177, -5360, -964), (-2240,
    65,
    -5420), (4964, 2380, -2023)), 3, 2, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0071 : BasePool := (.leaf ⟨((2977, 1064, -4940), (-1064,
    -5473,
    -1820), (-4940, 1820, -2585)), 3, 4, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0072 : BasePool := (.node gPool2p48_pool48_part_0070
    gPool2p48_pool48_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0073 : BasePool := (.leaf ⟨((1759, 5588, 280), (3820,
    -985,
    -4340), (-4088, 1484, -3935)), 3, 4, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0074 : BasePool := (.leaf ⟨((-3895, 3160, -3040), (-88,
    4009, 4280),
    (4384, 2888, -2615)), 3, 4, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0075 : BasePool := (.node gPool2p48_pool48_part_0073
    gPool2p48_pool48_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0076 : BasePool := (.node gPool2p48_pool48_part_0072
    gPool2p48_pool48_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0077 : BasePool := (.node gPool2p48_pool48_part_0069
    gPool2p48_pool48_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0078 : BasePool := (.leaf ⟨((1055, 5560, -1540),
    (392, -1631, -5620), (-5756, 908, -665)), 3, 4, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0079 : BasePool := (.leaf ⟨((3745, -1612, 4216), (4340,
    2791, -2788), (-1240, 4900, 2975)), 3, 6, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0080 : BasePool := (.node gPool2p48_pool48_part_0078
    gPool2p48_pool48_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0081 : BasePool := (.leaf ⟨((-1055, -5464, 1852),
    (3560, 865, 4580), (-4540, 1948, 3161)), 3, 6, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0082 : BasePool := (.leaf ⟨((1055, 4840, -3140), (-4568,
    -1249, -3460), (-3524, 3068, 3545)), 4, 1, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0083 : BasePool := (.node gPool2p48_pool48_part_0081
    gPool2p48_pool48_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0084 : BasePool := (.node gPool2p48_pool48_part_0080
    gPool2p48_pool48_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0085 : BasePool := (.leaf ⟨((4769, -2408,
    -2420), (3400, 2975, 3740), (-308, -4444, 3815)), 4, 1, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0086 : BasePool := (.leaf ⟨((935, -2420, 5260),
    (-1292, -5281, -2200), (5644, -808, -1375)), 4, 1, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0087 : BasePool := (.node gPool2p48_pool48_part_0085
    gPool2p48_pool48_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0088 : BasePool := (.leaf ⟨((4199, -1820,
    -3668), (-3332, 1535, -4576), (2380, 5360, 65)), 4, 2, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0089 : BasePool := (.leaf ⟨((-3785, 1760, -4120),
    (-2656, -5225, 208), (-3608, 2000, 4169)), 4, 3, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0090 : BasePool := (.node gPool2p48_pool48_part_0088
    gPool2p48_pool48_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0091 : BasePool := (.node gPool2p48_pool48_part_0087
    gPool2p48_pool48_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0092 : BasePool := (.node gPool2p48_pool48_part_0084
    gPool2p48_pool48_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0093 : BasePool := (.node gPool2p48_pool48_part_0077
    gPool2p48_pool48_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0094 : BasePool := (.leaf ⟨((-1433, -2980, 4844), (-700,
    -4865, -3200), (5644, -1360, 833)), 4, 3, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0095 : BasePool := (.leaf ⟨((-1249, 4840, -3068), (4568,
    -1055, -3524), (-3460, -3140, -3545)), 4, 3, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0096 : BasePool := (.node gPool2p48_pool48_part_0094
    gPool2p48_pool48_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0097 : BasePool := (.leaf ⟨((5303, -2504, -80), (2104,
    4553,
    -3040), (1360, 2720, 5015)), 4, 4, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0098 : BasePool := (.leaf ⟨((3041, -2888, -4100), (-5000,
    -1375, -2740), (388, 4916, -3175)), 4, 4, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0099 : BasePool := (.node gPool2p48_pool48_part_0097
    gPool2p48_pool48_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0100 : BasePool := (.node gPool2p48_pool48_part_0096
    gPool2p48_pool48_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0101 : BasePool := (.leaf ⟨((4385, -3860, 520), (3820,
    4415,
    560), (-760, -80, 5815)), 4, 0, 12,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0102 : BasePool := (.leaf ⟨((-4865, -2140, -2480), (700,
    -5017, 2956), (-3200, 2156, 4417)), 3, 6, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0103 : BasePool := (.node gPool2p48_pool48_part_0101
    gPool2p48_pool48_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0104 : BasePool := (.leaf ⟨((1955, -782, -5474), (3910,
    4301, 782), (3910, -3910, 1955)), 4, 6, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0105 : BasePool := (.leaf ⟨((-851, 3818, -4370), (-782,
    4301, 3910), (5750, 1150, -115)), 3, 4, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0106 : BasePool := (.node gPool2p48_pool48_part_0104
    gPool2p48_pool48_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0107 : BasePool := (.node gPool2p48_pool48_part_0103
    gPool2p48_pool48_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0108 : BasePool := (.node gPool2p48_pool48_part_0100
    gPool2p48_pool48_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0109 : BasePool := (.leaf ⟨((1357, -1610, 5474), (-5474,
    -1955, 782), (1610, -5290, -1955)), 2, 3,
    4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0110 : BasePool := (.leaf ⟨((1921, -4828, -2720), (5372,
    2329, -340), (1360, -2380, 5185)), 3, 4, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0111 : BasePool := (.node gPool2p48_pool48_part_0109
    gPool2p48_pool48_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0112 : BasePool := (.leaf ⟨((-3059, 1610, -4738), (4370,
    3565, -1610), (2438, -4370, -3059)), 4, 3, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0113 : BasePool := (.leaf ⟨((-3785, -2720, -3560), (2240,
    -5185, 1580), (-3880, -340, 4385)), 1, 0, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0114 : BasePool := (.node gPool2p48_pool48_part_0112
    gPool2p48_pool48_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0115 : BasePool := (.node gPool2p48_pool48_part_0111
    gPool2p48_pool48_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0116 : BasePool := (.leaf ⟨((-3197, 4370, 2254), (4646,
    3565, -322), (-1610, 1610, -5405)), 3, 2,
    14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0117 : BasePool := (.leaf ⟨((-3315, -3330, -3510), (2754,
    -4797, 1950), (-3978, -546, 4275)), 0, 4, 17,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0118 : BasePool := (.node gPool2p48_pool48_part_0116
    gPool2p48_pool48_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0119 : BasePool := (.leaf ⟨((-3315, -4770, -810), (2754,
    -1053, -5070), (3978, -3246, 2835)), 0, 1,
    17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0120 : BasePool := (.leaf ⟨((-2637, 2790, -4434), (-3834,
    2355, 3762), (3570, 4590, 765)), 0, 3, 14,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0121 : BasePool := (.node gPool2p48_pool48_part_0119
    gPool2p48_pool48_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0122 : BasePool := (.node gPool2p48_pool48_part_0118
    gPool2p48_pool48_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0123 : BasePool := (.node gPool2p48_pool48_part_0115
    gPool2p48_pool48_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0124 : BasePool := (.node gPool2p48_pool48_part_0108
    gPool2p48_pool48_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0125 : BasePool := (.node gPool2p48_pool48_part_0093
    gPool2p48_pool48_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0126 : BasePool := (.node gPool2p48_pool48_part_0062
    gPool2p48_pool48_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0127 : BasePool := (.leaf ⟨((535, 1360, 5680), (-2896,
    5015,
    -928), (-5072, -2720, 1129)), 1, 2, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0128 : BasePool := (.leaf ⟨((-287, -700, -5816), (4100,
    4135, -700),
    (4184, -4100, 287)), 3, 2, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0129 : BasePool := (.node gPool2p48_pool48_part_0127
    gPool2p48_pool48_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0130 : BasePool := (.leaf ⟨((2201, 3820, 3868), (-2732,
    4385, -2776),
    (-4700, -760, 3425)), 4, 2, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0131 : BasePool := (.leaf ⟨((-5185, 2740, -80), (-2516,
    -4825, -2188),
    (-1088, -1900, 5441)), 4, 2, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0132 : BasePool := (.node gPool2p48_pool48_part_0130
    gPool2p48_pool48_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0133 : BasePool := (.node gPool2p48_pool48_part_0129
    gPool2p48_pool48_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0134 : BasePool := (.leaf ⟨((-2239, -4340, -3248),
    (-3052,
    -1895, 4636), (-4480, 3460, -1535)), 4, 3, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0135 : BasePool := (.leaf ⟨((-3785, -4120, -1760), (3608,
    -4169, 2000), (-2656, 208, 5225)), 3, 4, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0136 : BasePool := (.node gPool2p48_pool48_part_0134
    gPool2p48_pool48_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0137 : BasePool := (.leaf ⟨((289, -5320, -2452), (952,
    2465, -5236), (5780, -140, 985)), 4, 3, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0138 : BasePool := (.leaf ⟨((-4063, -2284, 3560), (2516,
    2663,
    4580), (-3400, 4700, -865)), 1, 1, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0139 : BasePool := (.node gPool2p48_pool48_part_0137
    gPool2p48_pool48_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0140 : BasePool := (.node gPool2p48_pool48_part_0136
    gPool2p48_pool48_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0141 : BasePool := (.node gPool2p48_pool48_part_0133
    gPool2p48_pool48_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0142 : BasePool := (.leaf ⟨((-2465, 2380,
    -4760), (140, -5215, -2680), (-5320, -1240, 2135)), 1, 0, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0143 : BasePool := (.leaf ⟨((4995, 2790,
    1290), (954, -3747, 4410), (2922, -3546, -3645)), 0, 4, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0144 : BasePool := (.node gPool2p48_pool48_part_0142
    gPool2p48_pool48_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0145 : BasePool := (.leaf ⟨((-1895,
    -3460, -4340), (-340, -4505, 3740), (-5540, 1460, 1255)), 3, 0, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0146 : BasePool := (.leaf ⟨((-4947,
    -1530, 2754), (-2646, -765, -5178), (1710, -5610, -45)), 0, 2, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0147 : BasePool := (.node gPool2p48_pool48_part_0145
    gPool2p48_pool48_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0148 : BasePool := (.node gPool2p48_pool48_part_0144
    gPool2p48_pool48_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0149 : BasePool := (.leaf ⟨((-2663, 2284, -4700), (2516,
    -4063, -3400), (-4580, -3560, 865)), 1, 4, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0150 : BasePool := (.leaf ⟨((3745, 4216, 1612), (1240,
    -2975, 4900), (4340, -2788, -2791)), 1, 6, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0151 : BasePool := (.node gPool2p48_pool48_part_0149
    gPool2p48_pool48_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0152 : BasePool := (.leaf ⟨((-3785, -3560, 2720), (536,
    -3895, -4352), (4448, -2560, 2839)), 2, 2, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0153 : BasePool := (.leaf ⟨((-4375, 3200, -2240), (3712,
    2359, -3880), (-1216, -4312, -3785)), 2, 4, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0154 : BasePool := (.node gPool2p48_pool48_part_0152
    gPool2p48_pool48_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0155 : BasePool := (.node gPool2p48_pool48_part_0151
    gPool2p48_pool48_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0156 : BasePool := (.node gPool2p48_pool48_part_0148
    gPool2p48_pool48_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0157 : BasePool := (.node gPool2p48_pool48_part_0141
    gPool2p48_pool48_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0158 : BasePool := (.leaf ⟨((415, -1880, 5540), (-1480,
    -5407, -1724), (5660, -1276, -857)),
    2, 6, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0159 : BasePool := (.leaf ⟨((-1855, -2416, -5012),
    (-3040,
    4865, -1220), (4660, 2212, -2791)), 2,
    6, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0160 : BasePool := (.node gPool2p48_pool48_part_0158
    gPool2p48_pool48_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0161 : BasePool := (.leaf ⟨((-1025, -3344, -4708),
    (-1760,
    4735, -2980), (5500, 892, -1831)),
    2, 6, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0162 : BasePool := (.leaf ⟨((551, 2380, -5332), (-5068,
    -2465, -1624), (-2900, 4760, 1825)), 3, 2,
    2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0163 : BasePool := (.node gPool2p48_pool48_part_0161
    gPool2p48_pool48_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0164 : BasePool := (.node gPool2p48_pool48_part_0160
    gPool2p48_pool48_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0165 : BasePool := (.leaf ⟨((-2273, 4760, -2564), (-5320,
    -2465, 140), (-964, 2380,
    5273)), 3, 2, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0166 : BasePool := (.leaf ⟨((865, 100, -5800), (-4700,
    -3425, -760), (-3400, 4760, -425)),
    2, 0, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0167 : BasePool := (.node gPool2p48_pool48_part_0165
    gPool2p48_pool48_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0168 : BasePool := (.leaf ⟨((573, 3150, -4914), (-4914,
    2925, 1302), (3150, 3990, 2925)),
    0, 3, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0169 : BasePool := (.leaf ⟨((2215, 2980, -4540), (-5372,
    1921, -1360), (796, 4672, 3455)), 2, 4,
    11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0170 : BasePool := (.node gPool2p48_pool48_part_0168
    gPool2p48_pool48_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0171 : BasePool := (.node gPool2p48_pool48_part_0167
    gPool2p48_pool48_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0172 : BasePool := (.node gPool2p48_pool48_part_0164
    gPool2p48_pool48_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0173 : BasePool := (.leaf ⟨((3391, 1088, 4660), (1360,
    -5695, 340), (4588, 884,
    -3545)), 3, 1, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0174 : BasePool := (.leaf ⟨((-935, -4420, -3740), (-548,
    3839, -4400), (5764, -352,
    -1025)), 3, 4, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0175 : BasePool := (.node gPool2p48_pool48_part_0173
    gPool2p48_pool48_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0176 : BasePool := (.leaf ⟨((-115, -3910, -4370), (5198,
    1955, -1886), (2714,
    -3910, 3427)), 2, 2, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0177 : BasePool := (.leaf ⟨((-935, 4420, 3740), (-5260,
    935,
    -2420), (-2420, -3740,
    3815)), 2, 0, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0178 : BasePool := (.node gPool2p48_pool48_part_0176
    gPool2p48_pool48_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0179 : BasePool := (.node gPool2p48_pool48_part_0175
    gPool2p48_pool48_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0180 : BasePool := (.leaf ⟨((-457, -3640, 4576), (3640,
    3415, 3080),
    (-4576, 3080, 1993)), 2, 3, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0181 : BasePool := (.leaf ⟨((-4225, 2756, 2992), (-3740,
    -935, -4420),
    (-1600, -5092, 2431)), 2, 6, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0182 : BasePool := (.node gPool2p48_pool48_part_0180
    gPool2p48_pool48_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0183 : BasePool := (.leaf ⟨((3047, -2740, 4196), (-3860,
    -4415, -80),
    (3196, -2720, -4097)), 1, 2, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0184 : BasePool := (.leaf ⟨((-2777, 5164, -140), (-4564,
    -2527, -2680),
    (-2420, -1160, 5215)), 1, 1, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0185 : BasePool := (.node gPool2p48_pool48_part_0183
    gPool2p48_pool48_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0186 : BasePool := (.node gPool2p48_pool48_part_0182
    gPool2p48_pool48_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0187 : BasePool := (.node gPool2p48_pool48_part_0179
    gPool2p48_pool48_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0188 : BasePool := (.node gPool2p48_pool48_part_0172
    gPool2p48_pool48_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0189 : BasePool := (.node gPool2p48_pool48_part_0157
    gPool2p48_pool48_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0190 : BasePool := (.leaf ⟨((-2527,
    4564, -2680), (-5164, -2777, 140), (-1160, 2420, 5215)), 3, 1, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0191 : BasePool := (.leaf ⟨((991, 5780,
    -88), (-5588, 935, -1516), (-1480, 340, 5665)), 4, 3, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0192 : BasePool := (.node gPool2p48_pool48_part_0190
    gPool2p48_pool48_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0193 : BasePool := (.leaf ⟨((5471, -2060,
    472), (1972, 4505, -3196), (760, 3140, 4895)), 4, 3, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0194 : BasePool := (.leaf ⟨((-289, -5780, 952),
    (-340, -935, -5780), (5848, -340, -289)), 4, 3, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0195 : BasePool := (.node gPool2p48_pool48_part_0193
    gPool2p48_pool48_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0196 : BasePool := (.node gPool2p48_pool48_part_0192
    gPool2p48_pool48_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0197 : BasePool := (.leaf ⟨((-4135, 1900,
    3700), (700, -4825, 3260), (4100, 2740, 3175)), 4, 0, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0198 : BasePool := (.leaf ⟨((1965, -630, 5490),
    (-5526, -243, 1950), (18, -5826, -675)), 0, 1, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0199 : BasePool := (.node gPool2p48_pool48_part_0197
    gPool2p48_pool48_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0200 : BasePool := (.leaf ⟨((1225, -4352, 3736),
    (3200, 3689, 3248), (-4760, 1360, 3145)), 1, 6, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0201 : BasePool := (.leaf ⟨((2465, 2380, 4760), (-5236,
    2023, 1700), (-952, -4964, 2975)), 3, 4, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0202 : BasePool := (.node gPool2p48_pool48_part_0200
    gPool2p48_pool48_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0203 : BasePool := (.node gPool2p48_pool48_part_0199
    gPool2p48_pool48_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0204 : BasePool := (.node gPool2p48_pool48_part_0196
    gPool2p48_pool48_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0205 : BasePool := (.leaf ⟨((-3145, 1360,
    4760), (4624, -1207, 3400), (1768, 5576, -425)), 3, 4, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0206 : BasePool := (.leaf ⟨((3415, -3640, 3080),
    (3976, 4265, 632), (-2632, 1720, 4951)), 4, 3, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0207 : BasePool := (.node gPool2p48_pool48_part_0205
    gPool2p48_pool48_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0208 : BasePool := (.leaf ⟨((-2585, -5260, -220),
    (-2356, 1375, -5192), (4708, -2200, -2719)), 4, 3, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0209 : BasePool := (.leaf ⟨((-3145, -3560, -3440),
    (-4760, 1055, 3260), (-1360, 4540, -3455)), 4, 0, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0210 : BasePool := (.node gPool2p48_pool48_part_0208
    gPool2p48_pool48_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0211 : BasePool := (.node gPool2p48_pool48_part_0207
    gPool2p48_pool48_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0212 : BasePool := (.leaf ⟨((935, 3020,
    4940), (3740, -4135, 1820), (4420, 2860, -2585)), 1, 0, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0213 : BasePool := (.leaf ⟨((3545, -3140, 3460),
    (340, 4505, 3740), (-4660, -2060, 2905)), 4, 0, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0214 : BasePool := (.node gPool2p48_pool48_part_0212
    gPool2p48_pool48_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0215 : BasePool := (.leaf ⟨((-4063, -1816,
    -3820), (-4216, 1313, 3860), (-340, 5420, -2215)), 1, 4, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0216 : BasePool := (.leaf ⟨((5695, 1360, -340),
    (-544, 3455, 4708), (1292, -4540, 3481)), 2, 2, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0217 : BasePool := (.node gPool2p48_pool48_part_0215
    gPool2p48_pool48_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0218 : BasePool := (.node gPool2p48_pool48_part_0214
    gPool2p48_pool48_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0219 : BasePool := (.node gPool2p48_pool48_part_0211
    gPool2p48_pool48_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0220 : BasePool := (.node gPool2p48_pool48_part_0204
    gPool2p48_pool48_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0221 : BasePool := (.leaf ⟨((-1055, 5764, 248), (-4540,
    -985, 3580), (3560, 452, 4639)), 2, 6, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0222 : BasePool := (.leaf ⟨((4097,
    1540, -3904), (-3740, 3815, -2420), (1904, 4180, 3647)), 3, 2, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0223 : BasePool := (.node gPool2p48_pool48_part_0221
    gPool2p48_pool48_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0224 : BasePool := (.leaf ⟨((4505,
    -1460, -3460), (-2516, -5185, -1088), (-2788, 2320, -4609)), 3, 2, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0225 : BasePool := (.leaf ⟨((353,
    5596, -1720), (796, -1753, -5540), (-5800, 100, -865)), 3, 4, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0226 : BasePool := (.node gPool2p48_pool48_part_0224
    gPool2p48_pool48_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0227 : BasePool := (.node gPool2p48_pool48_part_0223
    gPool2p48_pool48_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0228 : BasePool := (.leaf ⟨((-4225, 2032, 3524), (-4000,
    -1151, -4132), (-740, -5380, 2215)), 3, 6, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0229 : BasePool := (.leaf ⟨((-3647, 4340, -1504), (940,
    2585, 5180), (4496, 2980, -2303)), 4, 3, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0230 : BasePool := (.node gPool2p48_pool48_part_0228
    gPool2p48_pool48_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0231 : BasePool := (.leaf ⟨((3175, 4916, -388), (2740,
    -1375, 5000), (4100, -2888, -3041)), 4, 6, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0232 : BasePool := (.leaf ⟨((-5015, 2720, -1360), (-3040,
    -4553, 2104), (-80, 2504, 5303)), 4, 6, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0233 : BasePool := (.node gPool2p48_pool48_part_0231
    gPool2p48_pool48_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0234 : BasePool := (.node gPool2p48_pool48_part_0230
    gPool2p48_pool48_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0235 : BasePool := (.node gPool2p48_pool48_part_0227
    gPool2p48_pool48_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0236 : BasePool := (.leaf ⟨((-1865, 5360, -1480), (-4400,
    -2377, -3064), (-3400, 136, 4777)), 4, 6,
    11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0237 : BasePool := (.leaf ⟨((935, -5260, 2420), (4420,
    -935,
    -3740), (3740, 2420, 3815)), 1, 0, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0238 : BasePool := (.node gPool2p48_pool48_part_0236
    gPool2p48_pool48_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0239 : BasePool := (.leaf ⟨((425, 4760, -3400), (-4184,
    -2135, -3512), (-4088, 2680, 3241)), 1, 2, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0240 : BasePool := (.leaf ⟨((-3455, 796, 4672), (-4540,
    -2215, -2980), (1360, -5372, 1921)), 1, 6, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0241 : BasePool := (.node gPool2p48_pool48_part_0239
    gPool2p48_pool48_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0242 : BasePool := (.node gPool2p48_pool48_part_0238
    gPool2p48_pool48_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0243 : BasePool := (.leaf ⟨((-4265, 3640, 1720), (-3976,
    -3415, -2632), (-632, -3080, 4951)), 1, 3,
    11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0244 : BasePool := (.leaf ⟨((-1055, -4540, 3560), (-1852,
    -3161, -4580), (5464, -1948, -865)), 4, 1, 11,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0245 : BasePool := (.node gPool2p48_pool48_part_0243
    gPool2p48_pool48_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0246 : BasePool := (.leaf ⟨((-1025, -4708, 3344), (5500,
    -1831, -892), (1760, 2980, 4735)), 4, 6, 9,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0247 : BasePool := (.leaf ⟨((3295, -4372, -2104), (340,
    -2329, 5372), (-4840, -3140, -1055)), 4, 6, 11,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0248 : BasePool := (.node gPool2p48_pool48_part_0246
    gPool2p48_pool48_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0249 : BasePool := (.node gPool2p48_pool48_part_0245
    gPool2p48_pool48_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0250 : BasePool := (.node gPool2p48_pool48_part_0242
    gPool2p48_pool48_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0251 : BasePool := (.node gPool2p48_pool48_part_0235
    gPool2p48_pool48_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0252 : BasePool := (.node gPool2p48_pool48_part_0220
    gPool2p48_pool48_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0253 : BasePool := (.node gPool2p48_pool48_part_0189
    gPool2p48_pool48_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0254 : BasePool := (.node gPool2p48_pool48_part_0126
    gPool2p48_pool48_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0255 : BasePool := (.leaf ⟨((-1993, 3080, -4576),
    (3080, -3415, -3640), (-4576, -3640, -457)), 1, 3, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0256 : BasePool := (.leaf ⟨((-3815, 4444, 308), (3740,
    2975, 3400), (2420, 2408, -4769)), 2, 6, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0257 : BasePool := (.node gPool2p48_pool48_part_0255
    gPool2p48_pool48_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0258 : BasePool := (.leaf ⟨((-4385, 2600, -2900),
    (-3560, -4447, 1396), (-1580, 2804, 4903)), 3, 6, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0259 : BasePool := (.leaf ⟨((1151, 2032, 5380), (4000,
    -4225, 740), (4132, 3524, -2215)), 4, 4, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0260 : BasePool := (.node gPool2p48_pool48_part_0258
    gPool2p48_pool48_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0261 : BasePool := (.node gPool2p48_pool48_part_0257
    gPool2p48_pool48_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0262 : BasePool := (.leaf ⟨((3565, 4370, 1610),
    (-4646, 3197, 1610), (322, -2254, 5405)), 4, 1, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0263 : BasePool := (.leaf ⟨((65, -5360, 2380), (5680,
    -535, -1360), (1460, 2320, 5185)), 4, 0, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0264 : BasePool := (.node gPool2p48_pool48_part_0262
    gPool2p48_pool48_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0265 : BasePool := (.leaf ⟨((4515, -1638, 3366), (3690,
    2835, -3570), (-630, 4866, 3213)), 0, 5, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0266 : BasePool := (.leaf ⟨((1865, 4400, 3400), (-4400,
    -1025,
    3740), (3400, -3740, 2975)), 2, 0, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0267 : BasePool := (.node gPool2p48_pool48_part_0265
    gPool2p48_pool48_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0268 : BasePool := (.node gPool2p48_pool48_part_0264
    gPool2p48_pool48_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0269 : BasePool := (.node gPool2p48_pool48_part_0261
    gPool2p48_pool48_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0270 : BasePool := (.leaf ⟨((5015, 2720,
    1360), (-3040, 4415, 2380), (80, -2740, 5185)), 2, 0, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0271 : BasePool := (.leaf ⟨((5065, -2560, -1480),
    (-2720, -5185, -340), (-1160, 980, -5665)), 4, 0, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0272 : BasePool := (.node gPool2p48_pool48_part_0270
    gPool2p48_pool48_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0273 : BasePool := (.leaf ⟨((669, 5742, -990),
    (5742, -819, -870), (-990, -870, -5715)), 0, 1, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0274 : BasePool := (.leaf ⟨((5805, -654, -522), (-210,
    2403, -5346), (810, 5310, 2355)), 0, 5, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0275 : BasePool := (.node gPool2p48_pool48_part_0273
    gPool2p48_pool48_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0276 : BasePool := (.node gPool2p48_pool48_part_0272
    gPool2p48_pool48_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0277 : BasePool := (.leaf ⟨((-3895, -3160,
    3040), (-3560, -95, -4660), (2560, -4940, -1855)), 2, 0, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0278 : BasePool := (.leaf ⟨((425, 5240, -2600),
    (4760, -1825, -2900), (-3400, -1900, -4385)), 2, 0, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0279 : BasePool := (.node gPool2p48_pool48_part_0277
    gPool2p48_pool48_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0280 : BasePool := (.leaf ⟨((819, 5742,
    870), (5742, -669, -990), (-870, 990, -5715)), 0, 1, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0281 : BasePool := (.leaf ⟨((-1827, -810, 5514),
    (4986, 2355, 1998), (-2490, 5310, -45)), 0, 2, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0282 : BasePool := (.node gPool2p48_pool48_part_0280
    gPool2p48_pool48_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0283 : BasePool := (.node gPool2p48_pool48_part_0279
    gPool2p48_pool48_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0284 : BasePool := (.node gPool2p48_pool48_part_0276
    gPool2p48_pool48_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0285 : BasePool := (.node gPool2p48_pool48_part_0269
    gPool2p48_pool48_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0286 : BasePool := (.leaf ⟨((-5085, 978, 2754), (2910,
    2205,
    4590), (-270, 5346, -2397)), 0, 5, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0287 : BasePool := (.leaf ⟨((-1825,
    -1900, 5240), (2068, -5351, -1220), (5176, 1468, 2335)), 1, 1, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0288 : BasePool := (.node gPool2p48_pool48_part_0286
    gPool2p48_pool48_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0289 : BasePool := (.leaf ⟨((5815,
    520, -560), (392, -5719, -1240), (-656, 1192, -5705)), 1, 1, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0290 : BasePool := (.leaf ⟨((-2431, -3808,
    3740), (4720, 385, 3460), (-2492, 4444, 2905)), 1, 1, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0291 : BasePool := (.node gPool2p48_pool48_part_0289
    gPool2p48_pool48_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0292 : BasePool := (.node gPool2p48_pool48_part_0288
    gPool2p48_pool48_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0293 : BasePool := (.leaf ⟨((5449,
    -2168, -80), (-760, -1705, -5560), (2032, 5176, -1865)), 1, 1, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0294 : BasePool := (.leaf ⟨((-289, -3052,
    5000), (-5780, -665, -740), (952, -4964, -2975)), 1, 1, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0295 : BasePool := (.node gPool2p48_pool48_part_0293
    gPool2p48_pool48_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0296 : BasePool := (.leaf ⟨((-4841,
    3040, 1312), (1312, 3895, -4184), (-3040, -3160, -3895)), 1, 2, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0297 : BasePool := (.leaf ⟨((-4063,
    -3400, 2516), (3560, -865, 4580), (-2284, 4700, 2663)), 1, 2, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0298 : BasePool := (.node gPool2p48_pool48_part_0296
    gPool2p48_pool48_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0299 : BasePool := (.node gPool2p48_pool48_part_0295
    gPool2p48_pool48_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0300 : BasePool := (.node gPool2p48_pool48_part_0292
    gPool2p48_pool48_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0301 : BasePool := (.leaf ⟨((4441, -3260, -2012), (3812,
    3455, 2816), (-380, -3440, 4735)), 1, 2, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0302 : BasePool := (.leaf ⟨((-3145, -1360, 4760), (784,
    -5705, -1112), (4888, 40, 3241)), 1, 3, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0303 : BasePool := (.node gPool2p48_pool48_part_0301
    gPool2p48_pool48_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0304 : BasePool := (.leaf ⟨((-1063, 980, 5684), (980,
    -5665,
    1160), (5684, 1160, 863)), 1, 3, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0305 : BasePool := (.leaf ⟨((1409,
    5540, -1312), (388, 1255, 5716), (5680, -1460, -65)), 1, 3, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0306 : BasePool := (.node gPool2p48_pool48_part_0304
    gPool2p48_pool48_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0307 : BasePool := (.node gPool2p48_pool48_part_0303
    gPool2p48_pool48_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0308 : BasePool := (.leaf ⟨((-3937, -520, 4316), (2600,
    4385, 2900), (-3484, 3860, -2713)), 1, 3, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0309 : BasePool := (.leaf ⟨((95,
    -3160, 4940), (-5864, -95, 52), (52, -4940, -3161)), 1, 3, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0310 : BasePool := (.node gPool2p48_pool48_part_0308
    gPool2p48_pool48_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0311 : BasePool := (.leaf ⟨((-5441,
    2188, -80), (1900, 4825, 2740), (1088, 2516, -5185)), 1, 4, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0312 : BasePool := (.leaf ⟨((5287, -2516,
    340), (-2516, -5087, 1480), (-340, -1480, -5665)), 1, 4, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0313 : BasePool := (.node gPool2p48_pool48_part_0311
    gPool2p48_pool48_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0314 : BasePool := (.node gPool2p48_pool48_part_0310
    gPool2p48_pool48_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0315 : BasePool := (.node gPool2p48_pool48_part_0307
    gPool2p48_pool48_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0316 : BasePool := (.node gPool2p48_pool48_part_0300
    gPool2p48_pool48_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0317 : BasePool := (.node gPool2p48_pool48_part_0285
    gPool2p48_pool48_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0318 : BasePool := (.leaf ⟨((-4415, -3860, -80), (-2740,
    3047, 4196), (-2720, 3196, -4097)), 1, 5,
    9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0319 : BasePool := (.leaf ⟨((985, 4708, -3356), (1180,
    3169,
    4792), (5660, -1480, -415)), 1, 5, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0320 : BasePool := (.node gPool2p48_pool48_part_0318
    gPool2p48_pool48_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0321 : BasePool := (.leaf ⟨((-2615, -5120, -1160),
    (-1600,
    -457, 5624), (-5000, 2824, -1193)), 1, 5, 13,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0322 : BasePool := (.leaf ⟨((-3391, -4588, 1360), (-4660,
    3545, 340), (-1088, -884, -5695)), 2, 1, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0323 : BasePool := (.node gPool2p48_pool48_part_0321
    gPool2p48_pool48_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0324 : BasePool := (.node gPool2p48_pool48_part_0320
    gPool2p48_pool48_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0325 : BasePool := (.leaf ⟨((-4505, -3740, -340), (3748,
    -4511, -40), (-236, -248, 5855)), 2, 1, 5,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0326 : BasePool := (.leaf ⟨((5503, -896, 1820), (1904,
    4097,
    -3740), (-700, 4100, 4135)), 2, 1, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0327 : BasePool := (.node gPool2p48_pool48_part_0325
    gPool2p48_pool48_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0328 : BasePool := (.leaf ⟨((-5287, 884, 2380), (884,
    -4513,
    3640), (2380, 3640, 3935)), 2, 1, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0329 : BasePool := (.leaf ⟨((833, 4844, -3200), (5644,
    -1433, -700), (-1360, -2980, -4865)), 2, 1, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0330 : BasePool := (.node gPool2p48_pool48_part_0328
    gPool2p48_pool48_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0331 : BasePool := (.node gPool2p48_pool48_part_0327
    gPool2p48_pool48_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0332 : BasePool := (.node gPool2p48_pool48_part_0324
    gPool2p48_pool48_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0333 : BasePool := (.leaf ⟨((2905, 3460, 3740), (4444,
    385,
    -3808), (-2492, 4720, -2431)),
    2, 2, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0334 : BasePool := (.leaf ⟨((-5705, 40, -1360), (1064,
    3785,
    -4352), (848, -4480, -3689)), 2, 3, 1,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0335 : BasePool := (.node gPool2p48_pool48_part_0333
    gPool2p48_pool48_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0336 : BasePool := (.leaf ⟨((4375, -2240, 3200), (3904,
    2665, -3472), (-128, 4720, 3479)), 2, 3, 5,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0337 : BasePool := (.leaf ⟨((-5737, 80, 1216), (-80,
    5815,
    -760), (-1216, -760, -5687)), 2, 3, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0338 : BasePool := (.node gPool2p48_pool48_part_0336
    gPool2p48_pool48_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0339 : BasePool := (.node gPool2p48_pool48_part_0335
    gPool2p48_pool48_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0340 : BasePool := (.leaf ⟨((4415, -3040, 2380), (-560,
    3073, 4964), (-3820, -3964, 2023)), 2, 5,
    1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0341 : BasePool := (.leaf ⟨((535, 4624, -3568), (-3440,
    3145, 3560), (4720, 1768, 2999)), 2, 5, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0342 : BasePool := (.node gPool2p48_pool48_part_0340
    gPool2p48_pool48_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0343 : BasePool := (.leaf ⟨((-3905, -2156, -3808),
    (-4340,
    1255, 3740), (-560, 5308, -2431)), 2, 5, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0344 : BasePool := (.leaf ⟨((2945, -2128, -4604), (-3040,
    3521, -3572), (4060, 4180, 665)), 2, 5, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0345 : BasePool := (.node gPool2p48_pool48_part_0343
    gPool2p48_pool48_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0346 : BasePool := (.node gPool2p48_pool48_part_0342
    gPool2p48_pool48_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0347 : BasePool := (.node gPool2p48_pool48_part_0339
    gPool2p48_pool48_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0348 : BasePool := (.node gPool2p48_pool48_part_0332
    gPool2p48_pool48_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0349 : BasePool := (.leaf ⟨((-2135, -3512, 4184), (2680,
    3241, 4088), (-4760, 3400,
    425)), 2, 5, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0350 : BasePool := (.leaf ⟨((5735, 620, 1060), (340,
    4063,
    -4216), (-1180, 4184, 3937)), 2,
    5, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0351 : BasePool := (.node gPool2p48_pool48_part_0349
    gPool2p48_pool48_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0352 : BasePool := (.leaf ⟨((193, 5024, -3020), (-976,
    3007,
    4940), (5780, 340, 935)), 3, 1,
    9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0353 : BasePool := (.leaf ⟨((1921, 3728, -4100), (2720,
    -4415, -2740), (-4828, -1004, -3175)), 3, 1, 17,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0354 : BasePool := (.node gPool2p48_pool48_part_0352
    gPool2p48_pool48_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0355 : BasePool := (.node gPool2p48_pool48_part_0351
    gPool2p48_pool48_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0356 : BasePool := (.leaf ⟨((-2431, -1508, 5120), (4420,
    2585, 2860), (-2992, 5044, 65)), 3,
    1, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0357 : BasePool := (.leaf ⟨((-3935, -3640, 2380), (3304,
    -415, 4828), (-2828, 4580, 2329)), 3, 3, 1,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0358 : BasePool := (.node gPool2p48_pool48_part_0356
    gPool2p48_pool48_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0359 : BasePool := (.leaf ⟨((-985, -140, 5780), (-5236,
    -2465, -952), (2452, -5320, 289)), 3, 3, 1,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0360 : BasePool := (.leaf ⟨((-703, -5780, 704), (2420,
    -935,
    -5260), (5296, -340, 2497)), 3, 3, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0361 : BasePool := (.node gPool2p48_pool48_part_0359
    gPool2p48_pool48_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0362 : BasePool := (.node gPool2p48_pool48_part_0358
    gPool2p48_pool48_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0363 : BasePool := (.node gPool2p48_pool48_part_0355
    gPool2p48_pool48_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0364 : BasePool := (.leaf ⟨((-3839, -4420, 352), (-548,
    935,
    5764), (-4400, 3740, -1025)),
    3, 3, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0365 : BasePool := (.leaf ⟨((-2881, -80, 5108), (3392,
    -4415, 1844), (3820, 3860, 2215)), 3, 3, 10,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0366 : BasePool := (.node gPool2p48_pool48_part_0364
    gPool2p48_pool48_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0367 : BasePool := (.leaf ⟨((73, 80, -5864), (5840, 535,
    80), (536, -5840, -73)), 3, 3, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0368 : BasePool := (.leaf ⟨((5375, -2240, -700), (1904,
    5185, -1972), (1372, 1580, 5479)), 3, 3, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0369 : BasePool := (.node gPool2p48_pool48_part_0367
    gPool2p48_pool48_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0370 : BasePool := (.node gPool2p48_pool48_part_0366
    gPool2p48_pool48_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0371 : BasePool := (.leaf ⟨((-1151, -4132, 4000), (5380,
    -2215, -740), (2032, 3524, 4225)), 3, 4,
    9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0372 : BasePool := (.leaf ⟨((5471, 472, 2060), (760,
    4895,
    -3140), (-1972, 3196, 4505)), 3, 4, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0373 : BasePool := (.node gPool2p48_pool48_part_0371
    gPool2p48_pool48_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0374 : BasePool := (.leaf ⟨((2215, 5372, 796), (-2980,
    1921,
    -4672), (-4540, 1360, 3455)), 3, 5, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0375 : BasePool := (.leaf ⟨((4735, -3196, -1328), (-2140,
    -935, -5380), (2720, 4828, -1921)), 3, 5, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0376 : BasePool := (.node gPool2p48_pool48_part_0374
    gPool2p48_pool48_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0377 : BasePool := (.node gPool2p48_pool48_part_0373
    gPool2p48_pool48_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0378 : BasePool := (.node gPool2p48_pool48_part_0370
    gPool2p48_pool48_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0379 : BasePool := (.node gPool2p48_pool48_part_0363
    gPool2p48_pool48_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0380 : BasePool := (.node gPool2p48_pool48_part_0348
    gPool2p48_pool48_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0381 : BasePool := (.node gPool2p48_pool48_part_0317
    gPool2p48_pool48_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0382 : BasePool := (.leaf ⟨((4865, 2800, 1700), (-320,
    -2623, 5236),
    (3260, -4436, -2023)), 3, 5, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0383 : BasePool := (.leaf ⟨((-3545, -2524, -3932), (3460,
    -4735, -80),
    (-3140, -2368, 4351)), 3, 5, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0384 : BasePool := (.node gPool2p48_pool48_part_0382
    gPool2p48_pool48_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0385 : BasePool := (.leaf ⟨((4735, -3460, -80), (-2980,
    -4007,
    -3076), (1760, 2524, -4993)), 3, 5, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0386 : BasePool := (.leaf ⟨((2663, -2516, -4580), (2284,
    -4063,
    3560), (-4700, -3400, -865)), 4, 1, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0387 : BasePool := (.node gPool2p48_pool48_part_0385
    gPool2p48_pool48_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0388 : BasePool := (.node gPool2p48_pool48_part_0384
    gPool2p48_pool48_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0389 : BasePool := (.leaf ⟨((-2329, -5372, 340),
    (5380, -2335, -40), (172, 296, 5855)), 4, 1, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0390 : BasePool := (.leaf ⟨((4951, -2632, -1720), (3080,
    3415, 3640), (-632, -3976, 4265)), 4, 1, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0391 : BasePool := (.node gPool2p48_pool48_part_0389
    gPool2p48_pool48_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0392 : BasePool := (.leaf ⟨((-1705, 760, 5560), (2168,
    5449, -80), (-5176, 2032, -1865)), 4, 1, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0393 : BasePool := (.leaf ⟨((-4415, 80, 3860), (3392,
    2881,
    3820), (-1844, 5108, -2215)), 4, 1, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0394 : BasePool := (.node gPool2p48_pool48_part_0392
    gPool2p48_pool48_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0395 : BasePool := (.node gPool2p48_pool48_part_0391
    gPool2p48_pool48_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0396 : BasePool := (.node gPool2p48_pool48_part_0388
    gPool2p48_pool48_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0397 : BasePool := (.leaf ⟨((-3689, 3248,
    3200), (-1360, 3145, -4760), (-4352, -3736, -1225)), 4, 1, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0398 : BasePool := (.leaf ⟨((4225, 3740,
    -1600), (-3644, 4505, 908), (1808, 340, 5569)), 4, 2, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0399 : BasePool := (.node gPool2p48_pool48_part_0397
    gPool2p48_pool48_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0400 : BasePool := (.leaf ⟨((191, -2060,
    5488), (5012, 2905, 916), (-3040, 4660, 1855)), 4, 2, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0401 : BasePool := (.leaf ⟨((-5351, -1900, -1468),
    (2068, -1825, -5176), (1220, -5240, 2335)), 4, 2, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0402 : BasePool := (.node gPool2p48_pool48_part_0400
    gPool2p48_pool48_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0403 : BasePool := (.node gPool2p48_pool48_part_0399
    gPool2p48_pool48_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0404 : BasePool := (.leaf ⟨((-4225,
    -740, 4000), (-3524, -2215, -4132), (2032, -5380, 1151)), 4, 2, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0405 : BasePool := (.leaf ⟨((-95, 3560,
    -4660), (2056, 4385, 3308), (5492, -1580, -1319)), 4, 2, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0406 : BasePool := (.node gPool2p48_pool48_part_0404
    gPool2p48_pool48_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0407 : BasePool := (.leaf ⟨((-1057,
    -5420, -1976), (4180, 665, -4060), (3976, -2140, 3743)), 4, 2, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0408 : BasePool := (.leaf ⟨((425, -4760,
    3400), (1064, 3415, 4648), (-5752, 280, 1111)), 4, 3, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0409 : BasePool := (.node gPool2p48_pool48_part_0407
    gPool2p48_pool48_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0410 : BasePool := (.node gPool2p48_pool48_part_0406
    gPool2p48_pool48_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0411 : BasePool := (.node gPool2p48_pool48_part_0403
    gPool2p48_pool48_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0412 : BasePool := (.node gPool2p48_pool48_part_0396
    gPool2p48_pool48_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0413 : BasePool := (.leaf ⟨((-2023, -5420, 964), (2380,
    65,
    5360), (-4964, 2240, 2177)), 4, 3, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0414 : BasePool := (.leaf ⟨((3815, -2420, -3740), (-308,
    4769, -3400), (4444, 2408, 2975)), 4, 4, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0415 : BasePool := (.node gPool2p48_pool48_part_0413
    gPool2p48_pool48_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0416 : BasePool := (.leaf ⟨((4351, 3932, 80), (3140,
    -3545,
    3460), (2368, -2524, -4735)), 4, 4, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0417 : BasePool := (.leaf ⟨((5033,
    -2744, 1240), (2056, 1367, -5320), (2200, 5000, 2135)), 4, 4, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0418 : BasePool := (.node gPool2p48_pool48_part_0416
    gPool2p48_pool48_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0419 : BasePool := (.node gPool2p48_pool48_part_0415
    gPool2p48_pool48_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0420 : BasePool := (.leaf ⟨((-1705, -2168, 5176), (760,
    -5449, -2032), (5560, 80, 1865)), 4, 5, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0421 : BasePool := (.leaf ⟨((5215,
    -2632, 524), (1720, 2399, -5068), (2060, 4660, 2905)), 4, 5, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0422 : BasePool := (.node gPool2p48_pool48_part_0420
    gPool2p48_pool48_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0423 : BasePool := (.leaf ⟨((-65,
    -2860, 5120), (-1460, 4967, 2756), (-5680, -1244, -767)), 4, 5, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0424 : BasePool := (.leaf ⟨((-4385, 2900,
    2600), (-3860, -2713, -3484), (-520, -4316, 3937)), 4, 5, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0425 : BasePool := (.node gPool2p48_pool48_part_0423
    gPool2p48_pool48_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0426 : BasePool := (.node gPool2p48_pool48_part_0422
    gPool2p48_pool48_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0427 : BasePool := (.node gPool2p48_pool48_part_0419
    gPool2p48_pool48_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0428 : BasePool := (.leaf ⟨((-4865, 320, 3260), (-2800,
    2623, -4436), (-1700, -5236, -2023)), 4, 5, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0429 : BasePool := (.leaf ⟨((-1025, -3740, 4400), (3740,
    2975, 3400), (-4400, 3400, 1865)), 2, 0, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0430 : BasePool := (.node gPool2p48_pool48_part_0428
    gPool2p48_pool48_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0431 : BasePool := (.leaf ⟨((2259, -3138, -4410), (-4638,
    1341, -3330), (2790, 4770, -1965)), 0, 1, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0432 : BasePool := (.leaf ⟨((-2349, 3330, 4218), (3330,
    4515, -1710), (-4218, 1710, -3699)), 0, 2, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0433 : BasePool := (.node gPool2p48_pool48_part_0431
    gPool2p48_pool48_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0434 : BasePool := (.node gPool2p48_pool48_part_0430
    gPool2p48_pool48_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0435 : BasePool := (.leaf ⟨((1341, -3138, 4770), (4638,
    -2259, -2790), (3330, 4410, 1965)), 0, 4, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0436 : BasePool := (.leaf ⟨((-5735, -980, -740), (-1060,
    5735, 620), (620, 740, -5785)), 1, 0, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0437 : BasePool := (.node gPool2p48_pool48_part_0435
    gPool2p48_pool48_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0438 : BasePool := (.leaf ⟨((2585, -940, -5180), (220,
    5785,
    -940), (5260, 220, 2585)), 2, 0, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0439 : BasePool := (.leaf ⟨((-385, -2000, 5500), (-2000,
    5225, 1760), (-5500, -1760, -1025)), 4, 0, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0440 : BasePool := (.node gPool2p48_pool48_part_0438
    gPool2p48_pool48_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0441 : BasePool := (.node gPool2p48_pool48_part_0437
    gPool2p48_pool48_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0442 : BasePool := (.node gPool2p48_pool48_part_0434
    gPool2p48_pool48_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0443 : BasePool := (.node gPool2p48_pool48_part_0427
    gPool2p48_pool48_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0444 : BasePool := (.node gPool2p48_pool48_part_0412
    gPool2p48_pool48_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0445 : BasePool := (.leaf ⟨((-819, -3330, 4758), (-4590,
    3315, 1530), (-3558, -3510,
    -3069)), 0, 2, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0446 : BasePool := (.leaf ⟨((675, -1950, 5490), (1614,
    5373,
    1710), (-5598, 1314, 1155)),
    0, 4, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0447 : BasePool := (.node gPool2p48_pool48_part_0445
    gPool2p48_pool48_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0448 : BasePool := (.leaf ⟨((-5085, 1530, 2490), (2790,
    4029, 3222), (-870, 3978, -4221)),
    0, 5, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0449 : BasePool := (.leaf ⟨((-675, 3222, -4854), (-3510,
    -4125, -2250), (-4650, 2646, 2403)), 0, 5,
    6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0450 : BasePool := (.node gPool2p48_pool48_part_0448
    gPool2p48_pool48_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0451 : BasePool := (.node gPool2p48_pool48_part_0447
    gPool2p48_pool48_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0452 : BasePool := (.leaf ⟨((985, -5660, 1180), (-3356,
    415,
    4792), (-4708, -1480,
    -3169)), 1, 2, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0453 : BasePool := (.leaf ⟨((-2839, -2560, 4448), (4352,
    -3895, 536), (2720, 3560,
    3785)), 1, 2, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0454 : BasePool := (.node gPool2p48_pool48_part_0452
    gPool2p48_pool48_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0455 : BasePool := (.leaf ⟨((3295, 4840, 340), (-2104,
    1055,
    5372), (4372, -3140,
    2329)), 1, 3, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0456 : BasePool := (.leaf ⟨((5471, 1460, -1528), (1228,
    1255, 5596), (1720, -5540, 865)), 1,
    3, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0457 : BasePool := (.node gPool2p48_pool48_part_0455
    gPool2p48_pool48_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0458 : BasePool := (.node gPool2p48_pool48_part_0454
    gPool2p48_pool48_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0459 : BasePool := (.node gPool2p48_pool48_part_0451
    gPool2p48_pool48_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0460 : BasePool := (.leaf ⟨((833, -1360, -5644), (-3200,
    -4865, 700), (-4844,
    2980, -1433)), 1, 3, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0461 : BasePool := (.leaf ⟨((2975, 4664, -1948), (-4760,
    1825, -2900), (-1700, 3052,
    4711)), 1, 5, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0462 : BasePool := (.node gPool2p48_pool48_part_0460
    gPool2p48_pool48_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0463 : BasePool := (.leaf ⟨((-2465, -4172, 3304), (-2380,
    4121, 3428), (-4760, 100,
    -3425)), 1, 5, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0464 : BasePool := (.leaf ⟨((-193, -3124, 4960), (3476,
    -4057, -2420), (4720, 2860,
    1985)), 2, 1, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0465 : BasePool := (.node gPool2p48_pool48_part_0463
    gPool2p48_pool48_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0466 : BasePool := (.node gPool2p48_pool48_part_0462
    gPool2p48_pool48_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0467 : BasePool := (.leaf ⟨((1055, -1540, 5560), (5756,
    665,
    -908), (-392,
    5620, 1631)), 2, 3, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0468 : BasePool := (.leaf ⟨((3745, 4216, -1612), (1240,
    -2975, -4900), (-4340, 2788,
    -2791)), 2, 5, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0469 : BasePool := (.node gPool2p48_pool48_part_0467
    gPool2p48_pool48_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0470 : BasePool := (.leaf ⟨((2585, 1820, -4940), (-1820,
    5473, 1064), (4940, 1064,
    2977)), 2, 5, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0471 : BasePool := (.leaf ⟨((3455, -1636, -4448), (-3260,
    3175, -3700), (3440, 4652, 961)),
    2, 5, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0472 : BasePool := (.node gPool2p48_pool48_part_0470
    gPool2p48_pool48_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0473 : BasePool := (.node gPool2p48_pool48_part_0469
    gPool2p48_pool48_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0474 : BasePool := (.node gPool2p48_pool48_part_0466
    gPool2p48_pool48_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0475 : BasePool := (.node gPool2p48_pool48_part_0459
    gPool2p48_pool48_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0476 : BasePool := (.leaf ⟨((-3479, 128, 4720), (3200,
    4375,
    2240), (-3472, 3904, -2665)), 3, 1, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0477 : BasePool := (.leaf ⟨((-4735, -3440, 380), (2816,
    -3455, 3812),
    (-2012, 3260, 4441)), 3, 3, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0478 : BasePool := (.node gPool2p48_pool48_part_0476
    gPool2p48_pool48_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0479 : BasePool := (.leaf ⟨((-1601, 2480, 5068), (-1568,
    4865,
    -2876), (-5420, -2140, -665)), 3, 3, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0480 : BasePool := (.leaf ⟨((-3383, 4760, 544), (-4760,
    -3415, 280),
    (544, -280, 5833)), 3, 3, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0481 : BasePool := (.node gPool2p48_pool48_part_0479
    gPool2p48_pool48_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0482 : BasePool := (.node gPool2p48_pool48_part_0478
    gPool2p48_pool48_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0483 : BasePool := (.leaf ⟨((3175, -3700, -3260), (-268,
    -4001, 4280), (-4924, -2168, -2335)), 3, 4, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0484 : BasePool := (.leaf ⟨((5015, 1888, 2384), (2720,
    -4841,
    -1888), (1360, 2720, -5015)), 3, 5, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0485 : BasePool := (.node gPool2p48_pool48_part_0483
    gPool2p48_pool48_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0486 : BasePool := (.leaf ⟨((4199, -3668, -1820), (2380,
    65,
    5360), (-3332, -4576, 1535)), 4, 1, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0487 : BasePool := (.leaf ⟨((935, 5260, -2420), (5644,
    -1375, -808),
    (-1292, -2200, -5281)), 4, 2, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0488 : BasePool := (.node gPool2p48_pool48_part_0486
    gPool2p48_pool48_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0489 : BasePool := (.node gPool2p48_pool48_part_0485
    gPool2p48_pool48_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0490 : BasePool := (.node gPool2p48_pool48_part_0482
    gPool2p48_pool48_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0491 : BasePool := (.leaf ⟨((-1249, -3068, 4840),
    (-3460, -3545, -3140), (4568, -3524, -1055)), 4, 4, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0492 : BasePool := (.leaf ⟨((-3785, -4120, 1760),
    (3608, -4169, -2000), (2656, -208, 5225)), 4, 4, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0493 : BasePool := (.node gPool2p48_pool48_part_0491
    gPool2p48_pool48_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0494 : BasePool := (.leaf ⟨((-1433, 4844,
    -2980), (5644, 833, -1360), (-700, -3200, -4865)), 4, 4, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0495 : BasePool := (.leaf ⟨((-1955, -3910,
    -3910), (3266, -4163, 2530), (-4462, -1334, 3565)), 4, 4, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0496 : BasePool := (.node gPool2p48_pool48_part_0494
    gPool2p48_pool48_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0497 : BasePool := (.node gPool2p48_pool48_part_0493
    gPool2p48_pool48_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0498 : BasePool := (.leaf ⟨((1985, 4720, 2860), (3712,
    -3391, 3020), (4084, 788, -4135)), 4, 4, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0499 : BasePool := (.leaf ⟨((4301,
    -3910, 782), (-2530, -3565, -3910), (3082, 2530, -4301)), 1, 3, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0500 : BasePool := (.node gPool2p48_pool48_part_0498
    gPool2p48_pool48_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0501 : BasePool := (.leaf ⟨((1921,
    -2720, -4828), (-1360, -5185, 2380), (-5372, 340, -2329)), 2, 3, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0502 : BasePool := (.leaf ⟨((-2355,
    -4590, -2790), (-810, 3315, -4770), (5310, -1530, -1965)), 0, 0, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0503 : BasePool := (.node gPool2p48_pool48_part_0501
    gPool2p48_pool48_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0504 : BasePool := (.node gPool2p48_pool48_part_0500
    gPool2p48_pool48_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0505 : BasePool := (.node gPool2p48_pool48_part_0497
    gPool2p48_pool48_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0506 : BasePool := (.node gPool2p48_pool48_part_0490
    gPool2p48_pool48_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0507 : BasePool := (.node gPool2p48_pool48_part_0475
    gPool2p48_pool48_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0508 : BasePool := (.node gPool2p48_pool48_part_0444
    gPool2p48_pool48_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0509 : BasePool := (.node gPool2p48_pool48_part_0381
    gPool2p48_pool48_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p48_pool48_part_0510 : BasePool := (.node gPool2p48_pool48_part_0254
    gPool2p48_pool48_part_0509)

/-- Generated certificate root. -/
noncomputable def pool48 : BasePool := gPool2p48_pool48_part_0510

theorem pool48_ok : poolValid 17 23 dirs17 dirs23 pool48 = true := by
  decide +kernel

end Sun273568.Quad.Geo2
