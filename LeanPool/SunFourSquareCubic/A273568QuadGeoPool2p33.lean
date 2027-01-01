/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable2

/-! # Quad Geo Pool2p33 -/

@[expose] public section

namespace Sun273568.Quad.Geo2
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool33` for the quad geo pool2p33 case. -/
noncomputable abbrev gPool2p33_pool33_part_0000 : BasePool := (.leaf ⟨((-865, -3400, 4700), (-3560,
    4063, 2284), (-4580, -2516, -2663)), 1, 5, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0001 : BasePool := (.leaf ⟨((2585, -940, 5180), (-4340,
    -3647,
    1504), (2980, -4496, -2303)), 1, 5, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0002 : BasePool := (.node gPool2p33_pool33_part_0000
    gPool2p33_pool33_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0003 : BasePool := (.leaf ⟨((1375, -5528, 1396), (5000,
    479,
    -3028), (2740, 1900, 4825)), 1, 5, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0004 : BasePool := (.leaf ⟨((5023, -536, -2980), (-2936,
    -2273,
    -4540), (-740, 5380, -2215)), 2, 1, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0005 : BasePool := (.node gPool2p33_pool33_part_0003
    gPool2p33_pool33_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0006 : BasePool := (.node gPool2p33_pool33_part_0002
    gPool2p33_pool33_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0007 : BasePool := (.leaf ⟨((1535, 1760, 5380),
    (5456, 1025, -1892), (-1508, 5500, -1369)), 2, 2, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0008 : BasePool := (.leaf ⟨((-2905, 2060, 4660), (524,
    -5215, 2632), (5068, 1720, 2399)), 2, 2, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0009 : BasePool := (.node gPool2p33_pool33_part_0007
    gPool2p33_pool33_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0010 : BasePool := (.leaf ⟨((-4297, 2240, 3304), (2240,
    -2665, 4720), (3304, 4720, 1097)), 2, 2, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0011 : BasePool := (.leaf ⟨((3967, -740, 4256), (-1220,
    -5735,
    140), (4144, -980, -4033)), 2, 2, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0012 : BasePool := (.node gPool2p33_pool33_part_0010
    gPool2p33_pool33_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0013 : BasePool := (.node gPool2p33_pool33_part_0009
    gPool2p33_pool33_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0014 : BasePool := (.node gPool2p33_pool33_part_0006
    gPool2p33_pool33_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0015 : BasePool := (.leaf ⟨((991, 1480, 5588),
    (-88, -5665, 1516), (5780, -340, -935)), 2, 2, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0016 : BasePool := (.leaf ⟨((-2465, -140, -5320), (-5236,
    -985, 2452), (-952, 5780, 289)), 2, 2, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0017 : BasePool := (.node gPool2p33_pool33_part_0015
    gPool2p33_pool33_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0018 : BasePool := (.leaf ⟨((-2657, 5176, 740), (5224,
    2593, 620), (220, 940, -5785)), 2, 4, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0019 : BasePool := (.leaf ⟨((-3545, 3460, 3140), (3068,
    -1249,
    4840), (3524, 4568, -1055)), 2, 4, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0020 : BasePool := (.node gPool2p33_pool33_part_0018
    gPool2p33_pool33_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0021 : BasePool := (.node gPool2p33_pool33_part_0017
    gPool2p33_pool33_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0022 : BasePool := (.leaf ⟨((1537, 4384, -3580), (16,
    -3713, -4540), (-5660, 1180, -985)), 2, 4, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0023 : BasePool := (.leaf ⟨((985, -4340, -3820), (5780,
    833,
    544), (140, -3856, 4417)), 2, 5, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0024 : BasePool := (.node gPool2p33_pool33_part_0022
    gPool2p33_pool33_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0025 : BasePool := (.leaf ⟨((665, 3572, -4604), (-4180,
    3521,
    2128), (4060, 3040, 2945)), 2, 5, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0026 : BasePool := (.leaf ⟨((2665, -2240, -4720), (-2240,
    4297,
    -3304), (4720, 3304, 1097)), 2, 5, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0027 : BasePool := (.node gPool2p33_pool33_part_0025
    gPool2p33_pool33_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0028 : BasePool := (.node gPool2p33_pool33_part_0024
    gPool2p33_pool33_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0029 : BasePool := (.node gPool2p33_pool33_part_0021
    gPool2p33_pool33_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0030 : BasePool := (.node gPool2p33_pool33_part_0014
    gPool2p33_pool33_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0031 : BasePool := (.leaf ⟨((4735,
    -1328, -3196), (-2720, 1921, -4828), (2140, 5380, 935)), 2, 6, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0032 : BasePool := (.leaf ⟨((-4249, -3932,
    -940), (-1700, 2975, -4760), (3668, -3176, -3295)), 3, 1, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0033 : BasePool := (.node gPool2p33_pool33_part_0031
    gPool2p33_pool33_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0034 : BasePool := (.leaf ⟨((-833,
    -544, -5780), (-3856, 4417, 140), (4340, 3820, -985)), 3, 1, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0035 : BasePool := (.leaf ⟨((-1129, -560,
    -5728), (1328, -5705, 296), (-5600, -1240, 1225)), 3, 3, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0036 : BasePool := (.node gPool2p33_pool33_part_0034
    gPool2p33_pool33_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0037 : BasePool := (.node gPool2p33_pool33_part_0033
    gPool2p33_pool33_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0038 : BasePool := (.leaf ⟨((1727, -3860, 4064), (5260,
    2585, 220), (-1936, 3580, 4223)), 3, 3, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0039 : BasePool := (.leaf ⟨((-3329,
    1220, 4672), (4828, 935, 3196), (-80, 5660, -1535)), 3, 3, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0040 : BasePool := (.node gPool2p33_pool33_part_0038
    gPool2p33_pool33_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0041 : BasePool := (.leaf ⟨((-3175,
    -3260, -3700), (-1636, -3455, 4448), (-4652, 3440, 961)), 3, 3, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0042 : BasePool := (.leaf ⟨((5375, 700,
    2240), (-2212, -359, 5420), (784, -5812, -65)), 3, 4, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0043 : BasePool := (.node gPool2p33_pool33_part_0041
    gPool2p33_pool33_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0044 : BasePool := (.node gPool2p33_pool33_part_0040
    gPool2p33_pool33_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0045 : BasePool := (.node gPool2p33_pool33_part_0037
    gPool2p33_pool33_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0046 : BasePool := (.leaf ⟨((425, -2600, 5240), (5848,
    311,
    -320), (-136, 5248, 2615)), 3, 4, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0047 : BasePool := (.leaf ⟨((-415,
    -4580, -3640), (-1820, -3367, 4444), (-5560, 1444, -1183)), 3, 5, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0048 : BasePool := (.node gPool2p33_pool33_part_0046
    gPool2p33_pool33_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0049 : BasePool := (.leaf ⟨((-1129, -5072, -2720),
    (-5680,
    535, 1360), (-928, 2896, -5015)), 4, 1, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0050 : BasePool := (.leaf ⟨((-425, -3400, 4760), (-2872,
    4279, 2800), (-5096, -2128, -1975)), 4, 1, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0051 : BasePool := (.node gPool2p33_pool33_part_0049
    gPool2p33_pool33_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0052 : BasePool := (.node gPool2p33_pool33_part_0048
    gPool2p33_pool33_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0053 : BasePool := (.leaf ⟨((-857, 1724, 5540), (-1276,
    5407, -1880), (-5660, -1480, -415)), 4, 1, 13,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0054 : BasePool := (.leaf ⟨((1895, 340, -5540), (1396,
    -5695, 128), (-5372, -1360, -1921)), 4, 2, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0055 : BasePool := (.node gPool2p33_pool33_part_0053
    gPool2p33_pool33_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0056 : BasePool := (.leaf ⟨((1055, -3260, -4760), (-124,
    4825, -3332), (5768, 700, 799)), 4, 2, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0057 : BasePool := (.leaf ⟨((4063, -340, -4216), (-620,
    5735, -1060), (4184, 1180, 3937)), 4, 2, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0058 : BasePool := (.node gPool2p33_pool33_part_0056
    gPool2p33_pool33_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0059 : BasePool := (.node gPool2p33_pool33_part_0055
    gPool2p33_pool33_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0060 : BasePool := (.node gPool2p33_pool33_part_0052
    gPool2p33_pool33_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0061 : BasePool := (.node gPool2p33_pool33_part_0045
    gPool2p33_pool33_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0062 : BasePool := (.node gPool2p33_pool33_part_0030
    gPool2p33_pool33_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0063 : BasePool := (.leaf ⟨((3127, -4000, 2936), (-4960,
    -2615, 1720), (136,
    -3400, -4777)), 4, 2, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0064 : BasePool := (.leaf ⟨((1375, -2740, 5000), (-4916,
    -3175, -388), (2888,
    -4100, -3041)), 4, 2, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0065 : BasePool := (.node gPool2p33_pool33_part_0063
    gPool2p33_pool33_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0066 : BasePool := (.leaf ⟨((2335, -3460, -4120), (-3196,
    -4505, 1972),
    (-4328, 1460, -3679)), 4, 2, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0067 : BasePool := (.leaf ⟨((737, 4420, 3784), (-5380,
    -935,
    2140), (2216,
    -3740, 3937)), 4, 3, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0068 : BasePool := (.node gPool2p33_pool33_part_0066
    gPool2p33_pool33_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0069 : BasePool := (.node gPool2p33_pool33_part_0065
    gPool2p33_pool33_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0070 : BasePool := (.leaf ⟨((-2431, -3740, 3808), (-2492,
    -2905,
    -4444), (4720, -3460, -385)), 4, 3, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0071 : BasePool := (.leaf ⟨((-4279, 1480, -3728), (-3272,
    1865,
    4496), (2320, 5360, -535)), 4, 3, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0072 : BasePool := (.node gPool2p33_pool33_part_0070
    gPool2p33_pool33_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0073 : BasePool := (.leaf ⟨((-1847, -4480, -3304),
    (-2240,
    3785, -3880), (5096, 40, -2903)), 4, 3, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0074 : BasePool := (.leaf ⟨((-1025, 1892, 5456), (5500,
    -1369,
    1508), (1760, 5380, -1535)), 4, 5, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0075 : BasePool := (.node gPool2p33_pool33_part_0073
    gPool2p33_pool33_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0076 : BasePool := (.node gPool2p33_pool33_part_0072
    gPool2p33_pool33_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0077 : BasePool := (.node gPool2p33_pool33_part_0069
    gPool2p33_pool33_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0078 : BasePool := (.leaf ⟨((-745, -2144,
    -5408), (4960, 2615, -1720), (3040, -4792, 1481)), 4, 6, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0079 : BasePool := (.leaf ⟨((3455, -2816,
    -3812), (3440, 4735, -380), (3260, -2012, 4441)), 4, 6, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0080 : BasePool := (.node gPool2p33_pool33_part_0078
    gPool2p33_pool33_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0081 : BasePool := (.leaf ⟨((1955, -3910,
    3910), (5290, 115, -2530), (1610, 4370, 3565)), 2, 0, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0082 : BasePool := (.leaf ⟨((-425, 3400, -4760),
    (-4760, -2975, -1700), (-3400, 3740, 2975)), 1, 0, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0083 : BasePool := (.node gPool2p33_pool33_part_0081
    gPool2p33_pool33_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0084 : BasePool := (.node gPool2p33_pool33_part_0080
    gPool2p33_pool33_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0085 : BasePool := (.leaf ⟨((-345,
    -5796, 828), (4140, 345, 4140), (-4140, 828, 4071)), 0, 6, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0086 : BasePool := (.leaf ⟨((-3315, -4590,
    -1530), (-2754, 3315, -3978), (3978, -1530, -4029)), 0, 3, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0087 : BasePool := (.node gPool2p33_pool33_part_0085
    gPool2p33_pool33_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0088 : BasePool := (.leaf ⟨((4531,
    -3358, -1610), (3542, 4669, 230), (1150, -1150, 5635)), 3, 4, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0089 : BasePool := (.leaf ⟨((1965, 630,
    5490), (5526, -243, -1950), (18, 5826, -675)), 0, 4, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0090 : BasePool := (.node gPool2p33_pool33_part_0088
    gPool2p33_pool33_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0091 : BasePool := (.node gPool2p33_pool33_part_0087
    gPool2p33_pool33_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0092 : BasePool := (.node gPool2p33_pool33_part_0084
    gPool2p33_pool33_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0093 : BasePool := (.node gPool2p33_pool33_part_0077
    gPool2p33_pool33_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0094 : BasePool := (.leaf ⟨((-765, 2370, 5310), (5406,
    -1683, 1530), (2142, 5094, -1965)), 0, 4, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0095 : BasePool := (.leaf ⟨((-5665, -1480, -340), (-1160,
    5065, -2720), (980, -2560, -5185)), 1, 0, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0096 : BasePool := (.node gPool2p33_pool33_part_0094
    gPool2p33_pool33_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0097 : BasePool := (.leaf ⟨((-1375, -2200, -5260),
    (-5000,
    -2135, 2200), (-2740, 5000, -1375)), 1, 0, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0098 : BasePool := (.leaf ⟨((-1825, -1900, 5240), (-5548,
    89, -1900), (536, -5548, -1825)), 1, 4, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0099 : BasePool := (.node gPool2p33_pool33_part_0097
    gPool2p33_pool33_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0100 : BasePool := (.node gPool2p33_pool33_part_0096
    gPool2p33_pool33_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0101 : BasePool := (.leaf ⟨((-4993, -1276, -2800), (476,
    -5593, 1700), (-3040, 1220, 4865)), 1, 4,
    9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0102 : BasePool := (.leaf ⟨((5215, 1720, -2060), (1240,
    -5537, -1484), (-2380, 884, -5287)), 1, 6, 6,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0103 : BasePool := (.node gPool2p33_pool33_part_0101
    gPool2p33_pool33_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0104 : BasePool := (.leaf ⟨((3895, 4328, -704), (-3560,
    3671, 2872), (2560, -1480, 5065)), 3, 6, 8,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0105 : BasePool := (.leaf ⟨((4505, 3740, -340), (-3196,
    4097, 2720), (1972, -1904, 5185)), 1, 1, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0106 : BasePool := (.node gPool2p33_pool33_part_0104
    gPool2p33_pool33_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0107 : BasePool := (.node gPool2p33_pool33_part_0103
    gPool2p33_pool33_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0108 : BasePool := (.node gPool2p33_pool33_part_0100
    gPool2p33_pool33_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0109 : BasePool := (.leaf ⟨((4505, 3740, 340), (2788,
    -2975,
    -4216), (-2516, 3400, -4063)),
    2, 2, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0110 : BasePool := (.leaf ⟨((-1375, 2740, 5000), (5260,
    -1375, 2200), (2200, 5000, -2135)), 3, 0,
    9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0111 : BasePool := (.node gPool2p33_pool33_part_0109
    gPool2p33_pool33_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0112 : BasePool := (.leaf ⟨((-4265, 1880, -3560), (3640,
    -415, -4580), (-1720, -5540, -865)), 3,
    0, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0113 : BasePool := (.leaf ⟨((3267, -4050, 2706), (-3906,
    -4125, -1458), (2910, -990, -4995)), 0, 2, 9,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0114 : BasePool := (.node gPool2p33_pool33_part_0112
    gPool2p33_pool33_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0115 : BasePool := (.node gPool2p33_pool33_part_0111
    gPool2p33_pool33_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0116 : BasePool := (.leaf ⟨((-1533, -5130, 2394), (2394,
    -2835, -4542), (5130, -210, 2835)),
    0, 3, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0117 : BasePool := (.leaf ⟨((833, -5644, -1360), (-4844,
    -1433, 2980), (-3200, 700, -4865)), 1, 4,
    6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0118 : BasePool := (.node gPool2p33_pool33_part_0116
    gPool2p33_pool33_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0119 : BasePool := (.leaf ⟨((3895, 3040, -3160), (1312,
    -4841, -3040), (-4184, 1312, -3895)), 2,
    4, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0120 : BasePool := (.leaf ⟨((2719, -5192, -220), (2200,
    1375, -5260), (4708, 2356, 2585)), 2, 4, 16,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0121 : BasePool := (.node gPool2p33_pool33_part_0119
    gPool2p33_pool33_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0122 : BasePool := (.node gPool2p33_pool33_part_0118
    gPool2p33_pool33_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0123 : BasePool := (.node gPool2p33_pool33_part_0115
    gPool2p33_pool33_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0124 : BasePool := (.node gPool2p33_pool33_part_0108
    gPool2p33_pool33_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0125 : BasePool := (.node gPool2p33_pool33_part_0093
    gPool2p33_pool33_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0126 : BasePool := (.node gPool2p33_pool33_part_0062
    gPool2p33_pool33_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0127 : BasePool := (.leaf ⟨((-1055, -1540, 5560), (-1988,
    -5209, -1820), (5416, -2212, 415)), 3, 1, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0128 : BasePool := (.leaf ⟨((5065, -2560, 1480), (704,
    3895,
    4328), (-2872, -3560, 3671)), 3, 3, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0129 : BasePool := (.node gPool2p33_pool33_part_0127
    gPool2p33_pool33_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0130 : BasePool := (.leaf ⟨((-3041, 4988, 520), (-3580,
    -2585, 3860), (3512, 1684, 4385)), 3, 4, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0131 : BasePool := (.leaf ⟨((-115, 4370, 3910), (-2530,
    -3565,
    3910), (5290, -1610, 1955)), 2, 0, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0132 : BasePool := (.node gPool2p33_pool33_part_0130
    gPool2p33_pool33_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0133 : BasePool := (.node gPool2p33_pool33_part_0129
    gPool2p33_pool33_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0134 : BasePool := (.leaf ⟨((-765, -1530, -5610),
    (-2370, -5085, 1710), (-5310, 2490, 45)), 0, 0, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0135 : BasePool := (.leaf ⟨((-851, -782, -5750), (-3818,
    -4301, 1150), (-4370, 3910, 115)), 1, 4, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0136 : BasePool := (.node gPool2p33_pool33_part_0134
    gPool2p33_pool33_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0137 : BasePool := (.leaf ⟨((-4735, 380, 3440), (3460,
    385, 4720), (80, 5840, -535)), 1, 0, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0138 : BasePool := (.leaf ⟨((1865, 1480, -5360), (-5560,
    415,
    -1820), (-80, 5660, 1535)), 4, 0, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0139 : BasePool := (.node gPool2p33_pool33_part_0137
    gPool2p33_pool33_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0140 : BasePool := (.node gPool2p33_pool33_part_0136
    gPool2p33_pool33_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0141 : BasePool := (.node gPool2p33_pool33_part_0133
    gPool2p33_pool33_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0142 : BasePool := (.leaf ⟨((4865, 1700,
    -2800), (-1700, -2975, -4760), (-2800, 4760, -1975)), 1, 0, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0143 : BasePool := (.leaf ⟨((1155, -1314,
    5598), (1710, -5373, -1614), (5490, 1950, -675)), 0, 5, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0144 : BasePool := (.node gPool2p33_pool33_part_0142
    gPool2p33_pool33_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0145 : BasePool := (.leaf ⟨((3315, -2754,
    3978), (-4770, -1053, 3246), (-810, -5070, -2835)), 0, 5, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0146 : BasePool := (.leaf ⟨((3315, 4590, 1530),
    (3330, -819, -4758), (-3510, 3558, -3069)), 0, 6, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0147 : BasePool := (.node gPool2p33_pool33_part_0145
    gPool2p33_pool33_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0148 : BasePool := (.node gPool2p33_pool33_part_0144
    gPool2p33_pool33_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0149 : BasePool := (.leaf ⟨((1895,
    -340, 5540), (-1396, -5695, 128), (5372, -1360, -1921)), 1, 3, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0150 : BasePool := (.leaf ⟨((4063, 340,
    4216), (620, 5735, -1060), (-4184, 1180, 3937)), 1, 3, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0151 : BasePool := (.node gPool2p33_pool33_part_0149
    gPool2p33_pool33_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0152 : BasePool := (.leaf ⟨((4289, 620,
    -3952), (-52, -5785, -964), (-4000, 740, -4225)), 1, 3, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0153 : BasePool := (.leaf ⟨((4825, 3028, 1396),
    (1900, -479, -5528), (-2740, 5000, -1375)), 1, 6, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0154 : BasePool := (.node gPool2p33_pool33_part_0152
    gPool2p33_pool33_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0155 : BasePool := (.node gPool2p33_pool33_part_0151
    gPool2p33_pool33_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0156 : BasePool := (.node gPool2p33_pool33_part_0148
    gPool2p33_pool33_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0157 : BasePool := (.node gPool2p33_pool33_part_0141
    gPool2p33_pool33_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0158 : BasePool := (.leaf ⟨((-5567, 556, 1760), (-1844,
    -1433, -5380), (-80, -5660, 1535)), 2, 4, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0159 : BasePool := (.leaf ⟨((5815, -80, -760), (80,
    -5737,
    1216), (-760, -1216, -5687)), 2, 6, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0160 : BasePool := (.node gPool2p33_pool33_part_0158
    gPool2p33_pool33_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0161 : BasePool := (.leaf ⟨((2303, 4480, -3004), (-5360,
    1535, -1820), (-604, 3460, 4697)), 3, 3, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0162 : BasePool := (.leaf ⟨((-3545, 884, 4588), (-340,
    5695,
    -1360), (-4660, -1088, -3391)), 3, 6, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0163 : BasePool := (.node gPool2p33_pool33_part_0161
    gPool2p33_pool33_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0164 : BasePool := (.node gPool2p33_pool33_part_0160
    gPool2p33_pool33_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0165 : BasePool := (.leaf ⟨((-1481, -1720, 5408), (-4792,
    -2615, -2144), (3040, -4960, -745)), 4, 3, 10,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0166 : BasePool := (.leaf ⟨((5695, 884, 1088), (-340,
    -3545,
    4660), (1360, -4588, -3391)), 4, 6, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0167 : BasePool := (.node gPool2p33_pool33_part_0165
    gPool2p33_pool33_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0168 : BasePool := (.leaf ⟨((-4221, 2490, 3222), (870,
    5085,
    -2790), (-3978, -1530, -4029)), 0, 2, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0169 : BasePool := (.leaf ⟨((-2945, 3040, 4060), (4960,
    745,
    3040), (1060, 4960, -2945)), 1, 0, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0170 : BasePool := (.node gPool2p33_pool33_part_0168
    gPool2p33_pool33_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0171 : BasePool := (.node gPool2p33_pool33_part_0167
    gPool2p33_pool33_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0172 : BasePool := (.node gPool2p33_pool33_part_0164
    gPool2p33_pool33_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0173 : BasePool := (.leaf ⟨((-4265, 3640, 1720), (1880,
    -415, 5540), (3560, 4580, -865)), 1, 0, 11,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0174 : BasePool := (.leaf ⟨((1255, -1460, 5540), (-3740,
    -4505, -340), (4340, -3460, -1895)), 2, 0, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0175 : BasePool := (.node gPool2p33_pool33_part_0173
    gPool2p33_pool33_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0176 : BasePool := (.leaf ⟨((-935, 340, 5780), (-5380,
    -2215, -740), (2140, -5420, 665)), 2, 0, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0177 : BasePool := (.leaf ⟨((4707, -2370, -2574), (1074,
    5085, -2718), (3330, 1710, 4515)), 0, 2, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0178 : BasePool := (.node gPool2p33_pool33_part_0176
    gPool2p33_pool33_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0179 : BasePool := (.node gPool2p33_pool33_part_0175
    gPool2p33_pool33_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0180 : BasePool := (.leaf ⟨((1965, 2790, 4770), (1962,
    -5085, 2166), (5166, 870, -2637)), 0, 2, 15,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0181 : BasePool := (.leaf ⟨((-2397, -4590, 2754), (-5346,
    2205, -978), (-270, -2910, -5085)), 0, 2, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0182 : BasePool := (.node gPool2p33_pool33_part_0180
    gPool2p33_pool33_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0183 : BasePool := (.leaf ⟨((4327, 2380, -3164), (980,
    -5185, -2560), (-3836, 1360, -4223)), 1, 2, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0184 : BasePool := (.leaf ⟨((-311, -5248, 2600), (320,
    -2615, -5240), (5848, -136, 425)), 4, 1, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0185 : BasePool := (.node gPool2p33_pool33_part_0183
    gPool2p33_pool33_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0186 : BasePool := (.node gPool2p33_pool33_part_0182
    gPool2p33_pool33_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0187 : BasePool := (.node gPool2p33_pool33_part_0179
    gPool2p33_pool33_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0188 : BasePool := (.node gPool2p33_pool33_part_0172
    gPool2p33_pool33_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0189 : BasePool := (.node gPool2p33_pool33_part_0157
    gPool2p33_pool33_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0190 : BasePool := (.leaf ⟨((4007, 3076, 2980), (2524,
    -4993, 1760), (3460,
    80, -4735)), 4, 1, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0191 : BasePool := (.leaf ⟨((45, 2490, 5310), (1710,
    -5085,
    2370), (5610, 1530,
    -765)), 0, 0, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0192 : BasePool := (.node gPool2p33_pool33_part_0190
    gPool2p33_pool33_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0193 : BasePool := (.leaf ⟨((3145, -1360, 4760), (2992,
    5015, -544), (-3944, 2720,
    3383)), 4, 2, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0194 : BasePool := (.leaf ⟨((-5185, -980, 2560), (340,
    -5665, -1480), (2720, -1160, 5065)),
    4, 0, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0195 : BasePool := (.node gPool2p33_pool33_part_0193
    gPool2p33_pool33_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0196 : BasePool := (.node gPool2p33_pool33_part_0192
    gPool2p33_pool33_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0197 : BasePool := (.leaf ⟨((-2975, -1700, -4760),
    (-4900,
    -385, 3200), (-1240,
    5600, -1225)), 1, 0, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0198 : BasePool := (.leaf ⟨((4707, -1074, 3330), (2370,
    5085, -1710), (-2574, 2718,
    4515)), 0, 1, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0199 : BasePool := (.node gPool2p33_pool33_part_0197
    gPool2p33_pool33_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0200 : BasePool := (.leaf ⟨((-5185, 980, -2560), (-340,
    -5665, -1480), (-2720,
    -1160, 5065)), 1, 0, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0201 : BasePool := (.leaf ⟨((-1225, -3200, 4760), (-5600,
    -385, -1700), (1240,
    -4900, -2975)), 3, 0, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0202 : BasePool := (.node gPool2p33_pool33_part_0200
    gPool2p33_pool33_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0203 : BasePool := (.node gPool2p33_pool33_part_0199
    gPool2p33_pool33_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0204 : BasePool := (.node gPool2p33_pool33_part_0196
    gPool2p33_pool33_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0205 : BasePool := (.leaf ⟨((-4077, 2586, 3330), (-1290,
    3645, -4410), (-4014, -3798, -1965)), 0, 4, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0206 : BasePool := (.leaf ⟨((-2215, -740, -5380), (-5420,
    665,
    2140), (340, 5780, -935)), 3, 0, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0207 : BasePool := (.node gPool2p33_pool33_part_0205
    gPool2p33_pool33_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0208 : BasePool := (.leaf ⟨((-2061, 5490, 102), (-5310,
    -1965,
    -1530), (-1398, -630, 5661)), 0, 2, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0209 : BasePool := (.leaf ⟨((4125, 3510, -2250), (-1638,
    4275, 3666),
    (3834, -1950, 3987)), 0, 2, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0210 : BasePool := (.node gPool2p33_pool33_part_0208
    gPool2p33_pool33_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0211 : BasePool := (.node gPool2p33_pool33_part_0207
    gPool2p33_pool33_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0212 : BasePool := (.leaf ⟨((-1533, 5130, -2394), (-2394,
    -2835, -4542), (-5130, -210, 2835)), 0, 2, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0213 : BasePool := (.leaf ⟨((2259, -2790, 4638), (-4410,
    1965, 3330), (-3138, -4770, -1341)), 0, 3, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0214 : BasePool := (.node gPool2p33_pool33_part_0212
    gPool2p33_pool33_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0215 : BasePool := (.leaf ⟨((4515, 1710, 3330), (2718,
    -5085, -1074), (2574, 2370, -4707)), 0, 3, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0216 : BasePool := (.leaf ⟨((-3815, 4180, 1540), (-4268,
    -2849, -2840), (-1276, -2968, 4895)), 1, 1, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0217 : BasePool := (.node gPool2p33_pool33_part_0215
    gPool2p33_pool33_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0218 : BasePool := (.node gPool2p33_pool33_part_0214
    gPool2p33_pool33_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0219 : BasePool := (.node gPool2p33_pool33_part_0211
    gPool2p33_pool33_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0220 : BasePool := (.node gPool2p33_pool33_part_0204
    gPool2p33_pool33_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0221 : BasePool := (.leaf ⟨((1225, -5600, 1240), (-5728,
    -1129, 560), (-296, -1328, -5705)), 1, 1, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0222 : BasePool := (.leaf ⟨((-487, 1220, -5716), (-5380,
    -2335, -40), (-2284, 5240, 1313)), 1, 2, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0223 : BasePool := (.node gPool2p33_pool33_part_0221
    gPool2p33_pool33_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0224 : BasePool := (.leaf ⟨((3041, 3512, -3580), (520,
    -4385, -3860), (-4988, 1684, -2585)), 1, 4, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0225 : BasePool := (.leaf ⟨((919, -5792, -80), (4960,
    745,
    3040), (-2992, -544, 5015)), 1, 4, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0226 : BasePool := (.node gPool2p33_pool33_part_0224
    gPool2p33_pool33_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0227 : BasePool := (.node gPool2p33_pool33_part_0223
    gPool2p33_pool33_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0228 : BasePool := (.leaf ⟨((-4297, -3304, 2240), (-3304,
    1097, -4720), (2240, -4720, -2665)), 1, 4, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0229 : BasePool := (.leaf ⟨((-665, -4964, 3052), (-740,
    -2975, -5000), (5780, -952, -289)), 1, 6, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0230 : BasePool := (.node gPool2p33_pool33_part_0228
    gPool2p33_pool33_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0231 : BasePool := (.leaf ⟨((3937, -4184, -1180), (4216,
    4063, -340), (1060, -620, 5735)), 2, 1, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0232 : BasePool := (.leaf ⟨((1855, 3040, -4660), (-5488,
    191, -2060), (-916, 5012, 2905)), 2, 1, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0233 : BasePool := (.node gPool2p33_pool33_part_0231
    gPool2p33_pool33_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0234 : BasePool := (.node gPool2p33_pool33_part_0230
    gPool2p33_pool33_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0235 : BasePool := (.node gPool2p33_pool33_part_0227
    gPool2p33_pool33_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0236 : BasePool := (.leaf ⟨((257, 5600, -1724), (-5840,
    385,
    380), (476, 1700, 5593)), 2, 2, 6,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0237 : BasePool := (.leaf ⟨((-3169, -1480, 4708), (4792,
    415, 3356), (-1180, 5660, 985)), 2, 2, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0238 : BasePool := (.node gPool2p33_pool33_part_0236
    gPool2p33_pool33_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0239 : BasePool := (.leaf ⟨((-2335, 4280, -3260), (-2168,
    -4001, -3700), (-4924, -268, 3175)), 2, 4, 6,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0240 : BasePool := (.leaf ⟨((1409, -1312, -5540), (5680,
    -65, 1460), (-388, -5716, 1255)), 2, 4, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0241 : BasePool := (.node gPool2p33_pool33_part_0239
    gPool2p33_pool33_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0242 : BasePool := (.node gPool2p33_pool33_part_0238
    gPool2p33_pool33_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0243 : BasePool := (.leaf ⟨((2975, -4828, -1496), (4900,
    2329, 2228), (-1240, -2380, 5215)), 2, 6,
    2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0244 : BasePool := (.leaf ⟨((2623, -5236, -320), (-4436,
    -2023, -3260), (2800, 1700, -4865)), 3, 1, 3,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0245 : BasePool := (.node gPool2p33_pool33_part_0243
    gPool2p33_pool33_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0246 : BasePool := (.leaf ⟨((4007, 3076, -2980), (2524,
    -4993, -1760), (-3460, -80, -4735)), 3, 1,
    15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0247 : BasePool := (.leaf ⟨((4289, 52, -4000), (620,
    5785,
    740), (3952, -964, 4225)), 3, 1, 16,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0248 : BasePool := (.node gPool2p33_pool33_part_0246
    gPool2p33_pool33_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0249 : BasePool := (.node gPool2p33_pool33_part_0245
    gPool2p33_pool33_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0250 : BasePool := (.node gPool2p33_pool33_part_0242
    gPool2p33_pool33_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0251 : BasePool := (.node gPool2p33_pool33_part_0235
    gPool2p33_pool33_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0252 : BasePool := (.node gPool2p33_pool33_part_0220
    gPool2p33_pool33_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0253 : BasePool := (.node gPool2p33_pool33_part_0189
    gPool2p33_pool33_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0254 : BasePool := (.node gPool2p33_pool33_part_0126
    gPool2p33_pool33_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0255 : BasePool := (.leaf ⟨((-385, 3460, -4720),
    (-4444, 2905, 2492), (3808, 3740, 2431)), 3, 3, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0256 : BasePool := (.leaf ⟨((-5471, -1720, 1228), (1528,
    -865, 5596), (-1460, 5540, 1255)), 3, 3, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0257 : BasePool := (.node gPool2p33_pool33_part_0255
    gPool2p33_pool33_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0258 : BasePool := (.leaf ⟨((1855, -3040, 4660), (5488,
    191, -2060), (916, 5012, 2905)), 3, 4, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0259 : BasePool := (.leaf ⟨((2975, 4828, 1496), (-4900,
    2329,
    2228), (1240, -2380, 5215)), 3, 6, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0260 : BasePool := (.node gPool2p33_pool33_part_0258
    gPool2p33_pool33_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0261 : BasePool := (.node gPool2p33_pool33_part_0257
    gPool2p33_pool33_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0262 : BasePool := (.leaf ⟨((1025, 5764, -352), (3740,
    -935, -4420), (-4400, 548, -3839)), 3, 6, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0263 : BasePool := (.leaf ⟨((-3127, -4736, 1480), (4736,
    -2327,
    2560), (-1480, 2560, 5065)), 4, 1, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0264 : BasePool := (.node gPool2p33_pool33_part_0262
    gPool2p33_pool33_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0265 : BasePool := (.leaf ⟨((-3295, -4760, 940), (3176,
    -2975,
    -3932), (3668, -1700, 4249)), 4, 2, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0266 : BasePool := (.leaf ⟨((311, -320, 5848), (-5248,
    -2615, 136),
    (2600, -5240, -425)), 4, 2, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0267 : BasePool := (.node gPool2p33_pool33_part_0265
    gPool2p33_pool33_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0268 : BasePool := (.node gPool2p33_pool33_part_0264
    gPool2p33_pool33_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0269 : BasePool := (.node gPool2p33_pool33_part_0261
    gPool2p33_pool33_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0270 : BasePool := (.leaf ⟨((-1055, 3560, -4540),
    (5464, -865, -1948), (-1852, -4580, -3161)), 4, 2, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0271 : BasePool := (.leaf ⟨((-4183, -3560, 2056),
    (1880, -4265, -3560), (3656, -1880, 4183)), 4, 2, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0272 : BasePool := (.node gPool2p33_pool33_part_0270
    gPool2p33_pool33_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0273 : BasePool := (.leaf ⟨((4511, -3740,
    -248), (-3748, -4505, -236), (-40, 340, -5855)), 4, 3, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0274 : BasePool := (.leaf ⟨((1955, 3910, -3910),
    (-5290, 115, -2530), (-1610, 4370, 3565)), 3, 0, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0275 : BasePool := (.node gPool2p33_pool33_part_0273
    gPool2p33_pool33_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0276 : BasePool := (.node gPool2p33_pool33_part_0272
    gPool2p33_pool33_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0277 : BasePool := (.leaf ⟨((-345, 5796,
    -828), (-4140, 345, 4140), (4140, 828, 4071)), 0, 6, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0278 : BasePool := (.leaf ⟨((-4125, 3510, -2250),
    (-3222, -675, 4854), (2646, 4650, 2403)), 0, 2, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0279 : BasePool := (.node gPool2p33_pool33_part_0277
    gPool2p33_pool33_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0280 : BasePool := (.leaf ⟨((2903, -3880,
    -3304), (40, -3785, 4480), (-5096, -2240, -1847)), 1, 3, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0281 : BasePool := (.leaf ⟨((-287, 5816, 700),
    (-4184, 287, -4100), (-4100, -700, 4135)), 3, 4, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0282 : BasePool := (.node gPool2p33_pool33_part_0280
    gPool2p33_pool33_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0283 : BasePool := (.node gPool2p33_pool33_part_0279
    gPool2p33_pool33_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0284 : BasePool := (.node gPool2p33_pool33_part_0276
    gPool2p33_pool33_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0285 : BasePool := (.node gPool2p33_pool33_part_0269
    gPool2p33_pool33_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0286 : BasePool := (.leaf ⟨((-2945, -1060, -4960),
    (-4060,
    -2945, 3040), (-3040, 4960, 745)), 4, 0, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0287 : BasePool := (.leaf ⟨((1705, -5560, 760), (-632,
    599,
    5800), (-5576, -1768, -425)), 3, 1, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0288 : BasePool := (.node gPool2p33_pool33_part_0286
    gPool2p33_pool33_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0289 : BasePool := (.leaf ⟨((-3017, 4256, 2680), (-544,
    -3383, 4760), (5000, 2200, 2135)), 3, 4, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0290 : BasePool := (.leaf ⟨((-4951, -2600, 1768), (-1768,
    -425, -5576), (2600, -5240, -425)), 4, 3, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0291 : BasePool := (.node gPool2p33_pool33_part_0289
    gPool2p33_pool33_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0292 : BasePool := (.node gPool2p33_pool33_part_0288
    gPool2p33_pool33_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0293 : BasePool := (.leaf ⟨((-257, 476, 5840), (-1724,
    -5593, 380), (5600, -1700, 385)), 4, 4, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0294 : BasePool := (.leaf ⟨((-3895, 2560, 3560), (3040,
    -1855, 4660), (3160, 4940, -95)), 3, 0, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0295 : BasePool := (.node gPool2p33_pool33_part_0293
    gPool2p33_pool33_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0296 : BasePool := (.leaf ⟨((-2975, 1700, 4760), (4900,
    -385, 3200), (1240, 5600, -1225)), 4, 0, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0297 : BasePool := (.leaf ⟨((2791, 2212, -4660), (-1220,
    -4865, -3040), (-5012, 2416, -1855)), 2, 4, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0298 : BasePool := (.node gPool2p33_pool33_part_0296
    gPool2p33_pool33_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0299 : BasePool := (.node gPool2p33_pool33_part_0295
    gPool2p33_pool33_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0300 : BasePool := (.node gPool2p33_pool33_part_0292
    gPool2p33_pool33_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0301 : BasePool := (.leaf ⟨((2239, -3052, -4480), (4340,
    -1895, 3460), (-3248, -4636, 1535)), 4, 4,
    5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0302 : BasePool := (.leaf ⟨((765, -1530, 5610), (-2826,
    -5043, -990), (5082, -2574, -1395)), 0, 1, 15,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0303 : BasePool := (.node gPool2p33_pool33_part_0301
    gPool2p33_pool33_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0304 : BasePool := (.leaf ⟨((4515, 3330, -1710), (2574,
    -4707, -2370), (-2718, 1074, -5085)), 0, 4,
    10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0305 : BasePool := (.leaf ⟨((-5015, -2720, 1360), (-1760,
    457, -5576), (2480, -5176, -1207)), 1, 6, 4,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0306 : BasePool := (.node gPool2p33_pool33_part_0304
    gPool2p33_pool33_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0307 : BasePool := (.node gPool2p33_pool33_part_0303
    gPool2p33_pool33_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0308 : BasePool := (.leaf ⟨((4301, -3910, -782), (-2530,
    -3565, 3910), (-3082, -2530,
    -4301)), 2, 2, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0309 : BasePool := (.leaf ⟨((989, -598, -5750), (5198,
    -2461, 1150), (-2530, -5290, 115)),
    2, 1, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0310 : BasePool := (.node gPool2p33_pool33_part_0308
    gPool2p33_pool33_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0311 : BasePool := (.leaf ⟨((115, -506, 5842), (2530,
    -5267,
    -506), (5290, 2530, 115)), 1,
    5, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0312 : BasePool := (.leaf ⟨((-1955, 782, -5474), (5290,
    1955, -1610), (1610, -5474, -1357)), 3, 5, 2,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0313 : BasePool := (.node gPool2p33_pool33_part_0311
    gPool2p33_pool33_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0314 : BasePool := (.node gPool2p33_pool33_part_0310
    gPool2p33_pool33_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0315 : BasePool := (.node gPool2p33_pool33_part_0307
    gPool2p33_pool33_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0316 : BasePool := (.node gPool2p33_pool33_part_0300
    gPool2p33_pool33_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0317 : BasePool := (.node gPool2p33_pool33_part_0285
    gPool2p33_pool33_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0318 : BasePool := (.leaf ⟨((-1955, -4462, -3266),
    (-3910,
    3565,
    -2530), (3910, 1334, -4163)), 3, 5, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0319 : BasePool := (.leaf ⟨((-935, 340, 5780), (5780,
    -289,
    952),
    (340, 5848, -289)), 2, 6, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0320 : BasePool := (.node gPool2p33_pool33_part_0318
    gPool2p33_pool33_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0321 : BasePool := (.leaf ⟨((-5287, 884, 2380), (340,
    5695,
    -1360),
    (-2516, -1088, -5185)), 2, 1, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0322 : BasePool := (.leaf ⟨((5695, -340, -1360), (-884,
    -5287, -2380),
    (-1088, 2516, -5185)), 4, 1, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0323 : BasePool := (.node gPool2p33_pool33_part_0321
    gPool2p33_pool33_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0324 : BasePool := (.node gPool2p33_pool33_part_0320
    gPool2p33_pool33_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0325 : BasePool := (.leaf ⟨((2975, 2788, 4216), (3740,
    -4505,
    340), (3400, 2516, -4063)), 4, 6, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0326 : BasePool := (.leaf ⟨((-4515, 3330, 1710), (-630,
    1965, -5490),
    (-3690, -4410, -1155)), 0, 0, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0327 : BasePool := (.node gPool2p33_pool33_part_0325
    gPool2p33_pool33_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0328 : BasePool := (.leaf ⟨((5325, -2250, -990), (990,
    4125,
    -4050), (2250, 3510, 4125)), 0, 0, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0329 : BasePool := (.leaf ⟨((2135, -1240, 5320), (-2680,
    -5215, -140),
    (4760, -2380, -2465)), 2, 0, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0330 : BasePool := (.node gPool2p33_pool33_part_0328
    gPool2p33_pool33_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0331 : BasePool := (.node gPool2p33_pool33_part_0327
    gPool2p33_pool33_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0332 : BasePool := (.node gPool2p33_pool33_part_0324
    gPool2p33_pool33_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0333 : BasePool := (.leaf ⟨((-535, 5680, 1360),
    (-5360, 65, -2380), (-2320, -1460, 5185)), 4, 0, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0334 : BasePool := (.leaf ⟨((2335, 3260, 4280), (1220,
    -4865, 3040), (5240, -320, -2615)), 4, 0, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0335 : BasePool := (.node gPool2p33_pool33_part_0333
    gPool2p33_pool33_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0336 : BasePool := (.leaf ⟨((665, 2140, -5420), (5780,
    -935, 340), (-740, -5380, -2215)), 4, 0, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0337 : BasePool := (.leaf ⟨((-1985, -2860, -4720),
    (-5420,
    65,
    2240), (-1040, 5120, -2665)), 4, 0, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0338 : BasePool := (.node gPool2p33_pool33_part_0336
    gPool2p33_pool33_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0339 : BasePool := (.node gPool2p33_pool33_part_0335
    gPool2p33_pool33_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0340 : BasePool := (.leaf ⟨((-765, -5610, -1530),
    (-3990, 1629, -3978), (4230, 522, -4029)), 0, 5, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0341 : BasePool := (.leaf ⟨((-4125, -3222, -2646),
    (-3510, 675, 4650), (-2250, 4854, -2403)), 0, 5, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0342 : BasePool := (.node gPool2p33_pool33_part_0340
    gPool2p33_pool33_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0343 : BasePool := (.leaf ⟨((3145, 1360,
    -4760), (1040, -5695, -940), (-4840, -340, -3295)), 1, 0, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0344 : BasePool := (.leaf ⟨((385, -380, -5840),
    (3460, 4735, -80), (4720, -3440, 535)), 1, 0, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0345 : BasePool := (.node gPool2p33_pool33_part_0343
    gPool2p33_pool33_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0346 : BasePool := (.node gPool2p33_pool33_part_0342
    gPool2p33_pool33_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0347 : BasePool := (.node gPool2p33_pool33_part_0339
    gPool2p33_pool33_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0348 : BasePool := (.node gPool2p33_pool33_part_0332
    gPool2p33_pool33_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0349 : BasePool := (.leaf ⟨((-2975, 4900, 1240), (1700,
    -385, 5600), (4760, 3200, -1225)), 1, 0, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0350 : BasePool := (.leaf ⟨((-4825, 3260, 700), (-2740,
    -3175, -4100), (-1900, -3700, 4135)), 2, 0, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0351 : BasePool := (.node gPool2p33_pool33_part_0349
    gPool2p33_pool33_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0352 : BasePool := (.leaf ⟨((5705, -560, -1240), (560,
    -3905, 4340), (-1240, -4340, -3745)), 3, 0, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0353 : BasePool := (.leaf ⟨((-1375, 2200, -5260), (5000,
    -2135, -2200), (-2740, -5000, -1375)), 3, 0, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0354 : BasePool := (.node gPool2p33_pool33_part_0352
    gPool2p33_pool33_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0355 : BasePool := (.node gPool2p33_pool33_part_0351
    gPool2p33_pool33_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0356 : BasePool := (.leaf ⟨((-2615, 320, -5240), (-3040,
    -4865, 1220), (-4280, 3260, 2335)), 3, 0, 13,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0357 : BasePool := (.leaf ⟨((-2585, 3860, 3580), (2980,
    -2215, 4540), (4340, 3820, -985)), 3, 0, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0358 : BasePool := (.node gPool2p33_pool33_part_0356
    gPool2p33_pool33_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0359 : BasePool := (.leaf ⟨((-535, -5840, 80), (-4720,
    385,
    -3460), (3440, -380, -4735)), 3, 0, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0360 : BasePool := (.leaf ⟨((415, -1480, 5660), (-5560,
    -1865, -80), (1820, -5360, -1535)), 4, 0, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0361 : BasePool := (.node gPool2p33_pool33_part_0359
    gPool2p33_pool33_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0362 : BasePool := (.node gPool2p33_pool33_part_0358
    gPool2p33_pool33_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0363 : BasePool := (.node gPool2p33_pool33_part_0355
    gPool2p33_pool33_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0364 : BasePool := (.leaf ⟨((-4385, 2600, 2900), (3400,
    425,
    4760), (1900, 5240, -1825)), 4,
    0, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0365 : BasePool := (.leaf ⟨((-2019, -3042, 4590), (1458,
    4419, 3570), (-5310, 2370, -765)), 0, 1, 1,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0366 : BasePool := (.node gPool2p33_pool33_part_0364
    gPool2p33_pool33_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0367 : BasePool := (.leaf ⟨((-2205, -3690, -3990), (1926,
    -4557, 3150), (-5082, -126, 2925)), 0, 1,
    9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0368 : BasePool := (.leaf ⟨((-4275, 450, 3990), (4014,
    627,
    4230), (-102, 5814, -765)), 0, 1, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0369 : BasePool := (.node gPool2p33_pool33_part_0367
    gPool2p33_pool33_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0370 : BasePool := (.node gPool2p33_pool33_part_0366
    gPool2p33_pool33_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0371 : BasePool := (.leaf ⟨((-819, 3330, 4758), (4590,
    3315,
    -1530), (-3558, 3510, -3069)), 0, 2,
    5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0372 : BasePool := (.leaf ⟨((-4515, 3690, 630), (-1638,
    -2835, 4866), (3366, 3570, 3213)), 0, 2, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0373 : BasePool := (.node gPool2p33_pool33_part_0371
    gPool2p33_pool33_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0374 : BasePool := (.leaf ⟨((3789, 2910, 3402), (2370,
    -5085, 1710), (3798, 270, -4461)), 0, 2, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0375 : BasePool := (.leaf ⟨((-675, -18, 5826), (-5490,
    1965,
    -630), (-1950, -5526, -243)), 0, 5, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0376 : BasePool := (.node gPool2p33_pool33_part_0374
    gPool2p33_pool33_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0377 : BasePool := (.node gPool2p33_pool33_part_0373
    gPool2p33_pool33_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0378 : BasePool := (.node gPool2p33_pool33_part_0370
    gPool2p33_pool33_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0379 : BasePool := (.node gPool2p33_pool33_part_0363
    gPool2p33_pool33_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0380 : BasePool := (.node gPool2p33_pool33_part_0348
    gPool2p33_pool33_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0381 : BasePool := (.node gPool2p33_pool33_part_0317
    gPool2p33_pool33_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0382 : BasePool := (.leaf ⟨((-3315, -3330, 3510), (-4590,
    819, -3558),
    (1530, -4758, -3069)), 0, 5, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0383 : BasePool := (.leaf ⟨((4275, -2922, -2754), (2490,
    5085, -1530),
    (3150, -54, 4947)), 0, 6, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0384 : BasePool := (.node gPool2p33_pool33_part_0382
    gPool2p33_pool33_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0385 : BasePool := (.leaf ⟨((3315, -4590, -1530), (4770,
    3411, 102),
    (810, -1302, 5661)), 0, 6, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0386 : BasePool := (.leaf ⟨((-4995, 1458, 2706), (-990,
    4125, -4050), (-2910,
    -3906, -3267)), 0, 6, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0387 : BasePool := (.node gPool2p33_pool33_part_0385
    gPool2p33_pool33_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0388 : BasePool := (.node gPool2p33_pool33_part_0384
    gPool2p33_pool33_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0389 : BasePool := (.leaf ⟨((-1225, 5600, 1240), (-3200,
    385,
    -4900), (-4760, -1700, 2975)), 2, 0, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0390 : BasePool := (.leaf ⟨((-5185, 980, 2560), (-340,
    -5665, 1480),
    (2720, 1160, 5065)), 2, 0, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0391 : BasePool := (.node gPool2p33_pool33_part_0389
    gPool2p33_pool33_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0392 : BasePool := (.leaf ⟨((535, -4720, -3440), (5840,
    385,
    380),
    (-80, -3460, 4735)), 3, 0, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0393 : BasePool := (.leaf ⟨((-2135, -2200, -5000),
    (-5000,
    -1375, 2740),
    (-2200, 5260, -1375)), 3, 0, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0394 : BasePool := (.node gPool2p33_pool33_part_0392
    gPool2p33_pool33_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0395 : BasePool := (.node gPool2p33_pool33_part_0391
    gPool2p33_pool33_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0396 : BasePool := (.node gPool2p33_pool33_part_0388
    gPool2p33_pool33_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0397 : BasePool := (.leaf ⟨((-5665, 340, 1480),
    (-980, -5185, -2560), (1160, -2720, 5065)), 4, 0, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0398 : BasePool := (.leaf ⟨((-2135, -2200, 5000),
    (-5000, -1375, -2740), (2200, -5260, -1375)), 4, 0, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0399 : BasePool := (.node gPool2p33_pool33_part_0397
    gPool2p33_pool33_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0400 : BasePool := (.leaf ⟨((3267, 2706,
    -4050), (2910, -4995, -990), (-3906, -1458, -4125)), 0, 1, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0401 : BasePool := (.leaf ⟨((5571, -1722,
    -630), (1722, 4221, 3690), (-630, -3690, 4515)), 0, 1, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0402 : BasePool := (.node gPool2p33_pool33_part_0400
    gPool2p33_pool33_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0403 : BasePool := (.node gPool2p33_pool33_part_0399
    gPool2p33_pool33_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0404 : BasePool := (.leaf ⟨((-1965, 3330, 4410), (4014,
    4077, -1290), (-3798, 2586, -3645)), 0, 1, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0405 : BasePool := (.leaf ⟨((-5661, 1302, 810), (-102,
    -3411, 4770), (1530, 4590, 3315)), 0, 1, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0406 : BasePool := (.node gPool2p33_pool33_part_0404
    gPool2p33_pool33_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0407 : BasePool := (.leaf ⟨((675, 3510, 4650), (3222,
    -4125,
    2646), (4854, 2250, -2403)), 0, 2, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0408 : BasePool := (.leaf ⟨((-3789,
    -2370, 3798), (-2910, 5085, 270), (-3402, -1710, -4461)), 0, 2, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0409 : BasePool := (.node gPool2p33_pool33_part_0407
    gPool2p33_pool33_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0410 : BasePool := (.node gPool2p33_pool33_part_0406
    gPool2p33_pool33_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0411 : BasePool := (.node gPool2p33_pool33_part_0403
    gPool2p33_pool33_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0412 : BasePool := (.node gPool2p33_pool33_part_0396
    gPool2p33_pool33_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0413 : BasePool := (.leaf ⟨((-4461, 1710, 3402), (270,
    -5085, 2910), (3798, 2370, 3789)), 0, 2, 12,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0414 : BasePool := (.leaf ⟨((-45, -5514, -1998), (-2490,
    1827, -4986), (5310, 810, -2355)), 0, 6, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0415 : BasePool := (.node gPool2p33_pool33_part_0413
    gPool2p33_pool33_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0416 : BasePool := (.leaf ⟨((2975, -3740, -3400), (740,
    4225, -4000), (5000, 1600, 2615)), 3, 0, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0417 : BasePool := (.leaf ⟨((-3145, 4840, 1040), (-4760,
    -3295, 940), (1360, -340, 5695)), 3, 0, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0418 : BasePool := (.node gPool2p33_pool33_part_0416
    gPool2p33_pool33_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0419 : BasePool := (.node gPool2p33_pool33_part_0415
    gPool2p33_pool33_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0420 : BasePool := (.leaf ⟨((5185, -2740, -80), (2380,
    4415,
    3040), (-1360, -2720, 5015)), 3, 0,
    18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0421 : BasePool := (.leaf ⟨((-3213, -1734, -4590),
    (-1290,
    -4995, 2790), (-4734, 2538, 2355)), 0, 1, 9,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0422 : BasePool := (.node gPool2p33_pool33_part_0420
    gPool2p33_pool33_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0423 : BasePool := (.leaf ⟨((1155, 1926, -5418), (-4410,
    3843, 426), (3690, 3990, 2205)), 0, 6, 5,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0424 : BasePool := (.leaf ⟨((-2585, 940, -5180), (-4076,
    3295, 2632), (3332, 4760, -799)), 1, 2, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0425 : BasePool := (.node gPool2p33_pool33_part_0423
    gPool2p33_pool33_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0426 : BasePool := (.node gPool2p33_pool33_part_0422
    gPool2p33_pool33_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0427 : BasePool := (.node gPool2p33_pool33_part_0419
    gPool2p33_pool33_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0428 : BasePool := (.leaf ⟨((-65, -1460, 5680), (-5716,
    -1255, -388), (1312, -5540, -1409)),
    1, 2, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0429 : BasePool := (.leaf ⟨((4007, -3460, -2524), (2980,
    4735, -1760), (3076, -80, 4993)), 1, 2, 6,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0430 : BasePool := (.node gPool2p33_pool33_part_0428
    gPool2p33_pool33_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0431 : BasePool := (.leaf ⟨((-1183, -5560, -1444),
    (-3640,
    -415, 4580), (-4444, 1820, -3367)), 1, 2,
    6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0432 : BasePool := (.leaf ⟨((3175, 2740, -4100), (-4916,
    1375, -2888), (-388, 5000, 3041)), 1, 2, 6,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0433 : BasePool := (.node gPool2p33_pool33_part_0431
    gPool2p33_pool33_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0434 : BasePool := (.node gPool2p33_pool33_part_0430
    gPool2p33_pool33_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0435 : BasePool := (.leaf ⟨((2335, -5240, -1220), (5176,
    1825, 2068), (-1468, -1900, 5351)),
    1, 2, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0436 : BasePool := (.leaf ⟨((-3041, 520, -4988), (-3512,
    -4385, 1684), (-3580, 3860, 2585)), 1, 2,
    8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0437 : BasePool := (.node gPool2p33_pool33_part_0435
    gPool2p33_pool33_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0438 : BasePool := (.leaf ⟨((-193, -4960, -3124), (4720,
    -1985, 2860), (-3476, -2420, 4057)), 1,
    2, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0439 : BasePool := (.leaf ⟨((-2777, -2420, 4564), (140,
    -5215, -2680), (5164, -1160, 2527)), 1, 2, 11,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0440 : BasePool := (.node gPool2p33_pool33_part_0438
    gPool2p33_pool33_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0441 : BasePool := (.node gPool2p33_pool33_part_0437
    gPool2p33_pool33_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0442 : BasePool := (.node gPool2p33_pool33_part_0434
    gPool2p33_pool33_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0443 : BasePool := (.node gPool2p33_pool33_part_0427
    gPool2p33_pool33_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0444 : BasePool := (.node gPool2p33_pool33_part_0412
    gPool2p33_pool33_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0445 : BasePool := (.leaf ⟨((5665, -1160, -980), (616,
    5215,
    -2612),
    (1388, 2420, 5159)), 1, 2, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0446 : BasePool := (.leaf ⟨((-457, -1600, 5624), (-5120,
    -2615, -1160),
    (2824, -5000, -1193)), 1, 2, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0447 : BasePool := (.node gPool2p33_pool33_part_0445
    gPool2p33_pool33_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0448 : BasePool := (.leaf ⟨((-5761, 320, 1052), (848,
    4865,
    3164),
    (-700, 3260, -4825)), 1, 2, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0449 : BasePool := (.leaf ⟨((2431, -560, 5308), (-3808,
    3905, 2156), (-3740,
    -4340, 1255)), 1, 2, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0450 : BasePool := (.node gPool2p33_pool33_part_0448
    gPool2p33_pool33_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0451 : BasePool := (.node gPool2p33_pool33_part_0447
    gPool2p33_pool33_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0452 : BasePool := (.leaf ⟨((4825, 2188, -2516), (1900,
    -5441,
    -1088), (-2740, 80, -5185)), 1, 5, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0453 : BasePool := (.leaf ⟨((3745, 1612, 4216), (-4340,
    2791, 2788),
    (-1240, -4900, 2975)), 1, 5, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0454 : BasePool := (.node gPool2p33_pool33_part_0452
    gPool2p33_pool33_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0455 : BasePool := (.leaf ⟨((2135, -2680, 4760), (-5000,
    -3017,
    544), (2200, -4256, -3383)), 1, 5, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0456 : BasePool := (.leaf ⟨((425, -136, -5848), (-760,
    -5815, 80),
    (-5800, 752, -439)), 1, 5, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0457 : BasePool := (.node gPool2p33_pool33_part_0455
    gPool2p33_pool33_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0458 : BasePool := (.node gPool2p33_pool33_part_0454
    gPool2p33_pool33_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0459 : BasePool := (.node gPool2p33_pool33_part_0451
    gPool2p33_pool33_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0460 : BasePool := (.leaf ⟨((-2135, -4184, -3512),
    (4760, 425, -3400), (2680, -4088, 3241)), 1, 5, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0461 : BasePool := (.leaf ⟨((5185, -752, -2636), (2720,
    2111, 4748), (340, -5420, 2215)), 1, 5, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0462 : BasePool := (.node gPool2p33_pool33_part_0460
    gPool2p33_pool33_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0463 : BasePool := (.leaf ⟨((2615, -4000, -3400),
    (-3040, 1943, -4624), (4280, 3824, -1207)), 1, 6, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0464 : BasePool := (.leaf ⟨((-5225, 544, 2608), (-1760,
    -5015, -2480), (2000, -2992, 4631)), 1, 6, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0465 : BasePool := (.node gPool2p33_pool33_part_0463
    gPool2p33_pool33_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0466 : BasePool := (.node gPool2p33_pool33_part_0462
    gPool2p33_pool33_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0467 : BasePool := (.leaf ⟨((-425, 5848, 136),
    (2600, 311, -5248), (-5240, -320, -2615)), 1, 6, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0468 : BasePool := (.leaf ⟨((2585, -364, 5252), (-4940,
    1855, 2560), (-1820, -5552, 511)), 1, 6, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0469 : BasePool := (.node gPool2p33_pool33_part_0467
    gPool2p33_pool33_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0470 : BasePool := (.leaf ⟨((-1535, -80, -5660), (1760,
    5567, -556), (5380, -1844, -1433)), 1, 6, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0471 : BasePool := (.leaf ⟨((-65, 5716, 1312), (1460,
    -1255,
    5540), (5680, 388, -1409)), 1, 6, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0472 : BasePool := (.node gPool2p33_pool33_part_0470
    gPool2p33_pool33_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0473 : BasePool := (.node gPool2p33_pool33_part_0469
    gPool2p33_pool33_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0474 : BasePool := (.node gPool2p33_pool33_part_0466
    gPool2p33_pool33_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0475 : BasePool := (.node gPool2p33_pool33_part_0459
    gPool2p33_pool33_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0476 : BasePool := (.leaf ⟨((-5015,
    2992, 544), (80, -919, 5792), (3040, 4960, 745)), 1, 6, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0477 : BasePool := (.leaf ⟨((-425, -4184,
    -4088), (-4760, -2135, 2680), (-3400, 3512, -3241)), 1, 6, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0478 : BasePool := (.node gPool2p33_pool33_part_0476
    gPool2p33_pool33_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0479 : BasePool := (.leaf ⟨((-3425,
    100, 4760), (-2212, 5159, -1700), (-4216, -2788, -2975)), 2, 1, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0480 : BasePool := (.leaf ⟨((2335, -1220,
    5240), (1468, -5351, -1900), (5176, 2068, -1825)), 2, 1, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0481 : BasePool := (.node gPool2p33_pool33_part_0479
    gPool2p33_pool33_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0482 : BasePool := (.node gPool2p33_pool33_part_0478
    gPool2p33_pool33_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0483 : BasePool := (.leaf ⟨((-1055, -3140, -4840),
    (-5372,
    2329, -340), (2104, 4372, -3295)), 2, 1, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0484 : BasePool := (.leaf ⟨((-1825, -1900, -5240), (2068,
    -5351, 1220), (-5176, -1468, 2335)), 2, 1, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0485 : BasePool := (.node gPool2p33_pool33_part_0483
    gPool2p33_pool33_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0486 : BasePool := (.leaf ⟨((985, 1180, 5660), (-4708,
    -3169, 1480), (3356, -4792, 415)), 2, 1, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0487 : BasePool := (.leaf ⟨((-1631, -908, -5560), (5620,
    -665, -1540), (-392, -5756, 1055)), 2, 1, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0488 : BasePool := (.node gPool2p33_pool33_part_0486
    gPool2p33_pool33_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0489 : BasePool := (.node gPool2p33_pool33_part_0485
    gPool2p33_pool33_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0490 : BasePool := (.node gPool2p33_pool33_part_0482
    gPool2p33_pool33_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0491 : BasePool := (.leaf ⟨((-2431, -3808, -3740), (4720,
    385, -3460), (2492, -4444, 2905)), 2, 1,
    11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0492 : BasePool := (.leaf ⟨((-1481, -5408, -1720), (3040,
    745, -4960), (4792, -2144, 2615)), 2, 1, 11,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0493 : BasePool := (.node gPool2p33_pool33_part_0491
    gPool2p33_pool33_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0494 : BasePool := (.leaf ⟨((-2537, -4016, 3440), (-2384,
    -2537, -4720), (4720, -3440, -535)), 2, 1,
    12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0495 : BasePool := (.leaf ⟨((-4385, -1580, 3560), (3308,
    1319, 4660), (-2056, 5492, -95)), 2, 1, 12,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0496 : BasePool := (.node gPool2p33_pool33_part_0494
    gPool2p33_pool33_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0497 : BasePool := (.node gPool2p33_pool33_part_0493
    gPool2p33_pool33_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0498 : BasePool := (.leaf ⟨((-665, 1540, -5620), (-5756,
    -1055, 392), (-908, 5560, 1631)),
    2, 2, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0499 : BasePool := (.leaf ⟨((1255, -1460, 5540), (-5716,
    65,
    1312), (-388, -5680, -1409)), 2, 2, 7,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0500 : BasePool := (.node gPool2p33_pool33_part_0498
    gPool2p33_pool33_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0501 : BasePool := (.leaf ⟨((1409, 5540, 1312), (388,
    1255,
    -5716), (-5680, 1460, -65)), 2, 2, 12,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0502 : BasePool := (.leaf ⟨((289, 340, -5848), (-4652,
    -3545, -436), (-3560, 4660, 95)), 2, 2, 15,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0503 : BasePool := (.node gPool2p33_pool33_part_0501
    gPool2p33_pool33_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0504 : BasePool := (.node gPool2p33_pool33_part_0500
    gPool2p33_pool33_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0505 : BasePool := (.node gPool2p33_pool33_part_0497
    gPool2p33_pool33_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0506 : BasePool := (.node gPool2p33_pool33_part_0490
    gPool2p33_pool33_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0507 : BasePool := (.node gPool2p33_pool33_part_0475
    gPool2p33_pool33_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0508 : BasePool := (.node gPool2p33_pool33_part_0444
    gPool2p33_pool33_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0509 : BasePool := (.node gPool2p33_pool33_part_0381
    gPool2p33_pool33_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p33_pool33_part_0510 : BasePool := (.node gPool2p33_pool33_part_0254
    gPool2p33_pool33_part_0509)

/-- Generated certificate root. -/
noncomputable def pool33 : BasePool := gPool2p33_pool33_part_0510

theorem pool33_ok : poolValid 17 23 dirs17 dirs23 pool33 = true := by
  decide +kernel

end Sun273568.Quad.Geo2
