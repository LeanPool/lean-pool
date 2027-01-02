/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable2

/-! # Quad Geo Pool2p35 -/

@[expose] public section

namespace Sun273568.Quad.Geo2
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool35` for the quad geo pool2p35 case. -/
noncomputable abbrev gPool2p35_pool35Part0000 : BasePool := (.leaf ⟨((-1207, -1360, -5576),
    (-2480,
    -5015, 1760), (-5176, 2720, 457)), 2, 2, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0001 : BasePool := (.leaf ⟨((-2215, 740, 5380), (-3524,
    4225,
    -2032), (-4132, -4000, -1151)), 2, 2, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0002 : BasePool := (.node gPool2p35_pool35Part0000
    gPool2p35_pool35Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0003 : BasePool := (.leaf ⟨((-1831, -5500, 892), (4708,
    -1025, 3344), (-2980, 1760, 4735)), 2, 2, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0004 : BasePool := (.leaf ⟨((1727, -5260, 1936), (3860,
    2585,
    3580), (-4064, 220, 4223)), 2, 2, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0005 : BasePool := (.node gPool2p35_pool35Part0003
    gPool2p35_pool35Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0006 : BasePool := (.node gPool2p35_pool35Part0002
    gPool2p35_pool35Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0007 : BasePool := (.leaf ⟨((2903, -3880, 3304), (40,
    -3785, -4480), (5096, 2240, -1847)), 2, 2, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0008 : BasePool := (.leaf ⟨((-4825, -2740, 1900), (-1396,
    -1375, -5528), (3028, -5000, 479)), 2, 2, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0009 : BasePool := (.node gPool2p35_pool35Part0007
    gPool2p35_pool35Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0010 : BasePool := (.leaf ⟨((-1055, 5560, -1540),
    (5416, 415, -2212), (-1988, -1820, -5209)), 2, 2, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0011 : BasePool := (.leaf ⟨((-857, -5540, 1724),
    (5660, -415, 1480), (-1276, 1880, 5407)), 2, 2, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0012 : BasePool := (.node gPool2p35_pool35Part0010
    gPool2p35_pool35Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0013 : BasePool := (.node gPool2p35_pool35Part0009
    gPool2p35_pool35Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0014 : BasePool := (.node gPool2p35_pool35Part0006
    gPool2p35_pool35Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0015 : BasePool := (.leaf ⟨((-3689, -3200, 3248), (4352,
    -1225, 3736), (-1360, 4760, 3145)), 2, 2, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0016 : BasePool := (.leaf ⟨((4249, -1700, 3668), (3932,
    2975, -3176), (-940, 4760, 3295)), 2, 3, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0017 : BasePool := (.node gPool2p35_pool35Part0015
    gPool2p35_pool35Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0018 : BasePool := (.leaf ⟨((5479, 700, -1972), (-1372,
    5375, -1904), (1580, 2240, 5185)), 2, 3, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0019 : BasePool := (.leaf ⟨((5609,
    80, -1712), (1712, -535, 5584), (-80, -5840, -535)), 2, 3, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0020 : BasePool := (.node gPool2p35_pool35Part0018
    gPool2p35_pool35Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0021 : BasePool := (.node gPool2p35_pool35Part0017
    gPool2p35_pool35Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0022 : BasePool := (.leaf ⟨((4769, 3020, -1592), (-1292,
    -935, -5644), (-3160, 4940, -95)), 2, 3, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0023 : BasePool := (.leaf ⟨((-5017, -700, 2956), (2140,
    -4865, 2480), (2156, 3200, 4417)), 2, 3, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0024 : BasePool := (.node gPool2p35_pool35Part0022
    gPool2p35_pool35Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0025 : BasePool := (.leaf ⟨((-3239, -4340, 2252), (3052,
    -3905, -3136), (3820, -560, 4415)), 2, 3, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0026 : BasePool := (.leaf ⟨((5527, -320, -1936), (-1600,
    2615, -5000), (1136, 5240, 2377)), 2, 3, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0027 : BasePool := (.node gPool2p35_pool35Part0025
    gPool2p35_pool35Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0028 : BasePool := (.node gPool2p35_pool35Part0024
    gPool2p35_pool35Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0029 : BasePool := (.node gPool2p35_pool35Part0021
    gPool2p35_pool35Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0030 : BasePool := (.node gPool2p35_pool35Part0014
    gPool2p35_pool35Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0031 : BasePool := (.leaf ⟨((1759, 280, 5588), (4088,
    3935,
    -1484), (-3820, 4340, 985)), 2,
    3, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0032 : BasePool := (.leaf ⟨((5815, -560, -520), (656,
    5705,
    1192), (392, -1240, 5719)), 2, 3, 12,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0033 : BasePool := (.node gPool2p35_pool35Part0031
    gPool2p35_pool35Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0034 : BasePool := (.leaf ⟨((4825, 2740, -1900), (-2516,
    5185, 1088), (2188, -80, 5441)), 2, 3, 13,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0035 : BasePool := (.leaf ⟨((2777, -3460, -3836), (-4900,
    -385, -3200), (1636, 4720, -3073)), 2, 3, 15,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0036 : BasePool := (.node gPool2p35_pool35Part0034
    gPool2p35_pool35Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0037 : BasePool := (.node gPool2p35_pool35Part0033
    gPool2p35_pool35Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0038 : BasePool := (.leaf ⟨((-5273, -140, 2564), (-2380,
    2465, -4760), (-964, -5320, -2273)),
    2, 3, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0039 : BasePool := (.leaf ⟨((-3425, 760, 4700), (2776,
    -4385, 2732), (3868, 3820, 2201)), 2, 3,
    16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0040 : BasePool := (.node gPool2p35_pool35Part0038
    gPool2p35_pool35Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0041 : BasePool := (.leaf ⟨((-5449, -760, 2032), (2168,
    -1705, 5176), (-80, 5560, 1865)), 2, 3,
    16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0042 : BasePool := (.leaf ⟨((4609, 2788, -2320), (-3460,
    4505, -1460), (1088, 2516, 5185)), 2, 4, 2,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0043 : BasePool := (.node gPool2p35_pool35Part0041
    gPool2p35_pool35Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0044 : BasePool := (.node gPool2p35_pool35Part0040
    gPool2p35_pool35Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0045 : BasePool := (.node gPool2p35_pool35Part0037
    gPool2p35_pool35Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0046 : BasePool := (.leaf ⟨((-1255, 3740, -4340), (5308,
    2431, 560), (2156, -3808,
    -3905)), 2, 4, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0047 : BasePool := (.leaf ⟨((-1129, 5072, -2720), (5680,
    535, -1360), (-928, -2896,
    -5015)), 2, 4, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0048 : BasePool := (.node gPool2p35_pool35Part0046
    gPool2p35_pool35Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0049 : BasePool := (.leaf ⟨((-3839, 352, -4420), (-4400,
    -1025, 3740), (-548, 5764,
    935)), 2, 4, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0050 : BasePool := (.leaf ⟨((-2273, -536, -5380), (-2936,
    5023, 740), (4540, 2980, -2215)),
    2, 4, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0051 : BasePool := (.node gPool2p35_pool35Part0049
    gPool2p35_pool35Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0052 : BasePool := (.node gPool2p35_pool35Part0048
    gPool2p35_pool35Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0053 : BasePool := (.leaf ⟨((415, 1480, 5660), (4792,
    3169,
    -1180), (-3356, 4708,
    -985)), 2, 4, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0054 : BasePool := (.leaf ⟨((-1705, 2840, 4840), (-3992,
    -4169, 1040), (3944, -2992,
    3145)), 2, 4, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0055 : BasePool := (.node gPool2p35_pool35Part0053
    gPool2p35_pool35Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0056 : BasePool := (.leaf ⟨((-1753, -1396, -5420),
    (-5204,
    2497, 1040), (2060,
    5120, -1985)), 2, 4, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0057 : BasePool := (.leaf ⟨((1319, 3308, 4660), (-1580,
    -4385, 3560), (5492, -2056,
    -95)), 2, 4, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0058 : BasePool := (.node gPool2p35_pool35Part0056
    gPool2p35_pool35Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0059 : BasePool := (.node gPool2p35_pool35Part0055
    gPool2p35_pool35Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0060 : BasePool := (.node gPool2p35_pool35Part0052
    gPool2p35_pool35Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0061 : BasePool := (.node gPool2p35_pool35Part0045
    gPool2p35_pool35Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0062 : BasePool := (.node gPool2p35_pool35Part0030
    gPool2p35_pool35Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0063 : BasePool := (.leaf ⟨((2719, 4708, -2200),
    (220, -2585, -5260), (-5192, 2356, -1375)), 2, 4, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0064 : BasePool := (.leaf ⟨((-457, -2824, -5120),
    (-5624, -1193, 1160), (-1600, 5000, -2615)), 2, 4, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0065 : BasePool := (.node gPool2p35_pool35Part0063
    gPool2p35_pool35Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0066 : BasePool := (.leaf ⟨((-4825, -1900,
    2740), (-3028, 479, -5000), (1396, -5528, -1375)), 2, 4, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0067 : BasePool := (.leaf ⟨((2111, 752, -5420),
    (2720, -5185, 340), (-4748, -2636, -2215)), 2, 4, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0068 : BasePool := (.node gPool2p35_pool35Part0066
    gPool2p35_pool35Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0069 : BasePool := (.node gPool2p35_pool35Part0065
    gPool2p35_pool35Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0070 : BasePool := (.leaf ⟨((-5287,
    -1684, 1900), (-2516, 4063, -3400), (-340, -3880, -4385)), 2, 4, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0071 : BasePool := (.leaf ⟨((-2585,
    2860, -4420), (-2860, -4897, -1496), (-4420, 1496, 3553)), 2, 5, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0072 : BasePool := (.node gPool2p35_pool35Part0070
    gPool2p35_pool35Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0073 : BasePool := (.leaf ⟨((3785, 4352, -1064), (4480,
    -3689, 848), (-40, -1360, -5705)), 2, 5, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0074 : BasePool := (.leaf ⟨((-2585,
    -1508, -5044), (4420, 2431, -2992), (2860, -5120, 65)), 2, 5, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0075 : BasePool := (.node gPool2p35_pool35Part0073
    gPool2p35_pool35Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0076 : BasePool := (.node gPool2p35_pool35Part0072
    gPool2p35_pool35Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0077 : BasePool := (.node gPool2p35_pool35Part0069
    gPool2p35_pool35Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0078 : BasePool := (.leaf ⟨((1535, 1760, 5380), (80,
    5567,
    -1844), (-5660, 556, 1433)), 2, 5, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0079 : BasePool := (.leaf ⟨((-1865, 5176, -2032), (-5560,
    -1705, 760), (80, 2168, 5449)), 2, 5, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0080 : BasePool := (.node gPool2p35_pool35Part0078
    gPool2p35_pool35Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0081 : BasePool := (.leaf ⟨((-5185, -2380, 1360), (-980,
    4327, 3836), (-2560, 3164, -4223)), 2, 5, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0082 : BasePool := (.leaf ⟨((-1535, -5360, 1820), (4480,
    -2303, -3004), (3460, 604, 4697)), 2, 5, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0083 : BasePool := (.node gPool2p35_pool35Part0081
    gPool2p35_pool35Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0084 : BasePool := (.node gPool2p35_pool35Part0080
    gPool2p35_pool35Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0085 : BasePool := (.leaf ⟨((-935, -5780, -340), (3020,
    -193, -5024), (4940, -976, 3007)), 2, 5, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0086 : BasePool := (.leaf ⟨((1375, 1396, 5528), (2740,
    4825,
    -1900), (-5000, 3028, 479)), 2, 5, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0087 : BasePool := (.node gPool2p35_pool35Part0085
    gPool2p35_pool35Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0088 : BasePool := (.leaf ⟨((95, -2056, -5492), (-3560,
    -4385, 1580), (-4660, 3308, -1319)), 2, 6, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0089 : BasePool := (.leaf ⟨((3175, 388, 4916), (4100,
    3041,
    -2888), (-2740, 5000, 1375)), 2, 6, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0090 : BasePool := (.node gPool2p35_pool35Part0088
    gPool2p35_pool35Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0091 : BasePool := (.node gPool2p35_pool35Part0087
    gPool2p35_pool35Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0092 : BasePool := (.node gPool2p35_pool35Part0084
    gPool2p35_pool35Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0093 : BasePool := (.node gPool2p35_pool35Part0077
    gPool2p35_pool35Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0094 : BasePool := (.leaf ⟨((1825, 3052, 4664), (2900,
    -4711, 1948), (4760, 1700, -2975)), 2, 6, 9,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0095 : BasePool := (.leaf ⟨((3935, 4088, -1484), (280,
    1759,
    5588), (4340, -3820, 985)), 2, 6, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0096 : BasePool := (.node gPool2p35_pool35Part0094
    gPool2p35_pool35Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0097 : BasePool := (.leaf ⟨((-5185, -1360, 2380), (2560,
    -4223, 3164), (980, 3836, 4327)), 2, 6, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0098 : BasePool := (.leaf ⟨((-4505, -908, 3644), (340,
    5569,
    1808), (-3740, 1600, -4225)), 2, 6, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0099 : BasePool := (.node gPool2p35_pool35Part0097
    gPool2p35_pool35Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0100 : BasePool := (.node gPool2p35_pool35Part0096
    gPool2p35_pool35Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0101 : BasePool := (.leaf ⟨((-3455, -4540, 1360), (-4708,
    3481, -340), (-544, -1292, -5695)), 3, 1,
    1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0102 : BasePool := (.leaf ⟨((2905, -3460, -3740), (1148,
    4639, -3400), (4964, 952, 2975)), 3, 1, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0103 : BasePool := (.node gPool2p35_pool35Part0101
    gPool2p35_pool35Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0104 : BasePool := (.leaf ⟨((-5705, -40, 1360), (1112,
    3241,
    4760), (-784, 4888, -3145)), 3, 1, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0105 : BasePool := (.leaf ⟨((2975, -1700, 4760), (1948,
    -4711, -2900), (4664, 3052, -1825)), 3, 1, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0106 : BasePool := (.node gPool2p35_pool35Part0104
    gPool2p35_pool35Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0107 : BasePool := (.node gPool2p35_pool35Part0103
    gPool2p35_pool35Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0108 : BasePool := (.node gPool2p35_pool35Part0100
    gPool2p35_pool35Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0109 : BasePool := (.leaf ⟨((-2585, 1820, -4940), (5252,
    511, -2560), (-364, -5552, -1855)),
    3, 1, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0110 : BasePool := (.leaf ⟨((473, 5164, -2740), (5836,
    -577,
    -80), (-340, -2720, -5185)), 3, 1, 15,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0111 : BasePool := (.node gPool2p35_pool35Part0109
    gPool2p35_pool35Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0112 : BasePool := (.leaf ⟨((3713, 4384, -1180), (16,
    -1537,
    -5660), (-4540, 3580, -985)), 3, 1, 16,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0113 : BasePool := (.leaf ⟨((-1921, -1328, -5380), (2720,
    4735, -2140), (4828, -3196, -935)), 3, 1, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0114 : BasePool := (.node gPool2p35_pool35Part0112
    gPool2p35_pool35Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0115 : BasePool := (.node gPool2p35_pool35Part0111
    gPool2p35_pool35Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0116 : BasePool := (.leaf ⟨((2791, -4660, 2212), (5012,
    1855, -2416), (1220, 3040, 4865)), 3, 3, 7,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0117 : BasePool := (.leaf ⟨((-2657, 740, 5176), (-220,
    5785,
    -940), (-5224, -620, -2593)), 3, 3, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0118 : BasePool := (.node gPool2p35_pool35Part0116
    gPool2p35_pool35Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0119 : BasePool := (.leaf ⟨((479, 1900, 5528), (3028,
    -4825,
    1396), (5000, 2740, -1375)), 3, 3, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0120 : BasePool := (.leaf ⟨((2201, 3820, -3868), (-2732,
    4385, 2776), (4700, 760, 3425)), 3, 3, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0121 : BasePool := (.node gPool2p35_pool35Part0119
    gPool2p35_pool35Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0122 : BasePool := (.node gPool2p35_pool35Part0118
    gPool2p35_pool35Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0123 : BasePool := (.node gPool2p35_pool35Part0115
    gPool2p35_pool35Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0124 : BasePool := (.node gPool2p35_pool35Part0108
    gPool2p35_pool35Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0125 : BasePool := (.node gPool2p35_pool35Part0093
    gPool2p35_pool35Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0126 : BasePool := (.node gPool2p35_pool35Part0062
    gPool2p35_pool35Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0127 : BasePool := (.leaf ⟨((1705, -760, 5560), (5576,
    -425,
    -1768),
    (632, 5800, 599)), 3, 3, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0128 : BasePool := (.leaf ⟨((2903, 40, 5096), (-3880,
    -3785,
    2240), (3304,
    -4480, -1847)), 3, 3, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0129 : BasePool := (.node gPool2p35_pool35Part0127
    gPool2p35_pool35Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0130 : BasePool := (.leaf ⟨((3239, 3820, -3052), (2252,
    -4415, -3136),
    (-4340, 560, -3905)), 3, 3, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0131 : BasePool := (.leaf ⟨((1975, -2800, -4760), (-2128,
    4279, -3400),
    (5096, 2872, 425)), 3, 4, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0132 : BasePool := (.node gPool2p35_pool35Part0130
    gPool2p35_pool35Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0133 : BasePool := (.node gPool2p35_pool35Part0129
    gPool2p35_pool35Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0134 : BasePool := (.leaf ⟨((-2719, -3608, 3740), (4840,
    -3295,
    340), (1892, 3244, 4505)), 3, 4, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0135 : BasePool := (.leaf ⟨((5479, -1372, -1580), (700,
    5375, -2240),
    (1972, 1904, 5185)), 3, 4, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0136 : BasePool := (.node gPool2p35_pool35Part0134
    gPool2p35_pool35Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0137 : BasePool := (.leaf ⟨((-415, -1880, 5540), (-5848,
    289, -340),
    (-164, -5548, -1895)), 3, 4, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0138 : BasePool := (.leaf ⟨((-5407, 1276, 1880), (-1724,
    857, -5540),
    (-1480, -5660, -415)), 3, 4, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0139 : BasePool := (.node gPool2p35_pool35Part0137
    gPool2p35_pool35Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0140 : BasePool := (.node gPool2p35_pool35Part0136
    gPool2p35_pool35Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0141 : BasePool := (.node gPool2p35_pool35Part0133
    gPool2p35_pool35Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0142 : BasePool := (.leaf ⟨((3553, 1496, 4420),
    (1496, 4897, -2860), (-4420, 2860, 2585)), 3, 4, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0143 : BasePool := (.leaf ⟨((-1207, -824, -5680), (5576,
    1207, -1360), (1360, -5680, 535)), 3, 4, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0144 : BasePool := (.node gPool2p35_pool35Part0142
    gPool2p35_pool35Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0145 : BasePool := (.leaf ⟨((-5065, -1160, 2720),
    (1160, 4183, 3944), (-2720, 3944, -3383)), 3, 5, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0146 : BasePool := (.leaf ⟨((2975, -1496, -4828), (-1240,
    5215, -2380), (4900, 2228, 2329)), 3, 5, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0147 : BasePool := (.node gPool2p35_pool35Part0145
    gPool2p35_pool35Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0148 : BasePool := (.node gPool2p35_pool35Part0144
    gPool2p35_pool35Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0149 : BasePool := (.leaf ⟨((3895, 536, -4352),
    (-3560, 3785, -2720), (2560, 4448, 2839)), 3, 5, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0150 : BasePool := (.leaf ⟨((-4225, -3644, 1808), (3740,
    -4505, -340), (1600, 908, 5569)), 3, 5, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0151 : BasePool := (.node gPool2p35_pool35Part0149
    gPool2p35_pool35Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0152 : BasePool := (.leaf ⟨((5665, -616, -1388), (-1160,
    -5215, -2420), (-980, 2612, -5159)), 3, 5, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0153 : BasePool := (.leaf ⟨((-5695, 544, 1292), (1040,
    -1985,
    5420), (940, 5492, 1831)), 3, 5, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0154 : BasePool := (.node gPool2p35_pool35Part0152
    gPool2p35_pool35Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0155 : BasePool := (.node gPool2p35_pool35Part0151
    gPool2p35_pool35Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0156 : BasePool := (.node gPool2p35_pool35Part0148
    gPool2p35_pool35Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0157 : BasePool := (.node gPool2p35_pool35Part0141
    gPool2p35_pool35Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0158 : BasePool := (.leaf ⟨((3145, 4496,
    -2072), (1360, -3145, -4760), (-4760, 2072, -2729)), 3, 5, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0159 : BasePool := (.leaf ⟨((935, 3796,
    -4372), (-340, -4385, -3880), (-5780, 872, -479)), 3, 5, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0160 : BasePool := (.node gPool2p35_pool35Part0158
    gPool2p35_pool35Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0161 : BasePool := (.leaf ⟨((-2975,
    2408, 4444), (-3400, -4769, 308), (3740, -2420, 3815)), 3, 5, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0162 : BasePool := (.leaf ⟨((935, -2420,
    -5260), (5780, 703, 704), (340, -5296, 2497)), 3, 5, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0163 : BasePool := (.node gPool2p35_pool35Part0161
    gPool2p35_pool35Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0164 : BasePool := (.node gPool2p35_pool35Part0160
    gPool2p35_pool35Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0165 : BasePool := (.leaf ⟨((2615,
    -4352, 2936), (5120, 2839, -352), (-1160, 2720, 5065)), 3, 6, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0166 : BasePool := (.leaf ⟨((-2975, -952,
    -4964), (5000, 289, -3052), (740, -5780, 665)), 3, 6, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0167 : BasePool := (.node gPool2p35_pool35Part0165
    gPool2p35_pool35Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0168 : BasePool := (.leaf ⟨((-425, -136,
    5848), (5240, -2615, 320), (2600, 5248, 311)), 3, 6, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0169 : BasePool := (.leaf ⟨((1825, -5176, 2068),
    (5240, 2335, 1220), (-1900, 1468, 5351)), 3, 6, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0170 : BasePool := (.node gPool2p35_pool35Part0168
    gPool2p35_pool35Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0171 : BasePool := (.node gPool2p35_pool35Part0167
    gPool2p35_pool35Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0172 : BasePool := (.node gPool2p35_pool35Part0164
    gPool2p35_pool35Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0173 : BasePool := (.leaf ⟨((-4505, -3748, -236), (-3740,
    4511, -248), (340, -40, -5855)), 3, 6, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0174 : BasePool := (.leaf ⟨((2905,
    -3460, 3740), (1148, 4639, 3400), (-4964, -952, 2975)), 4, 1, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0175 : BasePool := (.node gPool2p35_pool35Part0173
    gPool2p35_pool35Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0176 : BasePool := (.leaf ⟨((-5567,
    -556, 1760), (1844, -1433, 5380), (-80, 5660, 1535)), 4, 1, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0177 : BasePool := (.leaf ⟨((-5185, -980,
    2560), (1972, 2471, 4940), (-1904, 5228, -1855)), 4, 1, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0178 : BasePool := (.node gPool2p35_pool35Part0176
    gPool2p35_pool35Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0179 : BasePool := (.node gPool2p35_pool35Part0175
    gPool2p35_pool35Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0180 : BasePool := (.leaf ⟨((-3647, -4180, 1904), (2420,
    -3815, -3740), (3904, -1540, 4097)), 4, 2, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0181 : BasePool := (.leaf ⟨((2137, -2380, 4916), (-4340,
    2465, 3080), (-3316, -4760, -863)), 4, 2, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0182 : BasePool := (.node gPool2p35_pool35Part0180
    gPool2p35_pool35Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0183 : BasePool := (.leaf ⟨((-3895, 2560, -3560), (704,
    5065, 2872), (4328, 1480, -3671)), 4, 2, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0184 : BasePool := (.leaf ⟨((4951,
    -1720, -2632), (-632, 4265, -3976), (3080, 3640, 3415)), 4, 2, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0185 : BasePool := (.node gPool2p35_pool35Part0183
    gPool2p35_pool35Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0186 : BasePool := (.node gPool2p35_pool35Part0182
    gPool2p35_pool35Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0187 : BasePool := (.node gPool2p35_pool35Part0179
    gPool2p35_pool35Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0188 : BasePool := (.node gPool2p35_pool35Part0172
    gPool2p35_pool35Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0189 : BasePool := (.node gPool2p35_pool35Part0157
    gPool2p35_pool35Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0190 : BasePool := (.leaf ⟨((-3937, -2600, 3484), (-520,
    -4385, -3860), (4316, -2900,
    2713)), 4, 2, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0191 : BasePool := (.leaf ⟨((-1753, -2060, -5204), (5420,
    -1985, -1040), (-1396, -5120,
    2497)), 4, 2, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0192 : BasePool := (.node gPool2p35_pool35Part0190
    gPool2p35_pool35Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0193 : BasePool := (.leaf ⟨((-4511, -40, -3748), (-248,
    5855, 236), (3740, 340,
    -4505)), 4, 2, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0194 : BasePool := (.leaf ⟨((-3127, 1480, -4736), (-1480,
    5065, 2560), (4736, 2560,
    -2327)), 4, 2, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0195 : BasePool := (.node gPool2p35_pool35Part0193
    gPool2p35_pool35Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0196 : BasePool := (.node gPool2p35_pool35Part0192
    gPool2p35_pool35Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0197 : BasePool := (.leaf ⟨((-311, 2600, -5248), (5848,
    425,
    -136), (320,
    -5240, -2615)), 4, 2, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0198 : BasePool := (.leaf ⟨((-1025, 3740, 4400), (-5764,
    -935, -548), (352, -4420,
    3839)), 4, 3, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0199 : BasePool := (.node gPool2p35_pool35Part0197
    gPool2p35_pool35Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0200 : BasePool := (.leaf ⟨((1631, -4340, 3592), (4492,
    -1255, -3556), (3400, 3740,
    2975)), 4, 3, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0201 : BasePool := (.leaf ⟨((-4993, -1760, 2524), (80,
    4735,
    3460), (-3076, 2980, -4007)),
    4, 3, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0202 : BasePool := (.node gPool2p35_pool35Part0200
    gPool2p35_pool35Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0203 : BasePool := (.node gPool2p35_pool35Part0199
    gPool2p35_pool35Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0204 : BasePool := (.node gPool2p35_pool35Part0196
    gPool2p35_pool35Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0205 : BasePool := (.leaf ⟨((-5159, 980, 2612), (1388,
    5665,
    616), (-2420,
    1160, -5215)), 4, 3, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0206 : BasePool := (.leaf ⟨((-4033, -980, 4144), (140,
    -5735, -1220), (4256, -740,
    3967)), 4, 3, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0207 : BasePool := (.node gPool2p35_pool35Part0205
    gPool2p35_pool35Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0208 : BasePool := (.leaf ⟨((665, 4060, 4180), (-4604,
    2945,
    -2128), (-3572,
    -3040, 3521)), 4, 3, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0209 : BasePool := (.leaf ⟨((-4553, 2504, 2720), (2104,
    5303, -1360), (-3040, -80,
    -5015)), 4, 4, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0210 : BasePool := (.node gPool2p35_pool35Part0208
    gPool2p35_pool35Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0211 : BasePool := (.node gPool2p35_pool35Part0207
    gPool2p35_pool35Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0212 : BasePool := (.leaf ⟨((3127, -136, -4960), (2936,
    4777, 1720),
    (4000, -3400, 2615)), 4, 4, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0213 : BasePool := (.leaf ⟨((-73, -536, -5840), (5864,
    73,
    -80), (80, -5840,
    535)), 4, 4, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0214 : BasePool := (.node gPool2p35_pool35Part0212
    gPool2p35_pool35Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0215 : BasePool := (.leaf ⟨((2975, 3400, -3740), (-2408,
    4769, 2420), (4444, 308,
    3815)), 4, 4, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0216 : BasePool := (.leaf ⟨((4903, -2404, -2140), (-3196,
    -4097, -2720), (-380, 3440,
    -4735)), 4, 4, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0217 : BasePool := (.node gPool2p35_pool35Part0215
    gPool2p35_pool35Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0218 : BasePool := (.node gPool2p35_pool35Part0214
    gPool2p35_pool35Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0219 : BasePool := (.node gPool2p35_pool35Part0211
    gPool2p35_pool35Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0220 : BasePool := (.node gPool2p35_pool35Part0204
    gPool2p35_pool35Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0221 : BasePool := (.leaf ⟨((5023, 536, -2980), (2936,
    -2273, 4540), (-740, -5380, -2215)), 4, 4, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0222 : BasePool := (.leaf ⟨((511, 5252, -2560), (1820,
    -2585,
    -4940), (-5552, -364, -1855)), 4, 4, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0223 : BasePool := (.node gPool2p35_pool35Part0221
    gPool2p35_pool35Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0224 : BasePool := (.leaf ⟨((-193, -3476, 4720), (3124,
    -4057, -2860), (4960, 2420, 1985)), 4, 4, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0225 : BasePool := (.leaf ⟨((833, 1456, 5620), (-544,
    -5633,
    1540), (5780, -740, -665)), 4, 4, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0226 : BasePool := (.node gPool2p35_pool35Part0224
    gPool2p35_pool35Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0227 : BasePool := (.node gPool2p35_pool35Part0223
    gPool2p35_pool35Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0228 : BasePool := (.leaf ⟨((2839, -352, 5120), (-2720,
    -5065, 1160), (4352, -2936, -2615)), 4, 4, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0229 : BasePool := (.leaf ⟨((1375, -808, -5644), (2200,
    -5281, 1292), (-5260, -2420, -935)), 4, 5, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0230 : BasePool := (.node gPool2p35_pool35Part0228
    gPool2p35_pool35Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0231 : BasePool := (.leaf ⟨((-2585, -5044, 1508),
    (2860, 65, 5120), (-4420, 2992, 2431)), 4, 5, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0232 : BasePool := (.leaf ⟨((-4415, -532, 3824), (-2380,
    -4199, -3332), (3040, -4060, 2945)), 4, 5, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0233 : BasePool := (.node gPool2p35_pool35Part0231
    gPool2p35_pool35Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0234 : BasePool := (.node gPool2p35_pool35Part0230
    gPool2p35_pool35Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0235 : BasePool := (.node gPool2p35_pool35Part0227
    gPool2p35_pool35Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0236 : BasePool := (.leaf ⟨((535,
    5360, -2320), (2320, 1943, 5024), (5360, -1376, -1943)), 4, 5, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0237 : BasePool := (.leaf ⟨((985, 140,
    5780), (-3820, 4417, 544), (-4340, -3856, 833)), 4, 6, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0238 : BasePool := (.node gPool2p35_pool35Part0236
    gPool2p35_pool35Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0239 : BasePool := (.leaf ⟨((-65, 5360,
    -2380), (-2240, 2177, 4964), (5420, 964, 2023)), 4, 6, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0240 : BasePool := (.leaf ⟨((1985, 544, -5492),
    (1040, 5695, 940), (5420, -1292, 1831)), 4, 6, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0241 : BasePool := (.node gPool2p35_pool35Part0239
    gPool2p35_pool35Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0242 : BasePool := (.node gPool2p35_pool35Part0238
    gPool2p35_pool35Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0243 : BasePool := (.leaf ⟨((-65, -2992,
    -5044), (5120, 2431, -1508), (2860, -4420, 2585)), 4, 6, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0244 : BasePool := (.leaf ⟨((5665, -340, -1480),
    (340, -5287, 2516), (-1480, -2516, -5087)), 4, 6, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0245 : BasePool := (.node gPool2p35_pool35Part0243
    gPool2p35_pool35Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0246 : BasePool := (.leaf ⟨((-3785, -2656,
    3608), (1760, -5225, -2000), (4120, -208, 4169)), 4, 6, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0247 : BasePool := (.leaf ⟨((-5185, -1904, 1972),
    (2240, -5375, 700), (1580, 1372, 5479)), 4, 6, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0248 : BasePool := (.node gPool2p35_pool35Part0246
    gPool2p35_pool35Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0249 : BasePool := (.node gPool2p35_pool35Part0245
    gPool2p35_pool35Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0250 : BasePool := (.node gPool2p35_pool35Part0242
    gPool2p35_pool35Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0251 : BasePool := (.node gPool2p35_pool35Part0235
    gPool2p35_pool35Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0252 : BasePool := (.node gPool2p35_pool35Part0220
    gPool2p35_pool35Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0253 : BasePool := (.node gPool2p35_pool35Part0189
    gPool2p35_pool35Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0254 : BasePool := (.node gPool2p35_pool35Part0126
    gPool2p35_pool35Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0255 : BasePool := (.leaf ⟨((-4375, -128, 3904), (-3200,
    3479, -3472), (-2240, -4720,
    -2665)), 4, 6, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0256 : BasePool := (.leaf ⟨((3295, -2632, 4076), (-4760,
    -799, 3332), (-940, -5180,
    -2585)), 4, 6, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0257 : BasePool := (.node gPool2p35_pool35Part0255
    gPool2p35_pool35Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0258 : BasePool := (.leaf ⟨((-2465, -2380, -4760), (2380,
    -5185, 1360), (-4760,
    -1360, 3145)), 3, 0, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0259 : BasePool := (.leaf ⟨((-4063, 3400, -2516), (4216,
    2975, -2788), (-340, -3740,
    -4505)), 4, 3, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0260 : BasePool := (.node gPool2p35_pool35Part0258
    gPool2p35_pool35Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0261 : BasePool := (.node gPool2p35_pool35Part0257
    gPool2p35_pool35Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0262 : BasePool := (.leaf ⟨((-3427, 1886, 4370), (3910,
    -1955, 3910),
    (2714, 5198, -115)), 1, 4, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0263 : BasePool := (.leaf ⟨((-5735, -980, 740), (-1060,
    5735, -620), (-620,
    -740, -5785)), 2, 0, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0264 : BasePool := (.node gPool2p35_pool35Part0262
    gPool2p35_pool35Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0265 : BasePool := (.leaf ⟨((3843, 1926, 3990), (4410,
    -1155, -3690),
    (-426, 5418, -2205)), 0, 4, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0266 : BasePool := (.leaf ⟨((4515, -2574, -2718), (3330,
    4707, 1074), (1710,
    -2370, 5085)), 0, 6, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0267 : BasePool := (.node gPool2p35_pool35Part0265
    gPool2p35_pool35Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0268 : BasePool := (.node gPool2p35_pool35Part0264
    gPool2p35_pool35Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0269 : BasePool := (.node gPool2p35_pool35Part0261
    gPool2p35_pool35Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0270 : BasePool := (.leaf ⟨((-3415, 280, 4760), (-3640,
    -3935, -2380), (3080, -4340, 2465)), 3, 0, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0271 : BasePool := (.leaf ⟨((2585, -4340, 2980), (-3580,
    985,
    4540), (-3860, -3820, -2215)), 4, 0, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0272 : BasePool := (.node gPool2p35_pool35Part0270
    gPool2p35_pool35Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0273 : BasePool := (.leaf ⟨((-45, -1710, 5610), (-5742,
    1155, 306), (-1194, -5490, -1683)), 0, 3, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0274 : BasePool := (.leaf ⟨((-4077, 3330, 2586), (-4014,
    -1965,
    -3798), (-1290, -4410, 3645)), 0, 3, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0275 : BasePool := (.node gPool2p35_pool35Part0273
    gPool2p35_pool35Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0276 : BasePool := (.node gPool2p35_pool35Part0272
    gPool2p35_pool35Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0277 : BasePool := (.leaf ⟨((-4947, 2646, 1710),
    (1530, -765, 5610), (2754, 5178, -45)), 0, 4, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0278 : BasePool := (.leaf ⟨((535, 4720, -3440), (-5840,
    385, -380), (-80, 3460, 4735)), 1, 0, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0279 : BasePool := (.node gPool2p35_pool35Part0277
    gPool2p35_pool35Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0280 : BasePool := (.leaf ⟨((935, -3020, 4940), (-3740,
    -4135, -1820), (4420, -2860, -2585)), 3, 0, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0281 : BasePool := (.leaf ⟨((2975, -740, -5000), (3740,
    4225,
    1600), (3400, -4000, 2615)), 4, 0, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0282 : BasePool := (.node gPool2p35_pool35Part0280
    gPool2p35_pool35Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0283 : BasePool := (.node gPool2p35_pool35Part0279
    gPool2p35_pool35Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0284 : BasePool := (.node gPool2p35_pool35Part0276
    gPool2p35_pool35Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0285 : BasePool := (.node gPool2p35_pool35Part0269
    gPool2p35_pool35Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0286 : BasePool := (.leaf ⟨((-3213,
    4590, 1734), (4734, 2355, 2538), (1290, 2790, -4995)), 0, 3, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0287 : BasePool := (.leaf ⟨((-2019, 3042,
    4590), (-1458, 4419, -3570), (-5310, -2370, -765)), 0, 4, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0288 : BasePool := (.node gPool2p35_pool35Part0286
    gPool2p35_pool35Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0289 : BasePool := (.leaf ⟨((-765,
    4434, 3762), (3570, -2637, 3834), (4590, 2790, -2355)), 0, 5, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0290 : BasePool := (.leaf ⟨((-2835, -3570,
    -3690), (-210, -4131, 4158), (-5130, 2142, 1869)), 0, 6, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0291 : BasePool := (.node gPool2p35_pool35Part0289
    gPool2p35_pool35Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0292 : BasePool := (.node gPool2p35_pool35Part0288
    gPool2p35_pool35Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0293 : BasePool := (.leaf ⟨((2835, 810, 5070), (-4230,
    3651,
    1782), (-2910, -4518, 2349)), 0, 6, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0294 : BasePool := (.leaf ⟨((737,
    -4420, -3784), (5380, -935, 2140), (-2216, -3740, 3937)), 1, 2, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0295 : BasePool := (.node gPool2p35_pool35Part0293
    gPool2p35_pool35Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0296 : BasePool := (.leaf ⟨((-1847, 4480, 3304), (2240,
    3785, -3880), (-5096, 40, -2903)), 1, 2, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0297 : BasePool := (.leaf ⟨((-2431, 3740, -3808), (2492,
    -2905, -4444), (-4720, -3460, -385)), 1, 2, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0298 : BasePool := (.node gPool2p35_pool35Part0296
    gPool2p35_pool35Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0299 : BasePool := (.node gPool2p35_pool35Part0295
    gPool2p35_pool35Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0300 : BasePool := (.node gPool2p35_pool35Part0292
    gPool2p35_pool35Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0301 : BasePool := (.leaf ⟨((3127, 4000, -2936), (4960,
    -2615, 1720), (-136, -3400, -4777)), 1, 3,
    5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0302 : BasePool := (.leaf ⟨((1375, 2740, -5000), (4916,
    -3175, -388), (-2888, -4100, -3041)), 1, 3, 15,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0303 : BasePool := (.node gPool2p35_pool35Part0301
    gPool2p35_pool35Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0304 : BasePool := (.leaf ⟨((-1129, 5072, 2720), (5680,
    535,
    1360), (928, 2896, -5015)), 1, 4, 4,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0305 : BasePool := (.leaf ⟨((-857, -1724, -5540), (1276,
    5407, -1880), (5660, -1480, -415)), 1, 4, 12,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0306 : BasePool := (.node gPool2p35_pool35Part0304
    gPool2p35_pool35Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0307 : BasePool := (.node gPool2p35_pool35Part0303
    gPool2p35_pool35Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0308 : BasePool := (.leaf ⟨((-1025, -1892, -5456),
    (-5500,
    -1369, 1508), (-1760, 5380,
    -1535)), 1, 5, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0309 : BasePool := (.leaf ⟨((-745, 2144, 5408), (-4960,
    2615, -1720), (-3040, -4792,
    1481)), 1, 6, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0310 : BasePool := (.node gPool2p35_pool35Part0308
    gPool2p35_pool35Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0311 : BasePool := (.leaf ⟨((3455, 2816, 3812), (-3440,
    4735, -380), (-3260, -2012,
    4441)), 1, 6, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0312 : BasePool := (.leaf ⟨((5375, -700, -2240), (2212,
    -359, 5420), (-784, -5812, -65)),
    2, 1, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0313 : BasePool := (.node gPool2p35_pool35Part0311
    gPool2p35_pool35Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0314 : BasePool := (.node gPool2p35_pool35Part0310
    gPool2p35_pool35Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0315 : BasePool := (.node gPool2p35_pool35Part0307
    gPool2p35_pool35Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0316 : BasePool := (.node gPool2p35_pool35Part0300
    gPool2p35_pool35Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0317 : BasePool := (.node gPool2p35_pool35Part0285
    gPool2p35_pool35Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0318 : BasePool := (.leaf ⟨((425, 2600, -5240), (-5848,
    311, -320), (136, 5248, 2615)), 2, 1, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0319 : BasePool := (.leaf ⟨((1727, 3860, -4064), (-5260,
    2585,
    220), (1936, 3580, 4223)), 2, 2, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0320 : BasePool := (.node gPool2p35_pool35Part0318
    gPool2p35_pool35Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0321 : BasePool := (.leaf ⟨((-1129, 560, 5728), (-1328,
    -5705,
    296), (5600, -1240, 1225)), 2, 2, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0322 : BasePool := (.leaf ⟨((-3175, 3260, 3700), (1636,
    -3455, 4448),
    (4652, 3440, 961)), 2, 2, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0323 : BasePool := (.node gPool2p35_pool35Part0321
    gPool2p35_pool35Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0324 : BasePool := (.node gPool2p35_pool35Part0320
    gPool2p35_pool35Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0325 : BasePool := (.leaf ⟨((-3329, -1220, -4672),
    (-4828,
    935, 3196), (80, 5660, -1535)), 2, 2, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0326 : BasePool := (.leaf ⟨((-4249, 3932, 940), (1700,
    2975,
    -4760), (-3668, -3176, -3295)), 2, 4, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0327 : BasePool := (.node gPool2p35_pool35Part0325
    gPool2p35_pool35Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0328 : BasePool := (.leaf ⟨((-833, 544, 5780), (3856,
    4417,
    140), (-4340, 3820, -985)), 2, 4, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0329 : BasePool := (.leaf ⟨((-415, 4580, 3640), (1820,
    -3367, 4444),
    (5560, 1444, -1183)), 2, 5, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0330 : BasePool := (.node gPool2p35_pool35Part0328
    gPool2p35_pool35Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0331 : BasePool := (.node gPool2p35_pool35Part0327
    gPool2p35_pool35Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0332 : BasePool := (.node gPool2p35_pool35Part0324
    gPool2p35_pool35Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0333 : BasePool := (.leaf ⟨((-2657, -5176, -740),
    (-5224, 2593, 620), (-220, 940, -5785)), 3, 1, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0334 : BasePool := (.leaf ⟨((1537, -4384, 3580), (-16,
    -3713, -4540), (5660, 1180, -985)), 3, 1, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0335 : BasePool := (.node gPool2p35_pool35Part0333
    gPool2p35_pool35Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0336 : BasePool := (.leaf ⟨((-3545, -3460, -3140),
    (-3068, -1249, 4840), (-3524, 4568, -1055)), 3, 1, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0337 : BasePool := (.leaf ⟨((991, -1480, -5588), (88,
    -5665, 1516), (-5780, -340, -935)), 3, 3, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0338 : BasePool := (.node gPool2p35_pool35Part0336
    gPool2p35_pool35Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0339 : BasePool := (.node gPool2p35_pool35Part0335
    gPool2p35_pool35Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0340 : BasePool := (.leaf ⟨((-4297, -2240,
    -3304), (-2240, -2665, 4720), (-3304, 4720, 1097)), 3, 3, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0341 : BasePool := (.leaf ⟨((-2465, 140, 5320),
    (5236, -985, 2452), (952, 5780, 289)), 3, 3, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0342 : BasePool := (.node gPool2p35_pool35Part0340
    gPool2p35_pool35Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0343 : BasePool := (.leaf ⟨((5023, 536, 2980),
    (2936, -2273, -4540), (740, 5380, -2215)), 3, 4, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0344 : BasePool := (.leaf ⟨((665, -3572, 4604), (4180,
    3521, 2128), (-4060, 3040, 2945)), 3, 5, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0345 : BasePool := (.node gPool2p35_pool35Part0343
    gPool2p35_pool35Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0346 : BasePool := (.node gPool2p35_pool35Part0342
    gPool2p35_pool35Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0347 : BasePool := (.node gPool2p35_pool35Part0339
    gPool2p35_pool35Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0348 : BasePool := (.node gPool2p35_pool35Part0332
    gPool2p35_pool35Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0349 : BasePool := (.leaf ⟨((4735, 1328, 3196), (2720,
    1921,
    -4828), (-2140, 5380, 935)), 3, 6, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0350 : BasePool := (.leaf ⟨((1921,
    3728, 4100), (2720, -4415, 2740), (4828, 1004, -3175)), 4, 1, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0351 : BasePool := (.node gPool2p35_pool35Part0349
    gPool2p35_pool35Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0352 : BasePool := (.leaf ⟨((-359,
    5420, -2212), (-5812, -65, 784), (700, 2240, 5375)), 4, 2, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0353 : BasePool := (.leaf ⟨((3937, -1060,
    -4216), (1180, 5735, -340), (4184, -620, 4063)), 4, 3, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0354 : BasePool := (.node gPool2p35_pool35Part0352
    gPool2p35_pool35Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0355 : BasePool := (.node gPool2p35_pool35Part0351
    gPool2p35_pool35Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0356 : BasePool := (.leaf ⟨((1759,
    -3820, 4088), (5588, 985, -1484), (280, 4340, 3935)), 4, 3, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0357 : BasePool := (.leaf ⟨((2215, 3860,
    -3820), (1844, -4415, -3392), (-5108, 80, -2881)), 4, 3, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0358 : BasePool := (.node gPool2p35_pool35Part0356
    gPool2p35_pool35Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0359 : BasePool := (.leaf ⟨((-599,
    -1768, -5560), (5800, 425, -760), (632, -5576, 1705)), 4, 4, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0360 : BasePool := (.leaf ⟨((-3455, -1360,
    -4540), (-4672, 1921, 2980), (796, 5372, -2215)), 4, 4, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0361 : BasePool := (.node gPool2p35_pool35Part0359
    gPool2p35_pool35Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0362 : BasePool := (.node gPool2p35_pool35Part0358
    gPool2p35_pool35Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0363 : BasePool := (.node gPool2p35_pool35Part0355
    gPool2p35_pool35Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0364 : BasePool := (.leaf ⟨((-5281, -1292, 2200), (-2420,
    935, -5260), (808, -5644, -1375)), 4, 4, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0365 : BasePool := (.leaf ⟨((-1057, 3976, 4180), (1976,
    -3743, 4060), (5420, 2140, -665)), 4, 4, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0366 : BasePool := (.node gPool2p35_pool35Part0364
    gPool2p35_pool35Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0367 : BasePool := (.leaf ⟨((833, -4844, -3200), (-5644,
    -1433, 700), (-1360, 2980, -4865)), 4, 4, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0368 : BasePool := (.leaf ⟨((-865, 3400, -4700), (3560,
    4063, 2284), (4580, -2516, -2663)), 4, 5, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0369 : BasePool := (.node gPool2p35_pool35Part0367
    gPool2p35_pool35Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0370 : BasePool := (.node gPool2p35_pool35Part0366
    gPool2p35_pool35Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0371 : BasePool := (.leaf ⟨((2615, -4352, -2936), (5120,
    2839, 352), (1160, -2720, 5065)), 4, 5, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0372 : BasePool := (.leaf ⟨((415, 164, -5848), (-5540,
    1895,
    -340), (1880, 5548, 289)), 4, 5, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0373 : BasePool := (.node gPool2p35_pool35Part0371
    gPool2p35_pool35Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0374 : BasePool := (.leaf ⟨((2585, 940, -5180), (4340,
    -3647, 1504), (-2980, -4496, -2303)), 4, 5, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0375 : BasePool := (.leaf ⟨((1375, 5528, -1396), (-5000,
    479, -3028), (-2740, 1900, 4825)), 4, 5, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0376 : BasePool := (.node gPool2p35_pool35Part0374
    gPool2p35_pool35Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0377 : BasePool := (.node gPool2p35_pool35Part0373
    gPool2p35_pool35Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0378 : BasePool := (.node gPool2p35_pool35Part0370
    gPool2p35_pool35Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0379 : BasePool := (.node gPool2p35_pool35Part0363
    gPool2p35_pool35Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0380 : BasePool := (.node gPool2p35_pool35Part0348
    gPool2p35_pool35Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0381 : BasePool := (.node gPool2p35_pool35Part0317
    gPool2p35_pool35Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0382 : BasePool := (.leaf ⟨((1865, -1480, 5360), (5560,
    415,
    -1820), (80,
    5660, 1535)), 1, 0, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0383 : BasePool := (.leaf ⟨((3315, -4590, -1530), (-3330,
    -819, -4758), (3510, 3558,
    -3069)), 0, 6, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0384 : BasePool := (.node gPool2p35_pool35Part0382
    gPool2p35_pool35Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0385 : BasePool := (.leaf ⟨((-1481, 1720, -5408), (4792,
    -2615, -2144), (-3040,
    -4960, -745)), 1, 2, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0386 : BasePool := (.leaf ⟨((5695, -884, -1088), (340,
    -3545, 4660), (-1360, -4588,
    -3391)), 1, 6, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0387 : BasePool := (.node gPool2p35_pool35Part0385
    gPool2p35_pool35Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0388 : BasePool := (.node gPool2p35_pool35Part0384
    gPool2p35_pool35Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0389 : BasePool := (.leaf ⟨((3895, -3040, 3160), (-1312,
    -4841, -3040),
    (4184, 1312, -3895)), 3, 1, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0390 : BasePool := (.leaf ⟨((4825, -3028, -1396), (-1900,
    -479, -5528),
    (2740, 5000, -1375)), 4, 6, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0391 : BasePool := (.node gPool2p35_pool35Part0389
    gPool2p35_pool35Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0392 : BasePool := (.leaf ⟨((1965, -630, -5490), (-5526,
    -243,
    -1950), (-18, 5826, -675)), 0, 1, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0393 : BasePool := (.leaf ⟨((-935, -340, -5780), (5380,
    -2215, -740),
    (-2140, -5420, 665)), 3, 0, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0394 : BasePool := (.node gPool2p35_pool35Part0392
    gPool2p35_pool35Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0395 : BasePool := (.node gPool2p35_pool35Part0391
    gPool2p35_pool35Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0396 : BasePool := (.node gPool2p35_pool35Part0388
    gPool2p35_pool35Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0397 : BasePool := (.leaf ⟨((-2397, 4590, -2754),
    (5346, 2205, -978), (270, -2910, -5085)), 0, 3, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0398 : BasePool := (.leaf ⟨((4007, -3076, -2980), (-2524,
    -4993, 1760), (-3460, 80, -4735)), 1, 4, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0399 : BasePool := (.node gPool2p35_pool35Part0397
    gPool2p35_pool35Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0400 : BasePool := (.leaf ⟨((-311, 5248, -2600), (-320,
    -2615, -5240), (-5848, -136, 425)), 1, 4, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0401 : BasePool := (.leaf ⟨((2719, 5192, 220), (-2200,
    1375,
    -5260), (-4708, 2356, 2585)), 3, 1, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0402 : BasePool := (.node gPool2p35_pool35Part0400
    gPool2p35_pool35Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0403 : BasePool := (.node gPool2p35_pool35Part0399
    gPool2p35_pool35Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0404 : BasePool := (.leaf ⟨((-425, -3400, 4760),
    (4760, -2975, -1700), (3400, 3740, 2975)), 4, 0, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0405 : BasePool := (.leaf ⟨((-3315, 4590, 1530), (2754,
    3315, -3978), (-3978, -1530, -4029)), 0, 2, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0406 : BasePool := (.node gPool2p35_pool35Part0404
    gPool2p35_pool35Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0407 : BasePool := (.leaf ⟨((4531, 3358, 1610),
    (-3542, 4669, 230), (-1150, -1150, 5635)), 2, 1, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0408 : BasePool := (.leaf ⟨((-765, -2370, -5310),
    (-5406, -1683, 1530), (-2142, 5094, -1965)), 0, 1, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0409 : BasePool := (.node gPool2p35_pool35Part0407
    gPool2p35_pool35Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0410 : BasePool := (.node gPool2p35_pool35Part0406
    gPool2p35_pool35Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0411 : BasePool := (.node gPool2p35_pool35Part0403
    gPool2p35_pool35Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0412 : BasePool := (.node gPool2p35_pool35Part0396
    gPool2p35_pool35Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0413 : BasePool := (.leaf ⟨((-5665, 1480, 340), (1160,
    5065,
    -2720), (-980, -2560, -5185)), 4, 0, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0414 : BasePool := (.leaf ⟨((-1375, 2200, 5260), (5000,
    -2135, 2200), (2740, 5000, -1375)), 4, 0, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0415 : BasePool := (.node gPool2p35_pool35Part0413
    gPool2p35_pool35Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0416 : BasePool := (.leaf ⟨((3895, -4328, 704), (3560,
    3671,
    2872), (-2560, -1480, 5065)), 2, 6, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0417 : BasePool := (.leaf ⟨((-1825,
    1900, -5240), (5548, 89, -1900), (-536, -5548, -1825)), 4, 1, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0418 : BasePool := (.node gPool2p35_pool35Part0416
    gPool2p35_pool35Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0419 : BasePool := (.node gPool2p35_pool35Part0415
    gPool2p35_pool35Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0420 : BasePool := (.leaf ⟨((-4993, 1276, 2800), (-476,
    -5593, 1700), (3040, 1220, 4865)), 4, 1, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0421 : BasePool := (.leaf ⟨((5215, -1720, 2060), (-1240,
    -5537, -1484), (2380, 884, -5287)), 4, 6, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0422 : BasePool := (.node gPool2p35_pool35Part0420
    gPool2p35_pool35Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0423 : BasePool := (.leaf ⟨((4505, -3740, 340), (3196,
    4097,
    2720), (-1972, -1904, 5185)), 4, 4, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0424 : BasePool := (.leaf ⟨((4505, -3740, -340), (-2788,
    -2975, -4216), (2516, 3400, -4063)), 3, 3, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0425 : BasePool := (.node gPool2p35_pool35Part0423
    gPool2p35_pool35Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0426 : BasePool := (.node gPool2p35_pool35Part0422
    gPool2p35_pool35Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0427 : BasePool := (.node gPool2p35_pool35Part0419
    gPool2p35_pool35Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0428 : BasePool := (.leaf ⟨((-1375, -2740, -5000),
    (-5260,
    -1375, 2200), (-2200, 5000, -2135)), 2,
    0, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0429 : BasePool := (.leaf ⟨((-4265, -1880, 3560), (-3640,
    -415, -4580), (1720, -5540, -865)), 2, 0,
    5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0430 : BasePool := (.node gPool2p35_pool35Part0428
    gPool2p35_pool35Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0431 : BasePool := (.leaf ⟨((3267, 4050, -2706), (3906,
    -4125, -1458), (-2910, -990, -4995)), 0,
    3, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0432 : BasePool := (.leaf ⟨((-3041, -4988, -520), (3580,
    -2585, 3860), (-3512, 1684, 4385)), 2, 1, 7,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0433 : BasePool := (.node gPool2p35_pool35Part0431
    gPool2p35_pool35Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0434 : BasePool := (.node gPool2p35_pool35Part0430
    gPool2p35_pool35Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0435 : BasePool := (.leaf ⟨((5065, 2560, -1480), (-704,
    3895, 4328), (2872, -3560, 3671)),
    2, 2, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0436 : BasePool := (.leaf ⟨((833, 5644, 1360), (4844,
    -1433,
    2980), (3200, 700, -4865)), 4, 1, 7,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0437 : BasePool := (.node gPool2p35_pool35Part0435
    gPool2p35_pool35Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0438 : BasePool := (.leaf ⟨((3145, 1360, -4760), (-2992,
    5015, -544), (3944, 2720, 3383)), 1, 3, 0,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0439 : BasePool := (.leaf ⟨((4707, 1074, -3330), (-2370,
    5085, -1710), (2574, 2718, 4515)), 0, 4, 16,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0440 : BasePool := (.node gPool2p35_pool35Part0438
    gPool2p35_pool35Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0441 : BasePool := (.node gPool2p35_pool35Part0437
    gPool2p35_pool35Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0442 : BasePool := (.node gPool2p35_pool35Part0434
    gPool2p35_pool35Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0443 : BasePool := (.node gPool2p35_pool35Part0427
    gPool2p35_pool35Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0444 : BasePool := (.node gPool2p35_pool35Part0412
    gPool2p35_pool35Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0445 : BasePool := (.leaf ⟨((2259, 2790, -4638), (4410,
    1965, 3330),
    (3138, -4770, -1341)), 0, 2, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0446 : BasePool := (.leaf ⟨((4515, -1710, -3330), (-2718,
    -5085, -1074),
    (-2574, 2370, -4707)), 0, 2, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0447 : BasePool := (.node gPool2p35_pool35Part0445
    gPool2p35_pool35Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0448 : BasePool := (.leaf ⟨((-2061, -5490, -102), (5310,
    -1965,
    -1530), (1398, -630, 5661)), 0, 3, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0449 : BasePool := (.leaf ⟨((4125, -3510, 2250), (1638,
    4275, 3666),
    (-3834, -1950, 3987)), 0, 3, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0450 : BasePool := (.node gPool2p35_pool35Part0448
    gPool2p35_pool35Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0451 : BasePool := (.node gPool2p35_pool35Part0447
    gPool2p35_pool35Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0452 : BasePool := (.leaf ⟨((4511, 3740, 248), (3748,
    -4505, -236), (40, 340, -5855)), 1, 2, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0453 : BasePool := (.leaf ⟨((311, 320, -5848), (5248,
    -2615,
    136),
    (-2600, -5240, -425)), 1, 3, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0454 : BasePool := (.node gPool2p35_pool35Part0452
    gPool2p35_pool35Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0455 : BasePool := (.leaf ⟨((-3295, 4760, -940), (-3176,
    -2975,
    -3932), (-3668, -1700, 4249)), 1, 3, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0456 : BasePool := (.leaf ⟨((-1055, -3560, 4540), (-5464,
    -865,
    -1948), (1852, -4580, -3161)), 1, 3, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0457 : BasePool := (.node gPool2p35_pool35Part0455
    gPool2p35_pool35Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0458 : BasePool := (.node gPool2p35_pool35Part0454
    gPool2p35_pool35Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0459 : BasePool := (.node gPool2p35_pool35Part0451
    gPool2p35_pool35Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0460 : BasePool := (.leaf ⟨((-3127, 4736,
    -1480), (-4736, -2327, 2560), (1480, 2560, 5065)), 1, 4, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0461 : BasePool := (.leaf ⟨((-385, -3460, 4720),
    (4444, 2905, 2492), (-3808, 3740, 2431)), 2, 2, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0462 : BasePool := (.node gPool2p35_pool35Part0460
    gPool2p35_pool35Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0463 : BasePool := (.leaf ⟨((2623, 5236, 320),
    (4436, -2023, -3260), (-2800, 1700, -4865)), 2, 4, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0464 : BasePool := (.leaf ⟨((4289, -52, 4000), (-620,
    5785, 740), (-3952, -964, 4225)), 2, 4, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0465 : BasePool := (.node gPool2p35_pool35Part0463
    gPool2p35_pool35Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0466 : BasePool := (.node gPool2p35_pool35Part0462
    gPool2p35_pool35Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0467 : BasePool := (.leaf ⟨((1025, -5764, 352),
    (-3740, -935, -4420), (4400, 548, -3839)), 2, 6, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0468 : BasePool := (.leaf ⟨((-2335, -4280, 3260), (2168,
    -4001, -3700), (4924, -268, 3175)), 3, 1, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0469 : BasePool := (.node gPool2p35_pool35Part0467
    gPool2p35_pool35Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0470 : BasePool := (.leaf ⟨((1409, 1312, 5540), (-5680,
    -65, 1460), (388, -5716, 1255)), 3, 1, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0471 : BasePool := (.leaf ⟨((-3169, 1480, -4708), (-4792,
    415,
    3356), (1180, 5660, 985)), 3, 3, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0472 : BasePool := (.node gPool2p35_pool35Part0470
    gPool2p35_pool35Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0473 : BasePool := (.node gPool2p35_pool35Part0469
    gPool2p35_pool35Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0474 : BasePool := (.node gPool2p35_pool35Part0466
    gPool2p35_pool35Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0475 : BasePool := (.node gPool2p35_pool35Part0459
    gPool2p35_pool35Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0476 : BasePool := (.leaf ⟨((3937, 4184,
    1180), (-4216, 4063, -340), (-1060, -620, 5735)), 3, 4, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0477 : BasePool := (.leaf ⟨((919, 5792, 80),
    (-4960, 745, 3040), (2992, -544, 5015)), 4, 1, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0478 : BasePool := (.node gPool2p35_pool35Part0476
    gPool2p35_pool35Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0479 : BasePool := (.leaf ⟨((3041, -3512, 3580),
    (-520, -4385, -3860), (4988, 1684, -2585)), 4, 1, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0480 : BasePool := (.leaf ⟨((-4297, 3304, -2240),
    (3304, 1097, -4720), (-2240, -4720, -2665)), 4, 1, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0481 : BasePool := (.node gPool2p35_pool35Part0479
    gPool2p35_pool35Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0482 : BasePool := (.node gPool2p35_pool35Part0478
    gPool2p35_pool35Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0483 : BasePool := (.leaf ⟨((-487,
    -1220, 5716), (5380, -2335, -40), (2284, 5240, 1313)), 4, 3, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0484 : BasePool := (.leaf ⟨((1225, 5600,
    -1240), (5728, -1129, 560), (296, -1328, -5705)), 4, 4, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0485 : BasePool := (.node gPool2p35_pool35Part0483
    gPool2p35_pool35Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0486 : BasePool := (.leaf ⟨((-3815,
    -4180, -1540), (4268, -2849, -2840), (1276, -2968, 4895)), 4, 4, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0487 : BasePool := (.leaf ⟨((-665, 4964,
    -3052), (740, -2975, -5000), (-5780, -952, -289)), 4, 6, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0488 : BasePool := (.node gPool2p35_pool35Part0486
    gPool2p35_pool35Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0489 : BasePool := (.node gPool2p35_pool35Part0485
    gPool2p35_pool35Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0490 : BasePool := (.node gPool2p35_pool35Part0482
    gPool2p35_pool35Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0491 : BasePool := (.leaf ⟨((2239, 3052, 4480), (-4340,
    -1895, 3460), (3248, -4636, 1535)), 1, 1, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0492 : BasePool := (.leaf ⟨((-3017, -4256, -2680), (544,
    -3383, 4760), (-5000, 2200, 2135)), 2, 1, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0493 : BasePool := (.node gPool2p35_pool35Part0491
    gPool2p35_pool35Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0494 : BasePool := (.leaf ⟨((2791, -2212, 4660), (1220,
    -4865, -3040), (5012, 2416, -1855)), 3, 1, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0495 : BasePool := (.leaf ⟨((1705, 5560, -760), (632,
    599,
    5800), (5576, -1768, -425)), 2, 4, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0496 : BasePool := (.node gPool2p35_pool35Part0494
    gPool2p35_pool35Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0497 : BasePool := (.node gPool2p35_pool35Part0493
    gPool2p35_pool35Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0498 : BasePool := (.leaf ⟨((-5015, 2720, -1360), (1760,
    457, -5576), (-2480, -5176, -1207)), 4, 6, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0499 : BasePool := (.leaf ⟨((-4125, -3510, 2250), (3222,
    -675, 4854), (-2646, 4650, 2403)), 0, 3, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0500 : BasePool := (.node gPool2p35_pool35Part0498
    gPool2p35_pool35Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0501 : BasePool := (.leaf ⟨((-287, -5816, -700), (4184,
    287,
    -4100), (4100, -700, 4135)), 2, 1, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0502 : BasePool := (.leaf ⟨((-2945, 1060, 4960), (4060,
    -2945, 3040), (3040, 4960, 745)), 1, 0, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0503 : BasePool := (.node gPool2p35_pool35Part0501
    gPool2p35_pool35Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0504 : BasePool := (.node gPool2p35_pool35Part0500
    gPool2p35_pool35Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0505 : BasePool := (.node gPool2p35_pool35Part0497
    gPool2p35_pool35Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0506 : BasePool := (.node gPool2p35_pool35Part0490
    gPool2p35_pool35Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0507 : BasePool := (.node gPool2p35_pool35Part0475
    gPool2p35_pool35Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0508 : BasePool := (.node gPool2p35_pool35Part0444
    gPool2p35_pool35Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0509 : BasePool := (.node gPool2p35_pool35Part0381
    gPool2p35_pool35Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p35_pool35Part0510 : BasePool := (.node gPool2p35_pool35Part0254
    gPool2p35_pool35Part0509)

/-- Generated certificate root. -/
noncomputable def pool35 : BasePool := gPool2p35_pool35Part0510

theorem pool35_ok : poolValid 17 23 dirs17 dirs23 pool35 = true := by
  decide +kernel

end Sun273568.Quad.Geo2
