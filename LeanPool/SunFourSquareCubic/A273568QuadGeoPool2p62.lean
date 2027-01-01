/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable2

/-! # Quad Geo Pool2p62 -/

@[expose] public section

namespace Sun273568.Quad.Geo2
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool62` for the quad geo pool2p62 case. -/
noncomputable abbrev gPool2p62_pool62_part_0000 : BasePool := (.leaf ⟨((3967, 3356, 2720), (3644,
    -4583, 340), (2320, 1460, -5185)), 4, 1, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0001 : BasePool := (.leaf ⟨((-2329, 4900, -2228), (-4828,
    -2975,
    -1496), (-2380, 1240, 5215)), 4, 3, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0002 : BasePool := (.node gPool2p62_pool62_part_0000
    gPool2p62_pool62_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0003 : BasePool := (.leaf ⟨((-4825, -1052, -3164), (-700,
    5761, -848), (3260, -320, -4865)), 4, 6, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0004 : BasePool := (.leaf ⟨((3295, 4372, -2104), (-340,
    -2329,
    -5372), (-4840, 3140, -1055)), 2, 5, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0005 : BasePool := (.node gPool2p62_pool62_part_0003
    gPool2p62_pool62_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0006 : BasePool := (.node gPool2p62_pool62_part_0002
    gPool2p62_pool62_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0007 : BasePool := (.leaf ⟨((3007, 4940, 976),
    (-340, -935, 5780), (5024, -3020, -193)), 3, 2, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0008 : BasePool := (.leaf ⟨((-2663, 4700, 2284), (4580,
    865, 3560), (2516, 3400, -4063)), 3, 3, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0009 : BasePool := (.node gPool2p62_pool62_part_0007
    gPool2p62_pool62_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0010 : BasePool := (.leaf ⟨((-4385, -3820, 760), (2732,
    -2201, 4700), (-2776, 3868, 3425)), 3, 4, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0011 : BasePool := (.leaf ⟨((3671, 2872, 3560), (-1480,
    5065,
    -2560), (-4328, 704, 3895)), 3, 4, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0012 : BasePool := (.node gPool2p62_pool62_part_0010
    gPool2p62_pool62_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0013 : BasePool := (.node gPool2p62_pool62_part_0009
    gPool2p62_pool62_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0014 : BasePool := (.node gPool2p62_pool62_part_0006
    gPool2p62_pool62_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0015 : BasePool := (.leaf ⟨((3785, -2240,
    -3880), (-4480, -1847, -3304), (40, 5096, -2903)), 3, 6, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0016 : BasePool := (.leaf ⟨((4289, 3952, -620),
    (4000, -4225, 740), (52, -964, -5785)), 4, 1, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0017 : BasePool := (.node gPool2p62_pool62_part_0015
    gPool2p62_pool62_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0018 : BasePool := (.leaf ⟨((-3455, 3440, 3260),
    (2816, 4735, -2012), (-3812, 380, -4441)), 4, 2, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0019 : BasePool := (.leaf ⟨((-2273, 4760, 2564),
    (-5320, -2465, -140), (964, -2380, 5273)), 4, 3, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0020 : BasePool := (.node gPool2p62_pool62_part_0018
    gPool2p62_pool62_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0021 : BasePool := (.node gPool2p62_pool62_part_0017
    gPool2p62_pool62_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0022 : BasePool := (.leaf ⟨((-2665,
    4720, -2240), (3472, 3479, 3200), (3904, 128, -4375)), 4, 4, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0023 : BasePool := (.leaf ⟨((-2905, -4964,
    -1148), (-3740, 2975, -3400), (3460, -952, -4639)), 4, 6, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0024 : BasePool := (.node gPool2p62_pool62_part_0022
    gPool2p62_pool62_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0025 : BasePool := (.leaf ⟨((-1985,
    -1040, 5420), (-5120, 2497, -1396), (-2060, -5204, -1753)), 2, 6, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0026 : BasePool := (.leaf ⟨((-985,
    -5780, -140), (-2452, 289, 5320), (-5236, 952, -2465)), 4, 1, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0027 : BasePool := (.node gPool2p62_pool62_part_0025
    gPool2p62_pool62_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0028 : BasePool := (.node gPool2p62_pool62_part_0024
    gPool2p62_pool62_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0029 : BasePool := (.node gPool2p62_pool62_part_0021
    gPool2p62_pool62_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0030 : BasePool := (.node gPool2p62_pool62_part_0014
    gPool2p62_pool62_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0031 : BasePool := (.leaf ⟨((-865, -1948, 5464), (-4580,
    -3161, -1852), (3560, -4540, -1055)), 2, 6, 5,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0032 : BasePool := (.leaf ⟨((-2945, -3040, -4060),
    (-3824,
    4415, -532), (3332, 2380, -4199)), 4, 2, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0033 : BasePool := (.node gPool2p62_pool62_part_0031
    gPool2p62_pool62_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0034 : BasePool := (.leaf ⟨((65, -3668, 4576), (2380,
    4199,
    3332), (-5360, 1820, 1535)), 4, 5, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0035 : BasePool := (.leaf ⟨((2879, -4960, -1228), (5072,
    2945, -4), (620, -1060, 5735)), 1, 2, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0036 : BasePool := (.node gPool2p62_pool62_part_0034
    gPool2p62_pool62_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0037 : BasePool := (.node gPool2p62_pool62_part_0033
    gPool2p62_pool62_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0038 : BasePool := (.leaf ⟨((191, -3040, 5012), (-5488,
    -1855, -916), (2060, -4660, -2905)), 1, 3, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0039 : BasePool := (.leaf ⟨((5527, 1600, -1136), (320,
    2615,
    5240), (1936, -5000, 2377)), 1, 3, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0040 : BasePool := (.node gPool2p62_pool62_part_0038
    gPool2p62_pool62_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0041 : BasePool := (.leaf ⟨((-4639, 452, 3560), (-3580,
    -985, -4540), (248, -5764, 1055)), 1, 4, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0042 : BasePool := (.leaf ⟨((-1535, -5456, -1508), (1760,
    1025, -5500), (5380, -1892, 1369)), 1, 5, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0043 : BasePool := (.node gPool2p62_pool62_part_0041
    gPool2p62_pool62_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0044 : BasePool := (.node gPool2p62_pool62_part_0040
    gPool2p62_pool62_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0045 : BasePool := (.node gPool2p62_pool62_part_0037
    gPool2p62_pool62_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0046 : BasePool := (.leaf ⟨((2903, 5096, 40), (3304,
    -1847,
    -4480), (-3880, 2240, -3785)), 2, 4,
    12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0047 : BasePool := (.leaf ⟨((3175, -4916, -388), (-2740,
    -1375, -5000), (4100, 2888, -3041)), 2, 5, 7,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0048 : BasePool := (.node gPool2p62_pool62_part_0046
    gPool2p62_pool62_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0049 : BasePool := (.leaf ⟨((5665, 1480, -340), (-1480,
    5087, -2516), (-340, 2516, 5287)), 2, 6, 1,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0050 : BasePool := (.leaf ⟨((-4225, -964, 3952), (-740,
    5785, 620), (-4000, -52, -4289)), 2, 6, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0051 : BasePool := (.node gPool2p62_pool62_part_0049
    gPool2p62_pool62_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0052 : BasePool := (.node gPool2p62_pool62_part_0048
    gPool2p62_pool62_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0053 : BasePool := (.leaf ⟨((1855, 4940, 2560), (5228,
    -2471, 980), (1904, 1972, -5185)), 3, 1, 8,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0054 : BasePool := (.leaf ⟨((3895, 3560, 2560), (536,
    -3785,
    4448), (4352, -2720, -2839)), 3, 2, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0055 : BasePool := (.node gPool2p62_pool62_part_0053
    gPool2p62_pool62_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0056 : BasePool := (.leaf ⟨((-3545, -340, 4660), (-4652,
    -289, -3560), (436, -5848, -95)), 3, 4, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0057 : BasePool := (.leaf ⟨((-767, 2756, -5120), (1244,
    -4967, -2860), (-5680, -1460, 65)), 3, 4, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0058 : BasePool := (.node gPool2p62_pool62_part_0056
    gPool2p62_pool62_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0059 : BasePool := (.node gPool2p62_pool62_part_0055
    gPool2p62_pool62_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0060 : BasePool := (.node gPool2p62_pool62_part_0052
    gPool2p62_pool62_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0061 : BasePool := (.node gPool2p62_pool62_part_0045
    gPool2p62_pool62_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0062 : BasePool := (.node gPool2p62_pool62_part_0030
    gPool2p62_pool62_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0063 : BasePool := (.leaf ⟨((2023, -3964, 3820), (-4964,
    -3073, -560), (2380,
    -3040, -4415)), 3, 4, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0064 : BasePool := (.leaf ⟨((4223, -3836, 1360), (3164,
    4327, 2380), (-2560, -980,
    5185)), 4, 1, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0065 : BasePool := (.node gPool2p62_pool62_part_0063
    gPool2p62_pool62_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0066 : BasePool := (.leaf ⟨((1865, 3400, -4400), (1480,
    -4777, -3064), (-5360,
    -136, -2377)), 4, 6, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0067 : BasePool := (.leaf ⟨((-4513, 584, -3700), (2216,
    5087, -1900), (3020, -2860,
    -4135)), 1, 4, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0068 : BasePool := (.node gPool2p62_pool62_part_0066
    gPool2p62_pool62_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0069 : BasePool := (.node gPool2p62_pool62_part_0065
    gPool2p62_pool62_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0070 : BasePool := (.leaf ⟨((-3145, 3944, -2992), (-3560,
    -4265, -1880),
    (-3440, 808, 4681)), 1, 6, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0071 : BasePool := (.leaf ⟨((1207, -5576, -1360), (824,
    -1207, 5680), (-5680,
    -1360, 535)), 2, 4, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0072 : BasePool := (.node gPool2p62_pool62_part_0070
    gPool2p62_pool62_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0073 : BasePool := (.leaf ⟨((1375, -2888, 4916), (5000,
    3041, 388), (-2740,
    4100, 3175)), 2, 5, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0074 : BasePool := (.leaf ⟨((-577, -80, -5836), (2720,
    5185,
    -340), (5164, -2740,
    -473)), 3, 2, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0075 : BasePool := (.node gPool2p62_pool62_part_0073
    gPool2p62_pool62_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0076 : BasePool := (.node gPool2p62_pool62_part_0072
    gPool2p62_pool62_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0077 : BasePool := (.node gPool2p62_pool62_part_0069
    gPool2p62_pool62_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0078 : BasePool := (.leaf ⟨((5759, 220, -1088), (-388,
    5785,
    -884),
    (1040, 940, 5695)), 4, 2, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0079 : BasePool := (.leaf ⟨((5087, 1480, -2516), (-1480,
    5665, 340), (2516,
    340, 5287)), 4, 3, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0080 : BasePool := (.node gPool2p62_pool62_part_0078
    gPool2p62_pool62_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0081 : BasePool := (.leaf ⟨((1727, 4064, 3860), (1936,
    -4223, 3580), (5260,
    220, -2585)), 1, 4, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0082 : BasePool := (.leaf ⟨((5287, -340, 2516), (1900,
    4385,
    -3400), (-1684, 3880,
    4063)), 4, 2, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0083 : BasePool := (.node gPool2p62_pool62_part_0081
    gPool2p62_pool62_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0084 : BasePool := (.node gPool2p62_pool62_part_0080
    gPool2p62_pool62_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0085 : BasePool := (.leaf ⟨((-2585, -5180, 940), (-3332,
    799, -4760), (4076,
    -2632, -3295)), 1, 1, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0086 : BasePool := (.leaf ⟨((1207, 1360, -5576), (5680,
    535,
    1360), (824, -5680,
    -1207)), 1, 3, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0087 : BasePool := (.node gPool2p62_pool62_part_0085
    gPool2p62_pool62_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0088 : BasePool := (.leaf ⟨((-577, 5836, 80), (5164, 473,
    2740), (2720, 340,
    -5185)), 3, 4, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0089 : BasePool := (.leaf ⟨((-5033, 2056, 2200), (2744,
    1367, 5000), (1240, 5320, -2135)),
    1, 1, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0090 : BasePool := (.node gPool2p62_pool62_part_0088
    gPool2p62_pool62_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0091 : BasePool := (.node gPool2p62_pool62_part_0087
    gPool2p62_pool62_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0092 : BasePool := (.node gPool2p62_pool62_part_0084
    gPool2p62_pool62_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0093 : BasePool := (.node gPool2p62_pool62_part_0077
    gPool2p62_pool62_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0094 : BasePool := (.leaf ⟨((217, -5356, 2380), (5644,
    833,
    1360),
    (-1580, 2240, 5185)), 3, 4, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0095 : BasePool := (.leaf ⟨((-4057, 3476, 2420), (-3124,
    -193, -4960),
    (-2860, -4720, 1985)), 1, 4, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0096 : BasePool := (.node gPool2p62_pool62_part_0094
    gPool2p62_pool62_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0097 : BasePool := (.leaf ⟨((-3647, -2420, 3904), (4180,
    -3815,
    1540), (1904, 3740, 4097)), 1, 2, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0098 : BasePool := (.leaf ⟨((-5085, 1710, -2370), (-270,
    4461, 3798),
    (2910, 3402, -3789)), 0, 5, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0099 : BasePool := (.node gPool2p62_pool62_part_0097
    gPool2p62_pool62_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0100 : BasePool := (.node gPool2p62_pool62_part_0096
    gPool2p62_pool62_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0101 : BasePool := (.leaf ⟨((3785, 2240, -3880), (4480,
    -1847, 3304), (40, -5096, -2903)), 1, 5, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0102 : BasePool := (.leaf ⟨((-5815, -80, 760), (752, 439,
    5800),
    (-136, 5848, -425)), 4, 4, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0103 : BasePool := (.node gPool2p62_pool62_part_0101
    gPool2p62_pool62_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0104 : BasePool := (.leaf ⟨((2585, -1820, -4940), (-2860,
    4135, -3020),
    (4420, 3740, 935)), 4, 0, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0105 : BasePool := (.leaf ⟨((3329, 80, -4828), (-4672,
    1535,
    -3196), (1220,
    5660, 935)), 1, 2, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0106 : BasePool := (.node gPool2p62_pool62_part_0104
    gPool2p62_pool62_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0107 : BasePool := (.node gPool2p62_pool62_part_0103
    gPool2p62_pool62_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0108 : BasePool := (.node gPool2p62_pool62_part_0100
    gPool2p62_pool62_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0109 : BasePool := (.leaf ⟨((-3239, -4340, -2252), (3052,
    -3905, 3136), (-3820, 560, 4415)), 1, 2, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0110 : BasePool := (.leaf ⟨((-3607, 80, -4624), (4400,
    1865,
    -3400), (1424, -5560, -1207)), 1, 3, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0111 : BasePool := (.node gPool2p62_pool62_part_0109
    gPool2p62_pool62_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0112 : BasePool := (.leaf ⟨((4063, 340, 4216), (-3820,
    -2215,
    3860), (1816, -5420, -1313)), 1, 3, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0113 : BasePool := (.leaf ⟨((2719, 4708, 2200), (220,
    -2585,
    5260),
    (5192, -2356, -1375)), 1, 4, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0114 : BasePool := (.node gPool2p62_pool62_part_0112
    gPool2p62_pool62_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0115 : BasePool := (.node gPool2p62_pool62_part_0111
    gPool2p62_pool62_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0116 : BasePool := (.leaf ⟨((-2849, 1132, -5000), (980,
    5735, 740), (5032, -476, -2975)), 1, 4, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0117 : BasePool := (.leaf ⟨((-2585, 3580, -3860), (-4988,
    -3041,
    520), (-1684, 3512, 4385)), 1, 4, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0118 : BasePool := (.node gPool2p62_pool62_part_0116
    gPool2p62_pool62_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0119 : BasePool := (.leaf ⟨((-1055, 1540, 5560), (1988,
    -5209,
    1820), (5416, 2212, 415)), 1, 4, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0120 : BasePool := (.leaf ⟨((-2665, 2432, -4624), (-5120,
    -2249, 1768),
    (-1040, 4840, 3145)), 1, 5, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0121 : BasePool := (.node gPool2p62_pool62_part_0119
    gPool2p62_pool62_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0122 : BasePool := (.node gPool2p62_pool62_part_0118
    gPool2p62_pool62_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0123 : BasePool := (.node gPool2p62_pool62_part_0115
    gPool2p62_pool62_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0124 : BasePool := (.node gPool2p62_pool62_part_0108
    gPool2p62_pool62_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0125 : BasePool := (.node gPool2p62_pool62_part_0093
    gPool2p62_pool62_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0126 : BasePool := (.node gPool2p62_pool62_part_0062
    gPool2p62_pool62_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0127 : BasePool := (.leaf ⟨((2665, -2240, 4720), (-2240,
    4297, 3304), (-4720, -3304, 1097)), 1, 6, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0128 : BasePool := (.leaf ⟨((4735, 2524, 2368), (-3460,
    3545, 3140), (-80, -3932, 4351)), 1, 6, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0129 : BasePool := (.node gPool2p62_pool62_part_0127
    gPool2p62_pool62_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0130 : BasePool := (.leaf ⟨((2999, -1768, 4720), (3560,
    -3145, -3440), (3568, 4624, -535)), 2, 1, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0131 : BasePool := (.leaf ⟨((1055,
    3140, 4840), (3524, 3545, -3068), (-4568, 3460, -1249)), 2, 2, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0132 : BasePool := (.node gPool2p62_pool62_part_0130
    gPool2p62_pool62_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0133 : BasePool := (.node gPool2p62_pool62_part_0129
    gPool2p62_pool62_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0134 : BasePool := (.leaf ⟨((-1313, -5240, -2284), (40,
    2335, -5380), (5716, -1220, -487)), 2, 2, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0135 : BasePool := (.leaf ⟨((1313, 3860, 4216), (-5420,
    2215, -340), (-1816, -3820, 4063)), 2, 3, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0136 : BasePool := (.node gPool2p62_pool62_part_0134
    gPool2p62_pool62_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0137 : BasePool := (.leaf ⟨((2663, -4084, -3260), (-3916,
    863, -4280), (3460, 4120, -2335)), 2, 4, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0138 : BasePool := (.leaf ⟨((-487, -2284, 5380), (5716,
    -1313, -40), (1220, 5240, 2335)), 2, 4, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0139 : BasePool := (.node gPool2p62_pool62_part_0137
    gPool2p62_pool62_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0140 : BasePool := (.node gPool2p62_pool62_part_0136
    gPool2p62_pool62_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0141 : BasePool := (.node gPool2p62_pool62_part_0133
    gPool2p62_pool62_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0142 : BasePool := (.leaf ⟨((257, -1724, 5600), (-476,
    -5593, -1700), (5840, -380, -385)), 3, 1, 7,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0143 : BasePool := (.leaf ⟨((-4001, -268, -4280), (-3700,
    3175, 3260), (2168, 4924, -2335)), 3, 1, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0144 : BasePool := (.node gPool2p62_pool62_part_0142
    gPool2p62_pool62_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0145 : BasePool := (.leaf ⟨((-3073, 3040, -3964), (560,
    -4415, -3820), (-4964, -2380, 2023)), 3, 2, 5,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0146 : BasePool := (.leaf ⟨((-1753, -5540, -796), (100,
    -865, 5800), (-5596, 1720, 353)), 3, 3, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0147 : BasePool := (.node gPool2p62_pool62_part_0145
    gPool2p62_pool62_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0148 : BasePool := (.node gPool2p62_pool62_part_0144
    gPool2p62_pool62_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0149 : BasePool := (.leaf ⟨((-3521, -3040, -3572),
    (-2128,
    -2945, 4604), (-4180, 4060, 665)), 3, 3,
    15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0150 : BasePool := (.leaf ⟨((4903, -2404, 2140), (-3196,
    -4097, 2720), (380, -3440, -4735)), 3, 4, 14,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0151 : BasePool := (.node gPool2p62_pool62_part_0149
    gPool2p62_pool62_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0152 : BasePool := (.leaf ⟨((2215, 3860, 3820), (5420,
    -1313, -1816), (-340, 4216, -4063)), 3, 6,
    16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0153 : BasePool := (.leaf ⟨((-4183, -3944, -1160),
    (-3944,
    3383, 2720), (-1160, 2720, -5065)), 4, 1, 3,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0154 : BasePool := (.node gPool2p62_pool62_part_0152
    gPool2p62_pool62_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0155 : BasePool := (.node gPool2p62_pool62_part_0151
    gPool2p62_pool62_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0156 : BasePool := (.node gPool2p62_pool62_part_0148
    gPool2p62_pool62_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0157 : BasePool := (.node gPool2p62_pool62_part_0141
    gPool2p62_pool62_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0158 : BasePool := (.leaf ⟨((-4903, -2804, -1580), (1396,
    -4447, 3560),
    (-2900, 2600, 4385)), 4, 1, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0159 : BasePool := (.leaf ⟨((-5473, -1064, -1820), (1064,
    2977, -4940),
    (1820, -4940, -2585)), 4, 1, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0160 : BasePool := (.node gPool2p62_pool62_part_0158
    gPool2p62_pool62_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0161 : BasePool := (.leaf ⟨((-2537, 4016, 3440), (2384,
    -2537,
    4720), (4720, 3440, -535)), 4, 4, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0162 : BasePool := (.leaf ⟨((-1727, 236, 5600), (-5236,
    2023, -1700),
    (-2000, -5500, -385)), 4, 4, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0163 : BasePool := (.node gPool2p62_pool62_part_0161
    gPool2p62_pool62_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0164 : BasePool := (.node gPool2p62_pool62_part_0160
    gPool2p62_pool62_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0165 : BasePool := (.leaf ⟨((-1855, 916, 5488), (4660,
    -2905, 2060), (3040, 5012, 191)), 4, 5, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0166 : BasePool := (.leaf ⟨((-4865, -2416, -2212), (3040,
    -1855,
    -4660), (1220, -5012, 2791)), 4, 6, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0167 : BasePool := (.node gPool2p62_pool62_part_0165
    gPool2p62_pool62_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0168 : BasePool := (.leaf ⟨((2975, 2788, 4216), (-4900,
    2791,
    1612), (-1240, -4340, 3745)), 4, 6, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0169 : BasePool := (.leaf ⟨((-5695, 544, -1292), (1040,
    -1985,
    -5420), (-940, -5492, 1831)), 4, 6, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0170 : BasePool := (.node gPool2p62_pool62_part_0168
    gPool2p62_pool62_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0171 : BasePool := (.node gPool2p62_pool62_part_0167
    gPool2p62_pool62_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0172 : BasePool := (.node gPool2p62_pool62_part_0164
    gPool2p62_pool62_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0173 : BasePool := (.leaf ⟨((-3455, 1360,
    4540), (-544, -5695, 1292), (4708, 340, 3481)), 1, 3, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0174 : BasePool := (.leaf ⟨((-425, 5224, 2632),
    (-4760, 1225, -3200), (-3400, -2368, 4151)), 1, 5, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0175 : BasePool := (.node gPool2p62_pool62_part_0173
    gPool2p62_pool62_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0176 : BasePool := (.leaf ⟨((-4097, -80,
    4196), (2720, 4415, 2740), (-3196, 3860, -3047)), 2, 3, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0177 : BasePool := (.leaf ⟨((2975, 4828, -1496),
    (-4900, 2329, -2228), (-1240, 2380, 5215)), 4, 5, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0178 : BasePool := (.node gPool2p62_pool62_part_0176
    gPool2p62_pool62_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0179 : BasePool := (.node gPool2p62_pool62_part_0175
    gPool2p62_pool62_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0180 : BasePool := (.leaf ⟨((-4225,
    964, -3952), (740, 5785, 620), (4000, -52, -4289)), 3, 6, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0181 : BasePool := (.leaf ⟨((-5633, 1456,
    -740), (544, -833, -5780), (-1540, -5620, 665)), 1, 1, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0182 : BasePool := (.node gPool2p62_pool62_part_0180
    gPool2p62_pool62_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0183 : BasePool := (.leaf ⟨((1727, 3860,
    4064), (-5260, 2585, -220), (-1936, -3580, 4223)), 1, 3, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0184 : BasePool := (.leaf ⟨((-4057, -2860,
    -3124), (2420, 1985, -4960), (3476, -4720, -193)), 1, 3, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0185 : BasePool := (.node gPool2p62_pool62_part_0183
    gPool2p62_pool62_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0186 : BasePool := (.node gPool2p62_pool62_part_0182
    gPool2p62_pool62_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0187 : BasePool := (.node gPool2p62_pool62_part_0179
    gPool2p62_pool62_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0188 : BasePool := (.node gPool2p62_pool62_part_0172
    gPool2p62_pool62_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0189 : BasePool := (.node gPool2p62_pool62_part_0157
    gPool2p62_pool62_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0190 : BasePool := (.leaf ⟨((-2335, 4280, 3260), (-2168,
    -4001, 3700), (4924, 268, 3175)), 1, 4, 5,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0191 : BasePool := (.leaf ⟨((935, 1292, -5644), (-2420,
    5281, 808), (5260, 2200, 1375)), 1, 5, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0192 : BasePool := (.node gPool2p62_pool62_part_0190
    gPool2p62_pool62_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0193 : BasePool := (.leaf ⟨((-4825, 1052, 3164), (700,
    5761,
    -848), (-3260, -320, -4865)), 1, 6, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0194 : BasePool := (.leaf ⟨((-935, 2140, 5380), (-3740,
    3937, -2216), (-4420, -3784, 737)), 1, 6, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0195 : BasePool := (.node gPool2p62_pool62_part_0193
    gPool2p62_pool62_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0196 : BasePool := (.node gPool2p62_pool62_part_0192
    gPool2p62_pool62_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0197 : BasePool := (.leaf ⟨((5287, 340, 2516), (-1900,
    4385,
    3400), (-1684, -3880, 4063)), 2, 2, 4,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0198 : BasePool := (.leaf ⟨((-857, -1724, 5540), (1276,
    5407, 1880), (-5660, 1480, -415)), 2, 4, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0199 : BasePool := (.node gPool2p62_pool62_part_0197
    gPool2p62_pool62_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0200 : BasePool := (.leaf ⟨((4415, -3136, -2252), (-560,
    -3905, 4340), (-3820, -3052, -3239)), 2, 6, 8,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0201 : BasePool := (.leaf ⟨((-1601, -3532, -4400), (340,
    4505, -3740), (5632, -1276, -1025)), 3, 4, 10,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0202 : BasePool := (.node gPool2p62_pool62_part_0200
    gPool2p62_pool62_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0203 : BasePool := (.node gPool2p62_pool62_part_0199
    gPool2p62_pool62_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0204 : BasePool := (.node gPool2p62_pool62_part_0196
    gPool2p62_pool62_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0205 : BasePool := (.leaf ⟨((2719, -4708, -2200), (-220,
    -2585, 5260), (-5192,
    -2356, -1375)), 4, 1, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0206 : BasePool := (.leaf ⟨((3415, 1064, -4648), (-4760,
    425, -3400), (-280, 5752,
    1111)), 4, 5, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0207 : BasePool := (.node gPool2p62_pool62_part_0205
    gPool2p62_pool62_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0208 : BasePool := (.leaf ⟨((-5695, -1360, -340), (-1088,
    3391, 4660), (-884, 4588,
    -3545)), 1, 1, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0209 : BasePool := (.leaf ⟨((4415, -3820, 560), (-2252,
    -3239, -4340), (3136, 3052,
    -3905)), 1, 4, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0210 : BasePool := (.node gPool2p62_pool62_part_0208
    gPool2p62_pool62_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0211 : BasePool := (.node gPool2p62_pool62_part_0207
    gPool2p62_pool62_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0212 : BasePool := (.leaf ⟨((479, 3880, -4372), (-872,
    4385,
    3796),
    (5780, 340, 935)), 3, 3, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0213 : BasePool := (.leaf ⟨((5215, -140, 2680), (2420,
    2777,
    -4564), (-1160,
    5164, 2527)), 1, 5, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0214 : BasePool := (.node gPool2p62_pool62_part_0212
    gPool2p62_pool62_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0215 : BasePool := (.leaf ⟨((1831, 4708, -2980), (5500,
    -1025, 1760), (892,
    -3344, -4735)), 2, 1, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0216 : BasePool := (.leaf ⟨((665, -4060, 4180), (4604,
    2945,
    2128), (-3572, 3040,
    3521)), 2, 3, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0217 : BasePool := (.node gPool2p62_pool62_part_0215
    gPool2p62_pool62_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0218 : BasePool := (.node gPool2p62_pool62_part_0214
    gPool2p62_pool62_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0219 : BasePool := (.node gPool2p62_pool62_part_0211
    gPool2p62_pool62_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0220 : BasePool := (.node gPool2p62_pool62_part_0204
    gPool2p62_pool62_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0221 : BasePool := (.leaf ⟨((-4385, 3400, -1900), (3880,
    4063, -1684), (340, -2516, -5287)), 2, 6, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0222 : BasePool := (.leaf ⟨((-1705, -2840, 4840), (3992,
    -4169,
    -1040), (3944, 2992, 3145)), 4, 1, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0223 : BasePool := (.node gPool2p62_pool62_part_0221
    gPool2p62_pool62_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0224 : BasePool := (.leaf ⟨((-3241, 3400, -3512), (4088,
    -425, -4184), (-2680, -4760, -2135)), 4, 3, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0225 : BasePool := (.leaf ⟨((2879, -620, -5072), (1228,
    5735,
    -4), (4960, -1060, 2945)), 4, 3, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0226 : BasePool := (.node gPool2p62_pool62_part_0224
    gPool2p62_pool62_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0227 : BasePool := (.node gPool2p62_pool62_part_0223
    gPool2p62_pool62_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0228 : BasePool := (.leaf ⟨((-5569, 1600, -908), (-1808,
    -4225, 3644), (340, 3740, 4505)), 4, 3, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0229 : BasePool := (.leaf ⟨((5705, -1112, 784), (-40,
    3241,
    4888), (-1360, -4760, 3145)), 4, 5, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0230 : BasePool := (.node gPool2p62_pool62_part_0228
    gPool2p62_pool62_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0231 : BasePool := (.leaf ⟨((-4415, 3824, -532), (3040,
    2945,
    -4060), (-2380, -3332, -4199)), 4, 6, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0232 : BasePool := (.leaf ⟨((1025, 352, 5764), (4400,
    -3839,
    -548),
    (3740, 4420, -935)), 4, 6, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0233 : BasePool := (.node gPool2p62_pool62_part_0231
    gPool2p62_pool62_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0234 : BasePool := (.node gPool2p62_pool62_part_0230
    gPool2p62_pool62_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0235 : BasePool := (.node gPool2p62_pool62_part_0227
    gPool2p62_pool62_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0236 : BasePool := (.leaf ⟨((4505, -1972, -3196),
    (1460, -3679, 4328), (-3460, -4120, -2335)), 1, 5, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0237 : BasePool := (.leaf ⟨((3175, 268, 4924), (-3700,
    4001, 2168), (-3260, -4280, 2335)), 1, 5, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0238 : BasePool := (.node gPool2p62_pool62_part_0236
    gPool2p62_pool62_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0239 : BasePool := (.leaf ⟨((-4415, 1004, 3728), (2740,
    -3175, 4100), (2720, 4828, 1921)), 4, 6, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0240 : BasePool := (.leaf ⟨((3415, -1064, -4648), (4760,
    425,
    3400), (-280, -5752, 1111)), 2, 6, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0241 : BasePool := (.node gPool2p62_pool62_part_0239
    gPool2p62_pool62_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0242 : BasePool := (.node gPool2p62_pool62_part_0238
    gPool2p62_pool62_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0243 : BasePool := (.leaf ⟨((5087, 2516, -1480),
    (2516, -5287, -340), (-1480, -340, -5665)), 1, 1, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0244 : BasePool := (.leaf ⟨((-2665, 5120, 1040), (-5120,
    -2327, -1664), (-1040, -1664, 5527)), 1, 6, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0245 : BasePool := (.node gPool2p62_pool62_part_0243
    gPool2p62_pool62_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0246 : BasePool := (.leaf ⟨((961, -3440, 4652), (4448,
    3455, 1636), (-3700, 3260, 3175)), 2, 3, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0247 : BasePool := (.leaf ⟨((-5015, -80, 3040), (-1360,
    -5185,
    -2380), (2720, -2740, 4415)), 1, 0, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0248 : BasePool := (.node gPool2p62_pool62_part_0246
    gPool2p62_pool62_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0249 : BasePool := (.node gPool2p62_pool62_part_0245
    gPool2p62_pool62_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0250 : BasePool := (.node gPool2p62_pool62_part_0242
    gPool2p62_pool62_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0251 : BasePool := (.node gPool2p62_pool62_part_0235
    gPool2p62_pool62_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0252 : BasePool := (.node gPool2p62_pool62_part_0220
    gPool2p62_pool62_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0253 : BasePool := (.node gPool2p62_pool62_part_0189
    gPool2p62_pool62_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0254 : BasePool := (.node gPool2p62_pool62_part_0126
    gPool2p62_pool62_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0255 : BasePool := (.leaf ⟨((-2431, 2492, -4720), (-3740,
    2905, 3460), (3808, 4444, 385)), 1, 1, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0256 : BasePool := (.leaf ⟨((-2663, 2284, 4700), (2516,
    -4063, 3400), (4580, 3560, 865)), 2, 4, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0257 : BasePool := (.node gPool2p62_pool62_part_0255
    gPool2p62_pool62_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0258 : BasePool := (.leaf ⟨((-1535, -80, 5660), (1760,
    5567,
    556), (-5380, 1844, -1433)), 2, 5, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0259 : BasePool := (.leaf ⟨((-1895, 3052, -4636), (4340,
    -2239, -3248), (-3460, -4480, -1535)), 2, 6, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0260 : BasePool := (.node gPool2p62_pool62_part_0258
    gPool2p62_pool62_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0261 : BasePool := (.node gPool2p62_pool62_part_0257
    gPool2p62_pool62_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0262 : BasePool := (.leaf ⟨((3967, 1220, -4144), (-740,
    5735, 980), (4256, -140, 4033)), 4, 2, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0263 : BasePool := (.leaf ⟨((-4903, -2900, 1396), (1580,
    -4385, -3560), (2804, -2600, 4447)), 4, 2, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0264 : BasePool := (.node gPool2p62_pool62_part_0262
    gPool2p62_pool62_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0265 : BasePool := (.leaf ⟨((3383, -2720, -3944), (2720,
    5065, -1160), (3944, -1160, 4183)), 4, 3, 18,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0266 : BasePool := (.leaf ⟨((5023, 2936, 740), (536,
    -2273,
    5380), (2980, -4540, -2215)), 4, 4, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0267 : BasePool := (.node gPool2p62_pool62_part_0265
    gPool2p62_pool62_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0268 : BasePool := (.node gPool2p62_pool62_part_0264
    gPool2p62_pool62_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0269 : BasePool := (.node gPool2p62_pool62_part_0261
    gPool2p62_pool62_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0270 : BasePool := (.leaf ⟨((1207, -5176, 2480), (-5576,
    -457, 1760), (-1360, -2720,
    -5015)), 4, 4, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0271 : BasePool := (.leaf ⟨((2615, 3040, -4280), (4000,
    1943, 3824), (3400, -4624,
    -1207)), 4, 5, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0272 : BasePool := (.node gPool2p62_pool62_part_0270
    gPool2p62_pool62_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0273 : BasePool := (.leaf ⟨((-1207, -3400, -4624), (4280,
    2615, -3040), (3824,
    -4000, 1943)), 1, 3, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0274 : BasePool := (.leaf ⟨((-385, 5840, 380), (64, 385,
    -5852), (-5852, -380, -89)),
    1, 3, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0275 : BasePool := (.node gPool2p62_pool62_part_0273
    gPool2p62_pool62_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0276 : BasePool := (.node gPool2p62_pool62_part_0272
    gPool2p62_pool62_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0277 : BasePool := (.leaf ⟨((2335, 4120, -3460), (4328,
    -3679, -1460), (-3196,
    -1972, -4505)), 2, 4, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0278 : BasePool := (.leaf ⟨((1825, -3052, 4664), (-2900,
    -4711, -1948), (4760,
    -1700, -2975)), 4, 5, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0279 : BasePool := (.node gPool2p62_pool62_part_0277
    gPool2p62_pool62_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0280 : BasePool := (.leaf ⟨((-5185, -340, -2720), (1460,
    4583, -3356),
    (2320, -3644, -3967)), 2, 5, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0281 : BasePool := (.leaf ⟨((5043, 2826, 990), (1530,
    -765,
    -5610), (-2574,
    5082, -1395)), 0, 4, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0282 : BasePool := (.node gPool2p62_pool62_part_0280
    gPool2p62_pool62_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0283 : BasePool := (.node gPool2p62_pool62_part_0279
    gPool2p62_pool62_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0284 : BasePool := (.node gPool2p62_pool62_part_0276
    gPool2p62_pool62_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0285 : BasePool := (.node gPool2p62_pool62_part_0269
    gPool2p62_pool62_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0286 : BasePool := (.leaf ⟨((-3145, -4624, -1768),
    (-1040, 2665, -5120), (4840, -2432, -2249)), 1, 6, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0287 : BasePool := (.leaf ⟨((3145, -1040, -4840),
    (4624, 2665, 2432), (1768, -5120, 2249)), 2, 2, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0288 : BasePool := (.node gPool2p62_pool62_part_0286
    gPool2p62_pool62_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0289 : BasePool := (.leaf ⟨((-1847, 5096, 2240),
    (3304, 2903, -3880), (-4480, 40, -3785)), 4, 4, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0290 : BasePool := (.leaf ⟨((511, 5552, 1820), (2560,
    -1855, 4940), (5252, 364, -2585)), 4, 4, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0291 : BasePool := (.node gPool2p62_pool62_part_0289
    gPool2p62_pool62_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0292 : BasePool := (.node gPool2p62_pool62_part_0288
    gPool2p62_pool62_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0293 : BasePool := (.leaf ⟨((5761, 700, -848),
    (1052, -4825, 3164), (-320, -3260, -4865)), 1, 3, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0294 : BasePool := (.leaf ⟨((2925, -1302, 4914),
    (3990, -2925, -3150), (3150, 4914, -573)), 0, 5, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0295 : BasePool := (.node gPool2p62_pool62_part_0293
    gPool2p62_pool62_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0296 : BasePool := (.leaf ⟨((-1249, -3460,
    4568), (-3068, -3545, -3524), (4840, -3140, -1055)), 1, 2, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0297 : BasePool := (.leaf ⟨((-3967, -2320,
    3644), (2720, -5185, -340), (3356, 1460, 4583)), 1, 2, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0298 : BasePool := (.node gPool2p62_pool62_part_0296
    gPool2p62_pool62_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0299 : BasePool := (.node gPool2p62_pool62_part_0295
    gPool2p62_pool62_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0300 : BasePool := (.node gPool2p62_pool62_part_0292
    gPool2p62_pool62_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0301 : BasePool := (.leaf ⟨((1865, -3400, 4400), (-1480,
    -4777, -3064), (5360, -136, -2377)), 1, 6, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0302 : BasePool := (.leaf ⟨((-415, -5416, 2212), (-5560,
    1055, 1540), (-1820, -1988, -5209)), 2, 5, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0303 : BasePool := (.node gPool2p62_pool62_part_0301
    gPool2p62_pool62_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0304 : BasePool := (.leaf ⟨((2975, 4900, -1240), (2788,
    -2791, -4340), (-4216, 1612, -3745)), 3, 1, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0305 : BasePool := (.leaf ⟨((-487, 5380, -2284), (1220,
    2335, 5240), (5716, -40, -1313)), 3, 3, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0306 : BasePool := (.node gPool2p62_pool62_part_0304
    gPool2p62_pool62_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0307 : BasePool := (.node gPool2p62_pool62_part_0303
    gPool2p62_pool62_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0308 : BasePool := (.leaf ⟨((-4961, -952, 2980), (-3080,
    2465, -4340), (-548, -5236, -2585)), 3, 4, 2,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0309 : BasePool := (.leaf ⟨((-535, -5840, 80), (-80, -73,
    -5864), (5840, -536, -73)), 3, 5, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0310 : BasePool := (.node gPool2p62_pool62_part_0308
    gPool2p62_pool62_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0311 : BasePool := (.leaf ⟨((2945, -3824, 3332), (3040,
    4415, 2380), (-4060, 532, 4199)), 3, 6, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0312 : BasePool := (.leaf ⟨((-385, 3808, -4444), (4720,
    -2431, -2492), (-3460, -3740, -2905)), 3, 6, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0313 : BasePool := (.node gPool2p62_pool62_part_0311
    gPool2p62_pool62_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0314 : BasePool := (.node gPool2p62_pool62_part_0310
    gPool2p62_pool62_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0315 : BasePool := (.node gPool2p62_pool62_part_0307
    gPool2p62_pool62_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0316 : BasePool := (.node gPool2p62_pool62_part_0300
    gPool2p62_pool62_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0317 : BasePool := (.node gPool2p62_pool62_part_0285
    gPool2p62_pool62_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0318 : BasePool := (.leaf ⟨((-865, 1948, -5464), (4580,
    -3161, -1852), (-3560, -4540,
    -1055)), 3, 6, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0319 : BasePool := (.leaf ⟨((-4505, -3532, 1276), (-340,
    -1601, -5632), (3740, -4400,
    1025)), 3, 6, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0320 : BasePool := (.node gPool2p62_pool62_part_0318
    gPool2p62_pool62_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0321 : BasePool := (.leaf ⟨((-3017, 4256, -2680), (-544,
    -3383, -4760), (-5000,
    -2200, 2135)), 4, 4, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0322 : BasePool := (.leaf ⟨((65, -2240, -5420), (-5360,
    2177, -964), (2380, 4964,
    -2023)), 4, 5, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0323 : BasePool := (.node gPool2p62_pool62_part_0321
    gPool2p62_pool62_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0324 : BasePool := (.node gPool2p62_pool62_part_0320
    gPool2p62_pool62_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0325 : BasePool := (.leaf ⟨((3097, -3196, -3820), (4604,
    3553, 760),
    (1900, -3400, 4385)), 4, 4, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0326 : BasePool := (.leaf ⟨((-1313, 40, 5716), (5240,
    -2335,
    1220), (2284,
    5380, 487)), 1, 2, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0327 : BasePool := (.node gPool2p62_pool62_part_0325
    gPool2p62_pool62_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0328 : BasePool := (.leaf ⟨((-1601, -4400, -3532),
    (-5632,
    1025, 1276),
    (-340, 3740, -4505)), 2, 3, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0329 : BasePool := (.leaf ⟨((-935, 4420, -3740), (548,
    3839,
    4400), (5764,
    352, -1025)), 1, 1, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0330 : BasePool := (.node gPool2p62_pool62_part_0328
    gPool2p62_pool62_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0331 : BasePool := (.node gPool2p62_pool62_part_0327
    gPool2p62_pool62_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0332 : BasePool := (.node gPool2p62_pool62_part_0324
    gPool2p62_pool62_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0333 : BasePool := (.leaf ⟨((-2335, 3260, 4280), (-4924,
    -3175, -268), (2168, -3700, 4001)), 1, 3, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0334 : BasePool := (.leaf ⟨((4897, 1496, 2860), (1496,
    3553,
    -4420), (-2860, 4420, 2585)), 3, 1, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0335 : BasePool := (.node gPool2p62_pool62_part_0333
    gPool2p62_pool62_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0336 : BasePool := (.leaf ⟨((-1207, 3400, -4624), (-4280,
    2615, 3040), (3824, 4000, 1943)), 3, 3, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0337 : BasePool := (.leaf ⟨((2497, 704, 5260), (5296,
    -703,
    -2420), (340, 5780, -935)), 3, 4, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0338 : BasePool := (.node gPool2p62_pool62_part_0336
    gPool2p62_pool62_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0339 : BasePool := (.node gPool2p62_pool62_part_0335
    gPool2p62_pool62_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0340 : BasePool := (.leaf ⟨((-3545, -436, -4652), (4660,
    95, -3560), (340, -5848, 289)), 3, 6, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0341 : BasePool := (.leaf ⟨((-2465, 140, -5320), (5236,
    -985,
    -2452), (-952, -5780, 289)), 4, 2, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0342 : BasePool := (.node gPool2p62_pool62_part_0340
    gPool2p62_pool62_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0343 : BasePool := (.leaf ⟨((1025, -5764, -352), (-3740,
    -935,
    4420), (-4400, -548, -3839)), 1, 5, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0344 : BasePool := (.leaf ⟨((-1847, -5096, -2240),
    (-3304,
    2903,
    -3880), (4480, 40, -3785)), 1, 1, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0345 : BasePool := (.node gPool2p62_pool62_part_0343
    gPool2p62_pool62_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0346 : BasePool := (.node gPool2p62_pool62_part_0342
    gPool2p62_pool62_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0347 : BasePool := (.node gPool2p62_pool62_part_0339
    gPool2p62_pool62_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0348 : BasePool := (.node gPool2p62_pool62_part_0332
    gPool2p62_pool62_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0349 : BasePool := (.leaf ⟨((1943,
    -2320, 5024), (-5360, 535, 2320), (-1376, -5360, -1943)), 1, 2, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0350 : BasePool := (.leaf ⟨((2201, -1060,
    -5332), (4868, 2945, 1424), (2420, -4960, 1985)), 1, 2, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0351 : BasePool := (.node gPool2p62_pool62_part_0349
    gPool2p62_pool62_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0352 : BasePool := (.leaf ⟨((-3913,
    -1720, 4016), (3640, -4265, 1720), (2416, 3640, 3913)), 1, 2, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0353 : BasePool := (.leaf ⟨((-4903, 2804,
    1580), (-1396, -4447, 3560), (2900, 2600, 4385)), 1, 4, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0354 : BasePool := (.node gPool2p62_pool62_part_0352
    gPool2p62_pool62_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0355 : BasePool := (.node gPool2p62_pool62_part_0351
    gPool2p62_pool62_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0356 : BasePool := (.leaf ⟨((-457, -520, 5824), (-520,
    -5815, -560), (5824, -560, 407)), 2, 2, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0357 : BasePool := (.leaf ⟨((95,
    4940, 3160), (-5644, 935, -1292), (-1592, -3020, 4769)), 2, 2, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0358 : BasePool := (.node gPool2p62_pool62_part_0356
    gPool2p62_pool62_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0359 : BasePool := (.leaf ⟨((599,
    -5800, -632), (-1768, 425, -5576), (5560, 760, -1705)), 2, 3, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0360 : BasePool := (.leaf ⟨((-3553, 4504,
    1220), (-1496, 353, -5660), (-4420, -3740, 935)), 3, 4, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0361 : BasePool := (.node gPool2p62_pool62_part_0359
    gPool2p62_pool62_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0362 : BasePool := (.node gPool2p62_pool62_part_0358
    gPool2p62_pool62_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0363 : BasePool := (.node gPool2p62_pool62_part_0355
    gPool2p62_pool62_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0364 : BasePool := (.leaf ⟨((-425, -2872, -5096), (3400,
    -4279, 2128), (-4760, -2800, 1975)), 3, 5, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0365 : BasePool := (.leaf ⟨((-1591, -712, -5600), (-5320,
    2135, 1240), (1888, 5416, -1225)), 2, 4, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0366 : BasePool := (.node gPool2p62_pool62_part_0364
    gPool2p62_pool62_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0367 : BasePool := (.leaf ⟨((5665, -1388, -616), (-980,
    -5159, 2612), (-1160, -2420, -5215)), 2, 6, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0368 : BasePool := (.leaf ⟨((2497, -340, 5296), (5260,
    935,
    -2420), (-704, 5780, 703)), 3, 2, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0369 : BasePool := (.node gPool2p62_pool62_part_0367
    gPool2p62_pool62_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0370 : BasePool := (.node gPool2p62_pool62_part_0366
    gPool2p62_pool62_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0371 : BasePool := (.leaf ⟨((4505, 2788, -2516), (-3140,
    641, -4912), (-2060, 5120, 1985)), 4, 5, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0372 : BasePool := (.leaf ⟨((3097, -4604, 1900), (-3196,
    -3553, -3400), (3820, 760, -4385)), 1, 1, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0373 : BasePool := (.node gPool2p62_pool62_part_0371
    gPool2p62_pool62_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0374 : BasePool := (.leaf ⟨((1129, -5600, 1328), (5728,
    1225, 296), (-560, 1240, 5705)), 2, 3, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0375 : BasePool := (.leaf ⟨((-2615, -4792, -2144),
    (-1720,
    -1481, 5408), (-4960, 3040, -745)), 3, 6, 6,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0376 : BasePool := (.node gPool2p62_pool62_part_0374
    gPool2p62_pool62_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0377 : BasePool := (.node gPool2p62_pool62_part_0373
    gPool2p62_pool62_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0378 : BasePool := (.node gPool2p62_pool62_part_0370
    gPool2p62_pool62_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0379 : BasePool := (.node gPool2p62_pool62_part_0363
    gPool2p62_pool62_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0380 : BasePool := (.node gPool2p62_pool62_part_0348
    gPool2p62_pool62_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0381 : BasePool := (.node gPool2p62_pool62_part_0317
    gPool2p62_pool62_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0382 : BasePool := (.leaf ⟨((1591, 1888, 5320), (-5600,
    1225, 1240), (-712, -5416, 2135)), 1, 1, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0383 : BasePool := (.leaf ⟨((641, -2788, 5120), (-3140,
    -4505,
    -2060), (4912, -2516, -1985)), 1, 4, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0384 : BasePool := (.node gPool2p62_pool62_part_0382
    gPool2p62_pool62_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0385 : BasePool := (.leaf ⟨((95, 52, 5864), (-4940, 3161,
    52), (-3160, -4940, 95)), 3, 6, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0386 : BasePool := (.leaf ⟨((-457, 1760, 5576), (2720,
    5015,
    -1360),
    (-5176, 2480, -1207)), 1, 3, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0387 : BasePool := (.node gPool2p62_pool62_part_0385
    gPool2p62_pool62_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0388 : BasePool := (.node gPool2p62_pool62_part_0384
    gPool2p62_pool62_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0389 : BasePool := (.leaf ⟨((3745, -4340, 1240), (3596,
    1895, -4228), (2728, 3460, 3871)), 1, 3, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0390 : BasePool := (.leaf ⟨((-5065, -2560, -1480), (2560,
    -2327, -4736), (1480, -4736, 3127)), 1, 5, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0391 : BasePool := (.node gPool2p62_pool62_part_0389
    gPool2p62_pool62_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0392 : BasePool := (.leaf ⟨((-935, -548, 5764),
    (-4420, 3839, -352), (-3740, -4400, -1025)), 1, 6, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0393 : BasePool := (.leaf ⟨((4033, -140, 4256),
    (-980, -5735, 740), (4144, -1220, -3967)), 2, 3, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0394 : BasePool := (.node gPool2p62_pool62_part_0392
    gPool2p62_pool62_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0395 : BasePool := (.node gPool2p62_pool62_part_0391
    gPool2p62_pool62_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0396 : BasePool := (.node gPool2p62_pool62_part_0388
    gPool2p62_pool62_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0397 : BasePool := (.leaf ⟨((2903, -3304, 3880), (-5096,
    -1847, 2240), (-40, -4480, -3785)), 2, 4, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0398 : BasePool := (.leaf ⟨((-1313, -2284, -5240), (5716,
    -487, -1220), (40, -5380, 2335)), 3, 1, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0399 : BasePool := (.node gPool2p62_pool62_part_0397
    gPool2p62_pool62_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0400 : BasePool := (.leaf ⟨((1151, 5380, -2032), (-4132,
    2215, 3524), (4000, 740, 4225)), 3, 2, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0401 : BasePool := (.leaf ⟨((4169,
    -2000, 3608), (208, 5225, 2656), (-4120, -1760, 3785)), 3, 3, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0402 : BasePool := (.node gPool2p62_pool62_part_0400
    gPool2p62_pool62_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0403 : BasePool := (.node gPool2p62_pool62_part_0399
    gPool2p62_pool62_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0404 : BasePool := (.leaf ⟨((2945, -4868, 1424), (1060,
    2201, 5332), (-4960, -2420, 1985)), 3, 6, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0405 : BasePool := (.leaf ⟨((3145, 2072, -4496), (4760,
    -2729, 2072), (-1360, -4760, -3145)), 3, 6, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0406 : BasePool := (.node gPool2p62_pool62_part_0404
    gPool2p62_pool62_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0407 : BasePool := (.leaf ⟨((1865, 3400, 4400), (1480,
    -4777, 3064), (5360, 136, -2377)), 3, 5, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0408 : BasePool := (.leaf ⟨((4825, -3260, -700), (-3164,
    -4865, 848), (-1052, -320, -5761)), 2, 2, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0409 : BasePool := (.node gPool2p62_pool62_part_0407
    gPool2p62_pool62_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0410 : BasePool := (.node gPool2p62_pool62_part_0406
    gPool2p62_pool62_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0411 : BasePool := (.node gPool2p62_pool62_part_0403
    gPool2p62_pool62_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0412 : BasePool := (.node gPool2p62_pool62_part_0396
    gPool2p62_pool62_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0413 : BasePool := (.leaf ⟨((3145, -4840, -1040), (1768,
    2249, -5120), (4624, 2432, 2665)),
    3, 1, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0414 : BasePool := (.leaf ⟨((3415, -1064, 4648), (4760,
    425,
    -3400), (280, 5752, 1111)), 1, 5, 8,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0415 : BasePool := (.node gPool2p62_pool62_part_0413
    gPool2p62_pool62_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0416 : BasePool := (.leaf ⟨((-2663, 3460, -3916), (-3260,
    2335, 4280), (4084, 4120, 863)), 2, 3, 10,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0417 : BasePool := (.leaf ⟨((3415, -280, -4760), (280,
    -5833, 544), (-4760, -544, -3383)), 3, 6, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0418 : BasePool := (.node gPool2p62_pool62_part_0416
    gPool2p62_pool62_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0419 : BasePool := (.node gPool2p62_pool62_part_0415
    gPool2p62_pool62_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0420 : BasePool := (.leaf ⟨((-2135, 5000, 2200), (-2680,
    -3017, 4256), (4760, 544, 3383)), 3, 6, 9,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0421 : BasePool := (.leaf ⟨((-2905, 524, 5068), (-2060,
    5215, -1720), (-4660, -2632, -2399)), 2, 6, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0422 : BasePool := (.node gPool2p62_pool62_part_0420
    gPool2p62_pool62_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0423 : BasePool := (.leaf ⟨((-407, 560, 5824), (-560,
    -5815,
    520), (5824, -520, 457)), 3, 2, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0424 : BasePool := (.leaf ⟨((2945, 4, 5072), (1060, 5735,
    -620), (-4960, 1228, 2879)), 3, 5, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0425 : BasePool := (.node gPool2p62_pool62_part_0423
    gPool2p62_pool62_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0426 : BasePool := (.node gPool2p62_pool62_part_0422
    gPool2p62_pool62_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0427 : BasePool := (.node gPool2p62_pool62_part_0419
    gPool2p62_pool62_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0428 : BasePool := (.leaf ⟨((-415, 2212, -5416), (-1820,
    -5209, -1988), (-5560, 1540, 1055)), 3, 6,
    16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0429 : BasePool := (.leaf ⟨((935, 2140, 5380), (3196,
    -4735,
    1328), (4828, 2720, -1921)), 4, 2, 17,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0430 : BasePool := (.node gPool2p62_pool62_part_0428
    gPool2p62_pool62_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0431 : BasePool := (.leaf ⟨((3145, 3248, 3736), (1360,
    3689,
    -4352), (-4760, 3200, 1225)), 3, 6, 17,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0432 : BasePool := (.leaf ⟨((5687, 1216, -760), (1216,
    -5737, -80), (-760, -80, -5815)), 3, 1, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0433 : BasePool := (.node gPool2p62_pool62_part_0431
    gPool2p62_pool62_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0434 : BasePool := (.node gPool2p62_pool62_part_0430
    gPool2p62_pool62_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0435 : BasePool := (.leaf ⟨((4505, 3740, -340), (1892,
    -2719, -4840), (-3244, 3608, -3295)), 1, 1,
    15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0436 : BasePool := (.leaf ⟨((4895, 2840, -1540), (-2056,
    4895, 2492), (2492, -1540, 5081)), 1, 2, 13,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0437 : BasePool := (.node gPool2p62_pool62_part_0435
    gPool2p62_pool62_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0438 : BasePool := (.leaf ⟨((-4249, -2380, 3268), (-2732,
    5185, 224), (-2980, -1360, -4865)), 2, 2,
    3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0439 : BasePool := (.leaf ⟨((-5785, -220, 940), (388,
    -5759,
    1040), (884, 1088, 5695)), 2, 4, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0440 : BasePool := (.node gPool2p62_pool62_part_0438
    gPool2p62_pool62_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0441 : BasePool := (.node gPool2p62_pool62_part_0437
    gPool2p62_pool62_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0442 : BasePool := (.node gPool2p62_pool62_part_0434
    gPool2p62_pool62_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0443 : BasePool := (.node gPool2p62_pool62_part_0427
    gPool2p62_pool62_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0444 : BasePool := (.node gPool2p62_pool62_part_0412
    gPool2p62_pool62_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0445 : BasePool := (.leaf ⟨((-4183, -2056, -3560),
    (-3656,
    4183, 1880), (1880,
    3560, -4265)), 2, 4, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0446 : BasePool := (.leaf ⟨((5215, 1240, -2380), (-1720,
    5537, -884), (2060, 1484,
    5287)), 2, 5, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0447 : BasePool := (.node gPool2p62_pool62_part_0445
    gPool2p62_pool62_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0448 : BasePool := (.leaf ⟨((-4385, -2600, 2900), (520,
    3937, 4316), (-3860, 3484,
    -2713)), 2, 5, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0449 : BasePool := (.leaf ⟨((-5441, 80, 2188), (-1088,
    -5185, -2516), (1900, -2740,
    4825)), 3, 3, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0450 : BasePool := (.node gPool2p62_pool62_part_0448
    gPool2p62_pool62_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0451 : BasePool := (.node gPool2p62_pool62_part_0447
    gPool2p62_pool62_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0452 : BasePool := (.leaf ⟨((-5185, -2240, 1580), (-1360,
    -833, -5644),
    (2380, -5356, 217)), 3, 5, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0453 : BasePool := (.leaf ⟨((4769, -308, 3400), (-2420,
    3815, 3740), (-2408,
    -4444, 2975)), 4, 1, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0454 : BasePool := (.node gPool2p62_pool62_part_0452
    gPool2p62_pool62_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0455 : BasePool := (.leaf ⟨((473, 5164, 2740), (5836,
    -577,
    80), (340, 2720,
    -5185)), 4, 1, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0456 : BasePool := (.leaf ⟨((4967, -1460, -2756), (-2860,
    -65, -5120), (1244, 5680,
    -767)), 4, 3, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0457 : BasePool := (.node gPool2p62_pool62_part_0455
    gPool2p62_pool62_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0458 : BasePool := (.node gPool2p62_pool62_part_0454
    gPool2p62_pool62_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0459 : BasePool := (.node gPool2p62_pool62_part_0451
    gPool2p62_pool62_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0460 : BasePool := (.leaf ⟨((-4961, -548, -3080), (2980,
    -2585,
    -4340), (-952, -5236, 2465)), 1, 1, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0461 : BasePool := (.leaf ⟨((1255, -5540, -1460), (388,
    -1409,
    5680), (-5716, -1312, 65)), 1, 4, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0462 : BasePool := (.node gPool2p62_pool62_part_0460
    gPool2p62_pool62_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0463 : BasePool := (.leaf ⟨((-3553, 4604, -760), (-3196,
    -3097,
    -3820), (-3400, -1900, 4385)), 1, 4, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0464 : BasePool := (.leaf ⟨((439, -752, -5800), (80,
    -5815,
    760),
    (-5848, -136, -425)), 2, 4, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0465 : BasePool := (.node gPool2p62_pool62_part_0463
    gPool2p62_pool62_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0466 : BasePool := (.node gPool2p62_pool62_part_0462
    gPool2p62_pool62_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0467 : BasePool := (.leaf ⟨((5665, -1480, 340), (1480,
    5087,
    -2516), (340, 2516, 5287)), 3, 6, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0468 : BasePool := (.leaf ⟨((4505, 1460, 3460), (-1972,
    -3679, 4120),
    (3196, -4328, -2335)), 2, 4, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0469 : BasePool := (.node gPool2p62_pool62_part_0467
    gPool2p62_pool62_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0470 : BasePool := (.leaf ⟨((3425, -4216, 2212), (4760,
    2975,
    -1700), (100, 2788, 5159)), 2, 5, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0471 : BasePool := (.leaf ⟨((3415, 2632, -3976), (-3080,
    4951, 632),
    (3640, 1720, 4265)), 2, 6, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0472 : BasePool := (.node gPool2p62_pool62_part_0470
    gPool2p62_pool62_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0473 : BasePool := (.node gPool2p62_pool62_part_0469
    gPool2p62_pool62_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0474 : BasePool := (.node gPool2p62_pool62_part_0466
    gPool2p62_pool62_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0475 : BasePool := (.node gPool2p62_pool62_part_0459
    gPool2p62_pool62_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0476 : BasePool := (.leaf ⟨((3169, 4792,
    -1180), (1480, 415, 5660), (4708, -3356, -985)), 2, 1, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0477 : BasePool := (.leaf ⟨((3145, 1040, 4840),
    (-4624, 2665, 2432), (-1768, -5120, 2249)), 3, 3, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0478 : BasePool := (.node gPool2p62_pool62_part_0476
    gPool2p62_pool62_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0479 : BasePool := (.leaf ⟨((919, 80, -5792),
    (2992, 5015, 544), (4960, -3040, 745)), 3, 3, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0480 : BasePool := (.leaf ⟨((5863, -116, -100), (116,
    863,
    5800), (-100, -5800, 865)), 2, 1, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0481 : BasePool := (.node gPool2p62_pool62_part_0479
    gPool2p62_pool62_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0482 : BasePool := (.node gPool2p62_pool62_part_0478
    gPool2p62_pool62_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0483 : BasePool := (.leaf ⟨((4289, 620, 3952), (-52,
    -5785, 964), (4000, -740, -4225)), 2, 2, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0484 : BasePool := (.leaf ⟨((1369, -1508, 5500), (-5380,
    1535,
    1760), (-1892, -5456, -1025)), 1, 1, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0485 : BasePool := (.node gPool2p62_pool62_part_0483
    gPool2p62_pool62_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0486 : BasePool := (.leaf ⟨((-3545, 4660, -340), (-436,
    95,
    5848), (4652, 3560, 289)), 2, 3, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0487 : BasePool := (.leaf ⟨((5687, 760, -1216), (760,
    -5815,
    -80),
    (-1216, -80, -5737)), 3, 3, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0488 : BasePool := (.node gPool2p62_pool62_part_0486
    gPool2p62_pool62_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0489 : BasePool := (.node gPool2p62_pool62_part_0485
    gPool2p62_pool62_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0490 : BasePool := (.node gPool2p62_pool62_part_0482
    gPool2p62_pool62_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0491 : BasePool := (.leaf ⟨((-3895, 3040, 3160),
    (4384, 2615, 2888), (88, 4280, -4009)), 4, 3, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0492 : BasePool := (.leaf ⟨((4169, -4120, 208), (-3608,
    -3785, -2656), (2000, 1760, -5225)), 2, 3, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0493 : BasePool := (.node gPool2p62_pool62_part_0491
    gPool2p62_pool62_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0494 : BasePool := (.leaf ⟨((4951, 2632, -1720),
    (-3080, 3415, -3640), (-632, 3976, 4265)), 2, 4, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0495 : BasePool := (.leaf ⟨((-3913, 1720, 4016), (-3640,
    -4265, -1720), (2416, -3640, 3913)), 3, 2, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0496 : BasePool := (.node gPool2p62_pool62_part_0494
    gPool2p62_pool62_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0497 : BasePool := (.node gPool2p62_pool62_part_0493
    gPool2p62_pool62_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0498 : BasePool := (.leaf ⟨((3145, 3560,
    -3440), (-3944, 4265, 808), (2992, 1880, 4681)), 3, 2, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0499 : BasePool := (.leaf ⟨((-5785, 940, -220),
    (884, 5695, 1088), (388, 1040, -5759)), 3, 3, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0500 : BasePool := (.node gPool2p62_pool62_part_0498
    gPool2p62_pool62_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0501 : BasePool := (.leaf ⟨((-1895, -3052, 4636),
    (-4340, -2239, -3248), (3460, -4480, -1535)), 3, 6, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0502 : BasePool := (.leaf ⟨((-3041, 4988, -520),
    (-3580, -2585, -3860), (-3512, -1684, 4385)), 4, 4, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0503 : BasePool := (.node gPool2p62_pool62_part_0501
    gPool2p62_pool62_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0504 : BasePool := (.node gPool2p62_pool62_part_0500
    gPool2p62_pool62_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0505 : BasePool := (.node gPool2p62_pool62_part_0497
    gPool2p62_pool62_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0506 : BasePool := (.node gPool2p62_pool62_part_0490
    gPool2p62_pool62_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0507 : BasePool := (.node gPool2p62_pool62_part_0475
    gPool2p62_pool62_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0508 : BasePool := (.node gPool2p62_pool62_part_0444
    gPool2p62_pool62_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0509 : BasePool := (.node gPool2p62_pool62_part_0381
    gPool2p62_pool62_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p62_pool62_part_0510 : BasePool := (.node gPool2p62_pool62_part_0254
    gPool2p62_pool62_part_0509)

/-- Generated certificate root. -/
noncomputable def pool62 : BasePool := gPool2p62_pool62_part_0510

theorem pool62_ok : poolValid 17 23 dirs17 dirs23 pool62 = true := by
  decide +kernel

end Sun273568.Quad.Geo2
