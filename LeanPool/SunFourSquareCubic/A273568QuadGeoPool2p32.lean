/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable2

/-! # Quad Geo Pool2p32 -/

@[expose] public section

namespace Sun273568.Quad.Geo2
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool32` for the quad geo pool2p32 case. -/
noncomputable abbrev gPool2p32_pool32_part_0000 : BasePool := (.leaf ⟨((-4375, 128, -3904), (3200,
    3479, -3472), (2240, -4720, -2665)), 1, 6, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0001 : BasePool := (.leaf ⟨((1975, 2800, 4760), (2128,
    4279,
    -3400), (-5096, 2872, 425)), 2, 1, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0002 : BasePool := (.node gPool2p32_pool32_part_0000
    gPool2p32_pool32_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0003 : BasePool := (.leaf ⟨((-2719, 3608, -3740), (-4840,
    -3295, 340), (-1892, 3244, 4505)), 2, 1, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0004 : BasePool := (.leaf ⟨((-5407, -1276, -1880), (1724,
    857,
    -5540), (1480, -5660, -415)), 2, 1, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0005 : BasePool := (.node gPool2p32_pool32_part_0003
    gPool2p32_pool32_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0006 : BasePool := (.node gPool2p32_pool32_part_0002
    gPool2p32_pool32_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0007 : BasePool := (.leaf ⟨((-415, 1880, -5540),
    (5848, 289, -340), (164, -5548, -1895)), 2, 1, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0008 : BasePool := (.leaf ⟨((5479, 1372, 1580), (-700,
    5375, -2240), (-1972, 1904, 5185)), 2, 1, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0009 : BasePool := (.node gPool2p32_pool32_part_0007
    gPool2p32_pool32_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0010 : BasePool := (.leaf ⟨((745, 4960, -3040),
    (-5792, 919, 80), (544, 2992, 5015)), 2, 1, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0011 : BasePool := (.leaf ⟨((3553, -1496, -4420), (-1496,
    4897, -2860), (4420, 2860, 2585)), 2, 1, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0012 : BasePool := (.node gPool2p32_pool32_part_0010
    gPool2p32_pool32_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0013 : BasePool := (.node gPool2p32_pool32_part_0009
    gPool2p32_pool32_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0014 : BasePool := (.node gPool2p32_pool32_part_0006
    gPool2p32_pool32_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0015 : BasePool := (.leaf ⟨((-1207, 824,
    5680), (-5576, 1207, -1360), (-1360, -5680, 535)), 2, 1, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0016 : BasePool := (.leaf ⟨((2137, 2380, 4916),
    (4340, 2465, -3080), (-3316, 4760, -863)), 2, 2, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0017 : BasePool := (.node gPool2p32_pool32_part_0015
    gPool2p32_pool32_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0018 : BasePool := (.leaf ⟨((2791, 4660, -2212),
    (-5012, 1855, -2416), (-1220, 3040, 4865)), 2, 2, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0019 : BasePool := (.leaf ⟨((-2657, -740, -5176), (220,
    5785, -940), (5224, -620, -2593)), 2, 2, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0020 : BasePool := (.node gPool2p32_pool32_part_0018
    gPool2p32_pool32_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0021 : BasePool := (.node gPool2p32_pool32_part_0017
    gPool2p32_pool32_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0022 : BasePool := (.leaf ⟨((4063, 340, -4216),
    (620, 5735, 1060), (4184, -1180, 3937)), 2, 2, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0023 : BasePool := (.leaf ⟨((3239, -3820, 3052), (-2252,
    -4415, -3136), (4340, 560, -3905)), 2, 2, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0024 : BasePool := (.node gPool2p32_pool32_part_0022
    gPool2p32_pool32_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0025 : BasePool := (.leaf ⟨((2903, -40, -5096), (3880,
    -3785, 2240), (-3304, -4480, -1847)), 2, 2, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0026 : BasePool := (.leaf ⟨((-5471, 1720, -1228), (-1528,
    -865, 5596), (1460, 5540, 1255)), 2, 2, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0027 : BasePool := (.node gPool2p32_pool32_part_0025
    gPool2p32_pool32_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0028 : BasePool := (.node gPool2p32_pool32_part_0024
    gPool2p32_pool32_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0029 : BasePool := (.node gPool2p32_pool32_part_0021
    gPool2p32_pool32_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0030 : BasePool := (.node gPool2p32_pool32_part_0014
    gPool2p32_pool32_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0031 : BasePool := (.leaf ⟨((2303, -4480, 3004), (5360,
    1535, -1820), (604, 3460, 4697)), 2, 2, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0032 : BasePool := (.leaf ⟨((1705,
    760, -5560), (-5576, -425, -1768), (-632, 5800, 599)), 2, 2, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0033 : BasePool := (.node gPool2p32_pool32_part_0031
    gPool2p32_pool32_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0034 : BasePool := (.leaf ⟨((-95,
    -3560, -4660), (-2056, 4385, -3308), (5492, 1580, -1319)), 2, 2, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0035 : BasePool := (.leaf ⟨((-3545,
    -3140, -3460), (-3524, -1055, 4568), (-3068, 4840, -1249)), 2, 2, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0036 : BasePool := (.node gPool2p32_pool32_part_0034
    gPool2p32_pool32_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0037 : BasePool := (.node gPool2p32_pool32_part_0033
    gPool2p32_pool32_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0038 : BasePool := (.leaf ⟨((2839, -2720, 4352), (-352,
    -5065, -2936), (5120, 1160, -2615)), 2, 2, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0039 : BasePool := (.leaf ⟨((479, -1900, -5528), (-3028,
    -4825, 1396), (-5000, 2740, -1375)), 2, 2, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0040 : BasePool := (.node gPool2p32_pool32_part_0038
    gPool2p32_pool32_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0041 : BasePool := (.leaf ⟨((1855, 3040, -4660), (-2416,
    4865, 2212), (5012, 1220, 2791)), 2, 2, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0042 : BasePool := (.leaf ⟨((2201, -3820, 3868), (2732,
    4385, 2776), (-4700, 760, 3425)), 2, 2, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0043 : BasePool := (.node gPool2p32_pool32_part_0041
    gPool2p32_pool32_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0044 : BasePool := (.node gPool2p32_pool32_part_0040
    gPool2p32_pool32_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0045 : BasePool := (.node gPool2p32_pool32_part_0037
    gPool2p32_pool32_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0046 : BasePool := (.leaf ⟨((-5705, 40, -1360), (-1112,
    3241, 4760), (784, 4888, -3145)), 2,
    4, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0047 : BasePool := (.leaf ⟨((-3455, 4540, -1360), (4708,
    3481, -340), (544, -1292, -5695)), 2, 4, 4,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0048 : BasePool := (.node gPool2p32_pool32_part_0046
    gPool2p32_pool32_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0049 : BasePool := (.leaf ⟨((2905, 3460, 3740), (-1148,
    4639, -3400), (-4964, 952, 2975)), 2, 4, 4,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0050 : BasePool := (.leaf ⟨((3713, -4384, 1180), (-16,
    -1537, -5660), (4540, 3580, -985)), 2, 4, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0051 : BasePool := (.node gPool2p32_pool32_part_0049
    gPool2p32_pool32_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0052 : BasePool := (.node gPool2p32_pool32_part_0048
    gPool2p32_pool32_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0053 : BasePool := (.leaf ⟨((473, -5164, 2740), (-5836,
    -577, -80), (340, -2720, -5185)), 2, 4, 10,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0054 : BasePool := (.leaf ⟨((-2585, -1820, 4940), (-5252,
    511, -2560), (364, -5552, -1855)), 2, 4, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0055 : BasePool := (.node gPool2p32_pool32_part_0053
    gPool2p32_pool32_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0056 : BasePool := (.leaf ⟨((2975, 1700, -4760), (-1948,
    -4711, -2900), (-4664, 3052, -1825)), 2, 4, 15,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0057 : BasePool := (.leaf ⟨((-1921, 1328, 5380), (-2720,
    4735, -2140), (-4828, -3196, -935)), 2, 4, 18,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0058 : BasePool := (.node gPool2p32_pool32_part_0056
    gPool2p32_pool32_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0059 : BasePool := (.node gPool2p32_pool32_part_0055
    gPool2p32_pool32_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0060 : BasePool := (.node gPool2p32_pool32_part_0052
    gPool2p32_pool32_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0061 : BasePool := (.node gPool2p32_pool32_part_0045
    gPool2p32_pool32_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0062 : BasePool := (.node gPool2p32_pool32_part_0030
    gPool2p32_pool32_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0063 : BasePool := (.leaf ⟨((-5065, 1160, -2720), (-1160,
    4183,
    3944), (2720, 3944, -3383)), 2, 5, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0064 : BasePool := (.leaf ⟨((3895, -536, 4352), (3560,
    3785,
    -2720),
    (-2560, 4448, 2839)), 2, 5, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0065 : BasePool := (.node gPool2p32_pool32_part_0063
    gPool2p32_pool32_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0066 : BasePool := (.leaf ⟨((2975, 1496, 4828), (1240,
    5215,
    -2380),
    (-4900, 2228, 2329)), 2, 5, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0067 : BasePool := (.leaf ⟨((-4225, 3644, -1808), (-3740,
    -4505, -340),
    (-1600, 908, 5569)), 2, 5, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0068 : BasePool := (.node gPool2p32_pool32_part_0066
    gPool2p32_pool32_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0069 : BasePool := (.node gPool2p32_pool32_part_0065
    gPool2p32_pool32_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0070 : BasePool := (.leaf ⟨((-5695, -544, -1292), (-1040,
    -1985, 5420), (-940, 5492, 1831)), 2, 5, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0071 : BasePool := (.leaf ⟨((5665, 616, 1388), (1160,
    -5215,
    -2420), (980, 2612, -5159)), 2, 5, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0072 : BasePool := (.node gPool2p32_pool32_part_0070
    gPool2p32_pool32_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0073 : BasePool := (.leaf ⟨((3145, -4496, 2072), (-1360,
    -3145, -4760), (4760, 2072, -2729)), 2, 5, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0074 : BasePool := (.leaf ⟨((-2975, -2408, -4444), (3400,
    -4769, 308), (-3740, -2420, 3815)), 2, 5, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0075 : BasePool := (.node gPool2p32_pool32_part_0073
    gPool2p32_pool32_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0076 : BasePool := (.node gPool2p32_pool32_part_0072
    gPool2p32_pool32_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0077 : BasePool := (.node gPool2p32_pool32_part_0069
    gPool2p32_pool32_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0078 : BasePool := (.leaf ⟨((935,
    -3796, 4372), (340, -4385, -3880), (5780, 872, -479)), 2, 5, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0079 : BasePool := (.leaf ⟨((935, 2420,
    5260), (-5780, 703, 704), (-340, -5296, 2497)), 2, 5, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0080 : BasePool := (.node gPool2p32_pool32_part_0078
    gPool2p32_pool32_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0081 : BasePool := (.leaf ⟨((-2975, 952,
    4964), (-5000, 289, -3052), (-740, -5780, 665)), 2, 6, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0082 : BasePool := (.leaf ⟨((2615, 4352, -2936),
    (-5120, 2839, -352), (1160, 2720, 5065)), 2, 6, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0083 : BasePool := (.node gPool2p32_pool32_part_0081
    gPool2p32_pool32_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0084 : BasePool := (.node gPool2p32_pool32_part_0080
    gPool2p32_pool32_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0085 : BasePool := (.leaf ⟨((-425, 136,
    -5848), (-5240, -2615, 320), (-2600, 5248, 311)), 2, 6, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0086 : BasePool := (.leaf ⟨((1825, 5176, -2068),
    (-5240, 2335, 1220), (1900, 1468, 5351)), 2, 6, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0087 : BasePool := (.node gPool2p32_pool32_part_0085
    gPool2p32_pool32_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0088 : BasePool := (.leaf ⟨((-4505, 3748, 236),
    (3740, 4511, -248), (-340, -40, -5855)), 2, 6, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0089 : BasePool := (.leaf ⟨((-1129, -5072, 2720), (-5680,
    535, -1360), (928, -2896, -5015)), 3, 1, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0090 : BasePool := (.node gPool2p32_pool32_part_0088
    gPool2p32_pool32_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0091 : BasePool := (.node gPool2p32_pool32_part_0087
    gPool2p32_pool32_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0092 : BasePool := (.node gPool2p32_pool32_part_0084
    gPool2p32_pool32_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0093 : BasePool := (.node gPool2p32_pool32_part_0077
    gPool2p32_pool32_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0094 : BasePool := (.leaf ⟨((-3839, -352, 4420), (4400,
    -1025, 3740), (548, 5764, 935)), 3, 1, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0095 : BasePool := (.leaf ⟨((-1255,
    -3740, 4340), (-5308, 2431, 560), (-2156, -3808, -3905)), 3, 1, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0096 : BasePool := (.node gPool2p32_pool32_part_0094
    gPool2p32_pool32_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0097 : BasePool := (.leaf ⟨((4609, -2788, 2320), (3460,
    4505, -1460), (-1088, 2516, 5185)), 3, 1, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0098 : BasePool := (.leaf ⟨((-2273, 536, 5380), (2936,
    5023,
    740), (-4540, 2980, -2215)), 3, 1, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0099 : BasePool := (.node gPool2p32_pool32_part_0097
    gPool2p32_pool32_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0100 : BasePool := (.node gPool2p32_pool32_part_0096
    gPool2p32_pool32_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0101 : BasePool := (.leaf ⟨((415, -1480, -5660), (-4792,
    3169, -1180), (3356, 4708, -985)), 3, 1, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0102 : BasePool := (.leaf ⟨((-4825, 1900, -2740), (3028,
    479, -5000), (-1396, -5528, -1375)), 3, 1, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0103 : BasePool := (.node gPool2p32_pool32_part_0101
    gPool2p32_pool32_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0104 : BasePool := (.leaf ⟨((-5567, -556, -1760), (1844,
    -1433, -5380), (80, -5660, 1535)), 3, 1, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0105 : BasePool := (.leaf ⟨((2111, -752, 5420), (-2720,
    -5185, 340), (4748, -2636, -2215)), 3, 1, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0106 : BasePool := (.node gPool2p32_pool32_part_0104
    gPool2p32_pool32_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0107 : BasePool := (.node gPool2p32_pool32_part_0103
    gPool2p32_pool32_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0108 : BasePool := (.node gPool2p32_pool32_part_0100
    gPool2p32_pool32_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0109 : BasePool := (.leaf ⟨((-457, 2824, 5120), (5624,
    -1193, 1160), (1600, 5000, -2615)), 3, 1,
    11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0110 : BasePool := (.leaf ⟨((-1631, 392, 5620), (5560,
    1055,
    1540), (-908, 5756, -665)), 3, 1, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0111 : BasePool := (.node gPool2p32_pool32_part_0109
    gPool2p32_pool32_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0112 : BasePool := (.leaf ⟨((-1705, 760, -5560), (2168,
    5449, 80), (5176, -2032, -1865)), 3, 1, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0113 : BasePool := (.leaf ⟨((-1753, 1396, 5420), (5204,
    2497, 1040), (-2060, 5120, -1985)), 3, 1, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0114 : BasePool := (.node gPool2p32_pool32_part_0112
    gPool2p32_pool32_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0115 : BasePool := (.node gPool2p32_pool32_part_0111
    gPool2p32_pool32_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0116 : BasePool := (.leaf ⟨((1319, -3308, -4660), (1580,
    -4385, 3560), (-5492, -2056, -95)), 3, 1,
    13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0117 : BasePool := (.leaf ⟨((2719, -4708, 2200), (-220,
    -2585, -5260), (5192, 2356, -1375)), 3, 1, 13,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0118 : BasePool := (.node gPool2p32_pool32_part_0116
    gPool2p32_pool32_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0119 : BasePool := (.leaf ⟨((-1705, -2840, -4840), (3992,
    -4169, 1040), (-3944, -2992, 3145)), 3, 1,
    16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0120 : BasePool := (.leaf ⟨((-5287, 1684, -1900), (2516,
    4063, -3400), (340, -3880, -4385)), 3, 1, 18,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0121 : BasePool := (.node gPool2p32_pool32_part_0119
    gPool2p32_pool32_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0122 : BasePool := (.node gPool2p32_pool32_part_0118
    gPool2p32_pool32_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0123 : BasePool := (.node gPool2p32_pool32_part_0115
    gPool2p32_pool32_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0124 : BasePool := (.node gPool2p32_pool32_part_0108
    gPool2p32_pool32_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0125 : BasePool := (.node gPool2p32_pool32_part_0093
    gPool2p32_pool32_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0126 : BasePool := (.node gPool2p32_pool32_part_0062
    gPool2p32_pool32_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0127 : BasePool := (.leaf ⟨((5479, -700, 1972), (1372,
    5375,
    -1904), (-1580, 2240, 5185)), 3, 2, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0128 : BasePool := (.leaf ⟨((4249, 1700, -3668), (-3932,
    2975,
    -3176), (940, 4760, 3295)), 3, 2, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0129 : BasePool := (.node gPool2p32_pool32_part_0127
    gPool2p32_pool32_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0130 : BasePool := (.leaf ⟨((5609, -80, 1712), (-1712,
    -535,
    5584), (80, -5840, -535)), 3, 2, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0131 : BasePool := (.leaf ⟨((4769, -3020, 1592), (1292,
    -935, -5644),
    (3160, 4940, -95)), 3, 2, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0132 : BasePool := (.node gPool2p32_pool32_part_0130
    gPool2p32_pool32_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0133 : BasePool := (.node gPool2p32_pool32_part_0129
    gPool2p32_pool32_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0134 : BasePool := (.leaf ⟨((-3425, -760, -4700), (-2776,
    -4385, 2732), (-3868, 3820, 2201)), 3, 2, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0135 : BasePool := (.leaf ⟨((-5449, 760, -2032), (-2168,
    -1705,
    5176), (80, 5560, 1865)), 3, 2, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0136 : BasePool := (.node gPool2p32_pool32_part_0134
    gPool2p32_pool32_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0137 : BasePool := (.leaf ⟨((2777, 3460, 3836), (4900,
    -385,
    -3200), (-1636, 4720, -3073)), 3, 2, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0138 : BasePool := (.leaf ⟨((-5273, 140, -2564), (2380,
    2465,
    -4760), (964, -5320, -2273)), 3, 2, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0139 : BasePool := (.node gPool2p32_pool32_part_0137
    gPool2p32_pool32_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0140 : BasePool := (.node gPool2p32_pool32_part_0136
    gPool2p32_pool32_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0141 : BasePool := (.node gPool2p32_pool32_part_0133
    gPool2p32_pool32_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0142 : BasePool := (.leaf ⟨((4825, -2740,
    1900), (2516, 5185, 1088), (-2188, -80, 5441)), 3, 2, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0143 : BasePool := (.leaf ⟨((5815, 560, 520),
    (-656, 5705, 1192), (-392, -1240, 5719)), 3, 2, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0144 : BasePool := (.node gPool2p32_pool32_part_0142
    gPool2p32_pool32_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0145 : BasePool := (.leaf ⟨((1759, -280, -5588),
    (-4088, 3935, -1484), (3820, 4340, 985)), 3, 2, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0146 : BasePool := (.leaf ⟨((-5017, 700, -2956), (-2140,
    -4865, 2480), (-2156, 3200, 4417)), 3, 2, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0147 : BasePool := (.node gPool2p32_pool32_part_0145
    gPool2p32_pool32_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0148 : BasePool := (.node gPool2p32_pool32_part_0144
    gPool2p32_pool32_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0149 : BasePool := (.leaf ⟨((-3239, 4340,
    -2252), (-3052, -3905, -3136), (-3820, -560, 4415)), 3, 2, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0150 : BasePool := (.leaf ⟨((5527, 320,
    1936), (1600, 2615, -5000), (-1136, 5240, 2377)), 3, 2, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0151 : BasePool := (.node gPool2p32_pool32_part_0149
    gPool2p32_pool32_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0152 : BasePool := (.leaf ⟨((-1207,
    1360, 5576), (2480, -5015, 1760), (5176, 2720, 457)), 3, 3, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0153 : BasePool := (.leaf ⟨((2137, -2380,
    -4916), (-4340, 2465, -3080), (3316, 4760, -863)), 3, 3, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0154 : BasePool := (.node gPool2p32_pool32_part_0152
    gPool2p32_pool32_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0155 : BasePool := (.node gPool2p32_pool32_part_0151
    gPool2p32_pool32_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0156 : BasePool := (.node gPool2p32_pool32_part_0148
    gPool2p32_pool32_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0157 : BasePool := (.node gPool2p32_pool32_part_0141
    gPool2p32_pool32_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0158 : BasePool := (.leaf ⟨((-1433, -700, 5644), (2980,
    4865, 1360), (-4844, 3200, -833)), 3, 3, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0159 : BasePool := (.leaf ⟨((-1831, 5500, -892), (-4708,
    -1025, 3344), (2980, 1760, 4735)), 3, 3, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0160 : BasePool := (.node gPool2p32_pool32_part_0158
    gPool2p32_pool32_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0161 : BasePool := (.leaf ⟨((-2215, -740, -5380), (3524,
    4225, -2032), (4132, -4000, -1151)), 3, 3, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0162 : BasePool := (.leaf ⟨((257, -5600, 1724), (5840,
    385,
    380), (-476, 1700, 5593)), 3, 3, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0163 : BasePool := (.node gPool2p32_pool32_part_0161
    gPool2p32_pool32_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0164 : BasePool := (.node gPool2p32_pool32_part_0160
    gPool2p32_pool32_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0165 : BasePool := (.leaf ⟨((-857, 5540, -1724), (-5660,
    -415, 1480), (1276, 1880, 5407)), 3, 3, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0166 : BasePool := (.leaf ⟨((-95, 3560, 4660), (2056,
    4385,
    -3308), (-5492, 1580, -1319)), 3, 3, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0167 : BasePool := (.node gPool2p32_pool32_part_0165
    gPool2p32_pool32_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0168 : BasePool := (.leaf ⟨((-4825, 2740, -1900), (1396,
    -1375, -5528), (-3028, -5000, 479)), 3, 3, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0169 : BasePool := (.leaf ⟨((-1055, -5560, 1540), (-5416,
    415, -2212), (1988, -1820, -5209)), 3, 3, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0170 : BasePool := (.node gPool2p32_pool32_part_0168
    gPool2p32_pool32_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0171 : BasePool := (.node gPool2p32_pool32_part_0167
    gPool2p32_pool32_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0172 : BasePool := (.node gPool2p32_pool32_part_0164
    gPool2p32_pool32_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0173 : BasePool := (.leaf ⟨((2903, 3880, -3304), (-40,
    -3785, -4480), (-5096, 2240, -1847)), 3, 3,
    13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0174 : BasePool := (.leaf ⟨((1727, 5260, -1936), (-3860,
    2585, 3580), (4064, 220, 4223)), 3, 3, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0175 : BasePool := (.node gPool2p32_pool32_part_0173
    gPool2p32_pool32_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0176 : BasePool := (.leaf ⟨((-2905, -2060, -4660), (-524,
    -5215, 2632), (-5068, 1720, 2399)), 3, 3, 16,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0177 : BasePool := (.leaf ⟨((-3689, 3200, -3248), (-4352,
    -1225, 3736), (1360, 4760, 3145)), 3, 3, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0178 : BasePool := (.node gPool2p32_pool32_part_0176
    gPool2p32_pool32_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0179 : BasePool := (.node gPool2p32_pool32_part_0175
    gPool2p32_pool32_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0180 : BasePool := (.leaf ⟨((-3481, -1292, -4540), (340,
    -5695, 1360), (-4708, 544, 3455)), 3, 4,
    3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0181 : BasePool := (.leaf ⟨((3007, -976, -4940), (5024,
    193,
    3020), (-340, -5780, 935)), 3, 4, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0182 : BasePool := (.node gPool2p32_pool32_part_0180
    gPool2p32_pool32_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0183 : BasePool := (.leaf ⟨((2177, 964, 5360), (4964,
    2023,
    -2380), (-2240, 5420, -65)), 3, 4, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0184 : BasePool := (.leaf ⟨((-3607, -1424, 4400), (4624,
    -1207, 3400), (80, 5560, 1865)), 3, 4, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0185 : BasePool := (.node gPool2p32_pool32_part_0183
    gPool2p32_pool32_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0186 : BasePool := (.node gPool2p32_pool32_part_0182
    gPool2p32_pool32_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0187 : BasePool := (.node gPool2p32_pool32_part_0179
    gPool2p32_pool32_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0188 : BasePool := (.node gPool2p32_pool32_part_0172
    gPool2p32_pool32_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0189 : BasePool := (.node gPool2p32_pool32_part_0157
    gPool2p32_pool32_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0190 : BasePool := (.leaf ⟨((745, -4960, 3040), (5792,
    919,
    80), (-544, 2992,
    5015)), 3, 4, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0191 : BasePool := (.leaf ⟨((-3647, -1504, -4340),
    (-4496,
    2303, 2980), (940, 5180,
    -2585)), 3, 4, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0192 : BasePool := (.node gPool2p32_pool32_part_0190
    gPool2p32_pool32_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0193 : BasePool := (.leaf ⟨((1433, 556, 5660), (1844,
    -5567,
    80), (5380, 1760,
    -1535)), 3, 4, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0194 : BasePool := (.leaf ⟨((-4505, 3140, -2060), (2788,
    641, -5120), (-2516, -4912,
    -1985)), 3, 4, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0195 : BasePool := (.node gPool2p32_pool32_part_0193
    gPool2p32_pool32_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0196 : BasePool := (.node gPool2p32_pool32_part_0192
    gPool2p32_pool32_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0197 : BasePool := (.leaf ⟨((3785, -4352, 1064), (-4480,
    -3689, 848),
    (40, -1360, -5705)), 3, 5, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0198 : BasePool := (.leaf ⟨((-2585, -2860, 4420), (2860,
    -4897, -1496), (4420,
    1496, 3553)), 3, 5, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0199 : BasePool := (.node gPool2p32_pool32_part_0197
    gPool2p32_pool32_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0200 : BasePool := (.leaf ⟨((-2585, 4076, -3332), (940,
    -3295, -4760), (-5180,
    -2632, 799)), 3, 5, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0201 : BasePool := (.leaf ⟨((-1865, -5176, 2032), (5560,
    -1705, 760), (-80, 2168,
    5449)), 3, 5, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0202 : BasePool := (.node gPool2p32_pool32_part_0200
    gPool2p32_pool32_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0203 : BasePool := (.node gPool2p32_pool32_part_0199
    gPool2p32_pool32_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0204 : BasePool := (.node gPool2p32_pool32_part_0196
    gPool2p32_pool32_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0205 : BasePool := (.leaf ⟨((1535, -1760, -5380), (-80,
    5567,
    -1844), (5660, 556, 1433)), 3, 5, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0206 : BasePool := (.leaf ⟨((-2585, 1508, 5044), (-4420,
    2431, -2992),
    (-2860, -5120, 65)), 3, 5, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0207 : BasePool := (.node gPool2p32_pool32_part_0205
    gPool2p32_pool32_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0208 : BasePool := (.leaf ⟨((1375, -1396, -5528), (-2740,
    4825,
    -1900), (5000, 3028, 479)), 3, 5, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0209 : BasePool := (.leaf ⟨((-1535, 5360, -1820), (-4480,
    -2303,
    -3004), (-3460, 604, 4697)), 3, 5, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0210 : BasePool := (.node gPool2p32_pool32_part_0208
    gPool2p32_pool32_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0211 : BasePool := (.node gPool2p32_pool32_part_0207
    gPool2p32_pool32_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0212 : BasePool := (.leaf ⟨((-2335, 40, -5380),
    (-5240, 1313, 2284), (1220, 5716, -487)), 3, 5, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0213 : BasePool := (.leaf ⟨((-935, 5780, 340), (-3020,
    -193, -5024), (-4940, -976, 3007)), 3, 5, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0214 : BasePool := (.node gPool2p32_pool32_part_0212
    gPool2p32_pool32_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0215 : BasePool := (.leaf ⟨((-5185, 2380, -1360),
    (980, 4327, 3836), (2560, 3164, -4223)), 3, 5, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0216 : BasePool := (.leaf ⟨((5815, 80, 760), (-80, -5737,
    1216), (760, -1216, -5687)), 3, 6, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0217 : BasePool := (.node gPool2p32_pool32_part_0215
    gPool2p32_pool32_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0218 : BasePool := (.node gPool2p32_pool32_part_0214
    gPool2p32_pool32_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0219 : BasePool := (.node gPool2p32_pool32_part_0211
    gPool2p32_pool32_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0220 : BasePool := (.node gPool2p32_pool32_part_0204
    gPool2p32_pool32_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0221 : BasePool := (.leaf ⟨((3175,
    -388, -4916), (-4100, 3041, -2888), (2740, 5000, 1375)), 3, 6, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0222 : BasePool := (.leaf ⟨((95, 2056,
    5492), (3560, -4385, 1580), (4660, 3308, -1319)), 3, 6, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0223 : BasePool := (.node gPool2p32_pool32_part_0221
    gPool2p32_pool32_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0224 : BasePool := (.leaf ⟨((-5185, 1360,
    -2380), (-2560, -4223, 3164), (-980, 3836, 4327)), 3, 6, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0225 : BasePool := (.leaf ⟨((3935, -4088, 1484),
    (-280, 1759, 5588), (-4340, -3820, 985)), 3, 6, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0226 : BasePool := (.node gPool2p32_pool32_part_0224
    gPool2p32_pool32_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0227 : BasePool := (.node gPool2p32_pool32_part_0223
    gPool2p32_pool32_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0228 : BasePool := (.leaf ⟨((935, -1292,
    -5644), (2420, 5281, -808), (5260, -2200, 1375)), 3, 6, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0229 : BasePool := (.leaf ⟨((1825, -3052,
    -4664), (-2900, -4711, 1948), (-4760, 1700, -2975)), 3, 6, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0230 : BasePool := (.node gPool2p32_pool32_part_0228
    gPool2p32_pool32_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0231 : BasePool := (.leaf ⟨((-4505,
    908, -3644), (-340, 5569, 1808), (3740, 1600, -4225)), 3, 6, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0232 : BasePool := (.leaf ⟨((-3839, -352,
    -4420), (4400, -1025, -3740), (-548, -5764, 935)), 4, 1, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0233 : BasePool := (.node gPool2p32_pool32_part_0231
    gPool2p32_pool32_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0234 : BasePool := (.node gPool2p32_pool32_part_0230
    gPool2p32_pool32_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0235 : BasePool := (.node gPool2p32_pool32_part_0227
    gPool2p32_pool32_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0236 : BasePool := (.leaf ⟨((-3647, 1904, -4180), (3904,
    4097, -1540), (2420, -3740, -3815)), 4, 1, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0237 : BasePool := (.leaf ⟨((-5705, -40, -1360), (1112,
    3241, -4760), (784, -4888, -3145)), 4, 1, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0238 : BasePool := (.node gPool2p32_pool32_part_0236
    gPool2p32_pool32_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0239 : BasePool := (.leaf ⟨((3967, -4144, 1220), (4256,
    4033, -140), (-740, 980, 5735)), 4, 1, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0240 : BasePool := (.leaf ⟨((-4001,
    -268, 4280), (-3700, 3175, -3260), (-2168, -4924, -2335)), 4, 1, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0241 : BasePool := (.node gPool2p32_pool32_part_0239
    gPool2p32_pool32_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0242 : BasePool := (.node gPool2p32_pool32_part_0238
    gPool2p32_pool32_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0243 : BasePool := (.leaf ⟨((2663, 4084, -3260), (3916,
    863,
    4280), (3460, -4120, -2335)), 4, 1, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0244 : BasePool := (.leaf ⟨((1055, -3560, 4540), (-248,
    -4639, -3580), (5764, 452, -985)), 4, 1, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0245 : BasePool := (.node gPool2p32_pool32_part_0243
    gPool2p32_pool32_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0246 : BasePool := (.leaf ⟨((-3041, -388, 5000), (4100,
    3175, 2740), (-2888, 4916, -1375)), 4, 1, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0247 : BasePool := (.leaf ⟨((1727, 1936, 5260), (-4064,
    4223, -220), (-3860, -3580, 2585)), 4, 1, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0248 : BasePool := (.node gPool2p32_pool32_part_0246
    gPool2p32_pool32_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0249 : BasePool := (.node gPool2p32_pool32_part_0245
    gPool2p32_pool32_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0250 : BasePool := (.node gPool2p32_pool32_part_0242
    gPool2p32_pool32_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0251 : BasePool := (.node gPool2p32_pool32_part_0235
    gPool2p32_pool32_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0252 : BasePool := (.node gPool2p32_pool32_part_0220
    gPool2p32_pool32_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0253 : BasePool := (.node gPool2p32_pool32_part_0189
    gPool2p32_pool32_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0254 : BasePool := (.node gPool2p32_pool32_part_0126
    gPool2p32_pool32_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0255 : BasePool := (.leaf ⟨((-1535, 1820, 5360), (-3332,
    4199, -2380),
    (-4576, -3668, -65)), 4, 1, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0256 : BasePool := (.leaf ⟨((3073, -1636, -4720), (-3836,
    2777, -3460),
    (3200, 4900, 385)), 4, 1, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0257 : BasePool := (.node gPool2p32_pool32_part_0255
    gPool2p32_pool32_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0258 : BasePool := (.leaf ⟨((1129, -928, -5680), (-2720,
    5015, -1360),
    (5072, 2896, 535)), 4, 1, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0259 : BasePool := (.leaf ⟨((-487, 2284, 5380), (-5716,
    -1313, 40), (1220,
    -5240, 2335)), 4, 1, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0260 : BasePool := (.node gPool2p32_pool32_part_0258
    gPool2p32_pool32_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0261 : BasePool := (.node gPool2p32_pool32_part_0257
    gPool2p32_pool32_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0262 : BasePool := (.leaf ⟨((-457, 2824, -5120), (5624,
    -1193,
    -1160), (-1600, -5000, -2615)), 4, 1, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0263 : BasePool := (.leaf ⟨((-425, -3400, 4760), (-2632,
    -4151,
    -3200), (5224, -2368, -1225)), 4, 1, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0264 : BasePool := (.node gPool2p32_pool32_part_0262
    gPool2p32_pool32_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0265 : BasePool := (.leaf ⟨((-4265, -1720, -3640), (632,
    4951, -3080), (3976, -2632, -3415)), 4, 1, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0266 : BasePool := (.leaf ⟨((425, -2600, -5240), (1768,
    -4951,
    2600), (-5576, -1768, 425)), 4, 1, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0267 : BasePool := (.node gPool2p32_pool32_part_0265
    gPool2p32_pool32_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0268 : BasePool := (.node gPool2p32_pool32_part_0264
    gPool2p32_pool32_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0269 : BasePool := (.node gPool2p32_pool32_part_0261
    gPool2p32_pool32_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0270 : BasePool := (.leaf ⟨((3689, -848,
    4480), (-1360, -5705, 40), (4352, -1064, -3785)), 4, 1, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0271 : BasePool := (.leaf ⟨((5593, -1276, 1220),
    (476, 4993, 3040), (-1700, -2800, 4865)), 4, 1, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0272 : BasePool := (.node gPool2p32_pool32_part_0270
    gPool2p32_pool32_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0273 : BasePool := (.leaf ⟨((-1367, -4120, 3944),
    (-3560, 3785, 2720), (-4456, -1760, -3383)), 4, 2, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0274 : BasePool := (.leaf ⟨((2905, 3740, -3460),
    (-4964, 2975, -952), (1148, 3400, 4639)), 4, 2, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0275 : BasePool := (.node gPool2p32_pool32_part_0273
    gPool2p32_pool32_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0276 : BasePool := (.node gPool2p32_pool32_part_0272
    gPool2p32_pool32_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0277 : BasePool := (.leaf ⟨((919, 80,
    5792), (2992, 5015, -544), (-4960, 3040, 745)), 4, 2, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0278 : BasePool := (.leaf ⟨((-4001, 4280, -268),
    (-2168, -2335, -4924), (-3700, -3260, 3175)), 4, 2, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0279 : BasePool := (.node gPool2p32_pool32_part_0277
    gPool2p32_pool32_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0280 : BasePool := (.leaf ⟨((4289, -620,
    3952), (52, -5785, -964), (4000, 740, -4225)), 4, 2, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0281 : BasePool := (.leaf ⟨((-3785, 2240, -3880),
    (-1216, 4375, 3712), (4312, 3200, -2359)), 4, 2, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0282 : BasePool := (.node gPool2p32_pool32_part_0280
    gPool2p32_pool32_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0283 : BasePool := (.node gPool2p32_pool32_part_0279
    gPool2p32_pool32_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0284 : BasePool := (.node gPool2p32_pool32_part_0276
    gPool2p32_pool32_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0285 : BasePool := (.node gPool2p32_pool32_part_0269
    gPool2p32_pool32_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0286 : BasePool := (.leaf ⟨((-3545, 3140, -3460), (3524,
    -1055, -4568), (-3068, -4840, -1249)), 4, 2, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0287 : BasePool := (.leaf ⟨((-1313, 5240, -2284), (-40,
    2335, 5380), (5716, 1220, -487)), 4, 2, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0288 : BasePool := (.node gPool2p32_pool32_part_0286
    gPool2p32_pool32_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0289 : BasePool := (.leaf ⟨((2903, 3880, 3304), (-40,
    -3785,
    4480), (5096, -2240, -1847)), 4, 2, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0290 : BasePool := (.leaf ⟨((4007,
    2980, 3076), (3460, -4735, 80), (2524, 1760, -4993)), 4, 2, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0291 : BasePool := (.node gPool2p32_pool32_part_0289
    gPool2p32_pool32_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0292 : BasePool := (.node gPool2p32_pool32_part_0288
    gPool2p32_pool32_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0293 : BasePool := (.leaf ⟨((1319, 4660, -3308), (5492,
    -95,
    2056), (1580, -3560, -4385)), 4, 2, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0294 : BasePool := (.leaf ⟨((2975, 1240, 4900), (4216,
    -3745, -1612), (2788, 4340, -2791)), 4, 2, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0295 : BasePool := (.node gPool2p32_pool32_part_0293
    gPool2p32_pool32_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0296 : BasePool := (.leaf ⟨((3145, 1040, -4840), (-4624,
    2665, -2432), (1768, 5120, 2249)), 4, 2, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0297 : BasePool := (.leaf ⟨((-5593, -380, -1724), (1700,
    385, -5600), (476, -5840, -257)), 4, 2, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0298 : BasePool := (.node gPool2p32_pool32_part_0296
    gPool2p32_pool32_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0299 : BasePool := (.node gPool2p32_pool32_part_0295
    gPool2p32_pool32_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0300 : BasePool := (.node gPool2p32_pool32_part_0292
    gPool2p32_pool32_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0301 : BasePool := (.leaf ⟨((4033, 140, 4256), (980,
    -5735,
    -740), (4144, 1220, -3967)), 4, 3, 11,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0302 : BasePool := (.leaf ⟨((-193, 4720, -3476), (4960,
    1985, 2420), (3124, -2860, -4057)), 4, 3, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0303 : BasePool := (.node gPool2p32_pool32_part_0301
    gPool2p32_pool32_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0304 : BasePool := (.leaf ⟨((3073, 3200, 3836), (-4720,
    385,
    3460), (1636, -4900, 2777)), 4, 3, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0305 : BasePool := (.leaf ⟨((5407, -1480, 1724), (-1880,
    -415, 5540), (-1276, -5660, -857)), 4, 3, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0306 : BasePool := (.node gPool2p32_pool32_part_0304
    gPool2p32_pool32_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0307 : BasePool := (.node gPool2p32_pool32_part_0303
    gPool2p32_pool32_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0308 : BasePool := (.leaf ⟨((-89, 380, 5852), (-5852,
    -385,
    -64), (380, -5840, 385)), 4, 3, 16,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0309 : BasePool := (.leaf ⟨((2329, -5380, -172), (-5372,
    -2335, 296), (-340, 40, -5855)), 4, 3, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0310 : BasePool := (.node gPool2p32_pool32_part_0308
    gPool2p32_pool32_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0311 : BasePool := (.leaf ⟨((-5695, 1360, 340), (128,
    1921,
    -5540), (-1396, -5372, -1895)), 4, 4, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0312 : BasePool := (.leaf ⟨((479, 3028, -5000), (1900,
    -4825, -2740), (-5528, -1396, -1375)), 4, 4, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0313 : BasePool := (.node gPool2p32_pool32_part_0311
    gPool2p32_pool32_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0314 : BasePool := (.node gPool2p32_pool32_part_0310
    gPool2p32_pool32_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0315 : BasePool := (.node gPool2p32_pool32_part_0307
    gPool2p32_pool32_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0316 : BasePool := (.node gPool2p32_pool32_part_0300
    gPool2p32_pool32_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0317 : BasePool := (.node gPool2p32_pool32_part_0285
    gPool2p32_pool32_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0318 : BasePool := (.leaf ⟨((-4009, -2888, 3160), (-4280,
    2615, -3040), (88,
    -4384, -3895)), 4, 4, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0319 : BasePool := (.leaf ⟨((1097, 3304, 4720), (3304,
    -4297, 2240), (4720, 2240,
    -2665)), 4, 4, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0320 : BasePool := (.node gPool2p32_pool32_part_0318
    gPool2p32_pool32_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0321 : BasePool := (.leaf ⟨((-1183, 1444, 5560), (-4444,
    3367, -1820), (-3640,
    -4580, 415)), 4, 4, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0322 : BasePool := (.leaf ⟨((4447, 2804, 2600), (1396,
    -4903, 2900), (3560, -1580,
    -4385)), 4, 4, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0323 : BasePool := (.node gPool2p32_pool32_part_0321
    gPool2p32_pool32_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0324 : BasePool := (.node gPool2p32_pool32_part_0320
    gPool2p32_pool32_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0325 : BasePool := (.leaf ⟨((4151, 2632, -3200), (3400,
    425,
    4760), (2368,
    -5224, -1225)), 4, 4, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0326 : BasePool := (.leaf ⟨((2615, 3400, 4000), (-4280,
    -1207, 3824), (3040, -4624,
    1943)), 4, 5, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0327 : BasePool := (.node gPool2p32_pool32_part_0325
    gPool2p32_pool32_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0328 : BasePool := (.leaf ⟨((1225, -3736, 4352), (-4760,
    -3145, -1360), (3200,
    -3248, -3689)), 4, 5, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0329 : BasePool := (.leaf ⟨((-1865, -2032, -5176), (80,
    5449, -2168), (5560, -760,
    -1705)), 4, 5, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0330 : BasePool := (.node gPool2p32_pool32_part_0328
    gPool2p32_pool32_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0331 : BasePool := (.node gPool2p32_pool32_part_0327
    gPool2p32_pool32_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0332 : BasePool := (.node gPool2p32_pool32_part_0324
    gPool2p32_pool32_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0333 : BasePool := (.leaf ⟨((535, -4720, 3440), (3440,
    -2537,
    -4016), (4720, 2384, 2537)), 4, 5, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0334 : BasePool := (.leaf ⟨((2135, 1240, 5320), (-2200,
    -5033, 2056),
    (5000, -2744, -1367)), 4, 5, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0335 : BasePool := (.node gPool2p32_pool32_part_0333
    gPool2p32_pool32_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0336 : BasePool := (.leaf ⟨((-4415, 560, -3820), (3040,
    -3073,
    -3964), (-2380, -4964, 2023)), 4, 5, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0337 : BasePool := (.leaf ⟨((-1865, -1480, 5360), (-3400,
    4777, 136),
    (-4400, -3064, -2377)), 4, 5, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0338 : BasePool := (.node gPool2p32_pool32_part_0336
    gPool2p32_pool32_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0339 : BasePool := (.node gPool2p32_pool32_part_0335
    gPool2p32_pool32_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0340 : BasePool := (.leaf ⟨((935, 340, -5780), (-5260,
    2497, -704), (2420, 5296, 703)), 4, 5, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0341 : BasePool := (.leaf ⟨((-935, 1292, -5644), (-3020,
    4769,
    1592), (4940, 3160, -95)), 4, 5, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0342 : BasePool := (.node gPool2p32_pool32_part_0340
    gPool2p32_pool32_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0343 : BasePool := (.leaf ⟨((415, 3356, -4792), (5660,
    985,
    1180), (1480, -4708, -3169)), 4, 5, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0344 : BasePool := (.leaf ⟨((935, 5260, -2420), (-340,
    2497,
    5296),
    (5780, -704, 703)), 4, 5, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0345 : BasePool := (.node gPool2p32_pool32_part_0343
    gPool2p32_pool32_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0346 : BasePool := (.node gPool2p32_pool32_part_0342
    gPool2p32_pool32_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0347 : BasePool := (.node gPool2p32_pool32_part_0339
    gPool2p32_pool32_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0348 : BasePool := (.node gPool2p32_pool32_part_0332
    gPool2p32_pool32_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0349 : BasePool := (.leaf ⟨((5695, 1088, 884),
    (1360, -3391, -4588), (-340, 4660, -3545)), 4, 5, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0350 : BasePool := (.leaf ⟨((3145, 3248, -3736),
    (1360, 3689, 4352), (4760, -3200, 1225)), 4, 5, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0351 : BasePool := (.node gPool2p32_pool32_part_0349
    gPool2p32_pool32_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0352 : BasePool := (.leaf ⟨((-4385, -1900,
    -3400), (340, -5287, 2516), (-3880, 1684, 4063)), 4, 6, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0353 : BasePool := (.leaf ⟨((-3545, 4652, -436),
    (-340, 289, 5848), (4660, 3560, 95)), 4, 6, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0354 : BasePool := (.node gPool2p32_pool32_part_0352
    gPool2p32_pool32_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0355 : BasePool := (.node gPool2p32_pool32_part_0351
    gPool2p32_pool32_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0356 : BasePool := (.leaf ⟨((2615, -5000,
    1600), (5240, 2377, -1136), (320, 1936, 5527)), 4, 6, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0357 : BasePool := (.leaf ⟨((3815, 1276, -4268),
    (1540, 4895, 2840), (4180, -2968, 2849)), 4, 6, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0358 : BasePool := (.node gPool2p32_pool32_part_0356
    gPool2p32_pool32_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0359 : BasePool := (.leaf ⟨((-385, 64, -5852),
    (5840, 385, -380), (380, -5852, -89)), 4, 6, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0360 : BasePool := (.leaf ⟨((3145, -3736, 3248), (4760,
    1225,
    -3200), (1360, 4352, 3689)), 4, 6, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0361 : BasePool := (.node gPool2p32_pool32_part_0359
    gPool2p32_pool32_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0362 : BasePool := (.node gPool2p32_pool32_part_0358
    gPool2p32_pool32_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0363 : BasePool := (.node gPool2p32_pool32_part_0355
    gPool2p32_pool32_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0364 : BasePool := (.leaf ⟨((3145, -616,
    -4912), (4760, 1975, 2800), (1360, -5488, 1559)), 4, 6, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0365 : BasePool := (.leaf ⟨((935, -3020, -4940),
    (5780, 193, 976), (-340, -5024, 3007)), 4, 6, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0366 : BasePool := (.node gPool2p32_pool32_part_0364
    gPool2p32_pool32_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0367 : BasePool := (.leaf ⟨((-2465, 2380, 4760),
    (-2380, -5185, 1360), (4760, -1360, 3145)), 2, 0, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0368 : BasePool := (.leaf ⟨((2465, 952, 5236), (-4760,
    2975, 1700), (-2380, -4964, 2023)), 4, 5, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0369 : BasePool := (.node gPool2p32_pool32_part_0367
    gPool2p32_pool32_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0370 : BasePool := (.node gPool2p32_pool32_part_0366
    gPool2p32_pool32_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0371 : BasePool := (.leaf ⟨((4301, -2530,
    -3082), (-3910, -3565, -2530), (-782, 3910, -4301)), 1, 2, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0372 : BasePool := (.leaf ⟨((2465, -952,
    -5236), (4760, 2975, 1700), (2380, -4964, 2023)), 1, 5, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0373 : BasePool := (.node gPool2p32_pool32_part_0371
    gPool2p32_pool32_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0374 : BasePool := (.leaf ⟨((425, 136,
    5848), (-3400, 4777, 136), (-4760, -3400, 425)), 4, 5, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0375 : BasePool := (.leaf ⟨((425, -3400, 4760),
    (5576, -1207, -1360), (1768, 4624, 3145)), 1, 1, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0376 : BasePool := (.node gPool2p32_pool32_part_0374
    gPool2p32_pool32_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0377 : BasePool := (.node gPool2p32_pool32_part_0373
    gPool2p32_pool32_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0378 : BasePool := (.node gPool2p32_pool32_part_0370
    gPool2p32_pool32_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0379 : BasePool := (.node gPool2p32_pool32_part_0363
    gPool2p32_pool32_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0380 : BasePool := (.node gPool2p32_pool32_part_0348
    gPool2p32_pool32_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0381 : BasePool := (.node gPool2p32_pool32_part_0317
    gPool2p32_pool32_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0382 : BasePool := (.leaf ⟨((-851, 782, 5750), (3818,
    -4301,
    1150), (4370, 3910, 115)), 4, 1, 2,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0383 : BasePool := (.leaf ⟨((-4063, -3400, 2516), (-4216,
    2975, -2788), (340, -3740, -4505)), 1, 2, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0384 : BasePool := (.node gPool2p32_pool32_part_0382
    gPool2p32_pool32_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0385 : BasePool := (.leaf ⟨((-1955, -1886, -5198), (3910,
    3427, -2714), (3910, -4370, 115)), 1, 5, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0386 : BasePool := (.leaf ⟨((-3427, -1886, -4370),
    (-3910,
    -1955, 3910), (-2714, 5198, -115)), 4, 1, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0387 : BasePool := (.node gPool2p32_pool32_part_0385
    gPool2p32_pool32_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0388 : BasePool := (.node gPool2p32_pool32_part_0384
    gPool2p32_pool32_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0389 : BasePool := (.leaf ⟨((-851, -4370, -3818), (-5750,
    115, 1150), (-782, 3910, -4301)), 1, 2,
    11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0390 : BasePool := (.leaf ⟨((4385, -520, -3860), (-760,
    -5815, -80), (-3820, 560, -4415)), 2, 0, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0391 : BasePool := (.node gPool2p32_pool32_part_0389
    gPool2p32_pool32_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0392 : BasePool := (.leaf ⟨((-4735, -380, 3440), (-3460,
    385, -4720), (80, -5840, -535)), 3, 0, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0393 : BasePool := (.leaf ⟨((-865, -4580, 3560), (-5540,
    -415, -1880), (1720, -3640, -4265)), 3, 0, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0394 : BasePool := (.node gPool2p32_pool32_part_0392
    gPool2p32_pool32_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0395 : BasePool := (.node gPool2p32_pool32_part_0391
    gPool2p32_pool32_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0396 : BasePool := (.node gPool2p32_pool32_part_0388
    gPool2p32_pool32_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0397 : BasePool := (.leaf ⟨((-5735, 980, -740), (1060,
    5735,
    -620), (620, -740, -5785)), 3,
    0, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0398 : BasePool := (.leaf ⟨((935, -4420, -3740), (4940,
    2585, -1820), (3020, -2860, 4135)), 2, 0, 6,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0399 : BasePool := (.node gPool2p32_pool32_part_0397
    gPool2p32_pool32_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0400 : BasePool := (.leaf ⟨((-4385, 2600, -2900), (3400,
    425, -4760), (-1900, -5240, -1825)), 3, 0,
    14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0401 : BasePool := (.leaf ⟨((4385, 520, 3860), (760,
    -5815,
    -80), (3820, 560, -4415)), 3, 0, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0402 : BasePool := (.node gPool2p32_pool32_part_0400
    gPool2p32_pool32_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0403 : BasePool := (.node gPool2p32_pool32_part_0399
    gPool2p32_pool32_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0404 : BasePool := (.leaf ⟨((-415, -1880, -5540), (-3640,
    -4265, 1720), (-4580, 3560, -865)), 4, 0,
    14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0405 : BasePool := (.leaf ⟨((3843, -1926, -3990), (-4410,
    -1155, -3690), (426, 5418, -2205)), 0, 1, 6,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0406 : BasePool := (.node gPool2p32_pool32_part_0404
    gPool2p32_pool32_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0407 : BasePool := (.leaf ⟨((-723, -1314, -5670), (270,
    -5715, 1290), (-5814, -102, 765)), 0, 1, 9,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0408 : BasePool := (.leaf ⟨((-3645, 1290, -4410), (-2586,
    4077, 3330), (3798, 4014, -1965)), 0, 1, 9,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0409 : BasePool := (.node gPool2p32_pool32_part_0407
    gPool2p32_pool32_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0410 : BasePool := (.node gPool2p32_pool32_part_0406
    gPool2p32_pool32_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0411 : BasePool := (.node gPool2p32_pool32_part_0403
    gPool2p32_pool32_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0412 : BasePool := (.node gPool2p32_pool32_part_0396
    gPool2p32_pool32_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0413 : BasePool := (.leaf ⟨((4515, 2574, 2718), (-3330,
    4707, 1074), (-1710,
    -2370, 5085)), 0, 6, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0414 : BasePool := (.leaf ⟨((1485, -3570, -4410), (5670,
    765, 1290), (-210, -4590,
    3645)), 0, 0, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0415 : BasePool := (.node gPool2p32_pool32_part_0413
    gPool2p32_pool32_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0416 : BasePool := (.leaf ⟨((2585, 4340, -2980), (3580,
    985,
    4540), (3860, -3820,
    -2215)), 1, 0, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0417 : BasePool := (.leaf ⟨((-3415, -280, -4760), (3640,
    -3935, -2380), (-3080, -4340,
    2465)), 2, 0, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0418 : BasePool := (.node gPool2p32_pool32_part_0416
    gPool2p32_pool32_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0419 : BasePool := (.node gPool2p32_pool32_part_0415
    gPool2p32_pool32_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0420 : BasePool := (.leaf ⟨((-4735, 380, -3440), (3460,
    385,
    -4720), (-80,
    -5840, -535)), 2, 0, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0421 : BasePool := (.leaf ⟨((-3895, -2560, -3560),
    (-3040,
    -1855, 4660), (-3160,
    4940, -95)), 2, 0, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0422 : BasePool := (.node gPool2p32_pool32_part_0420
    gPool2p32_pool32_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0423 : BasePool := (.leaf ⟨((-4735, -380, -3440), (-3460,
    385, 4720), (-80,
    5840, -535)), 4, 0, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0424 : BasePool := (.leaf ⟨((2205, 4590, 2910), (5346,
    -2397, -270), (978, 2754,
    -5085)), 0, 1, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0425 : BasePool := (.node gPool2p32_pool32_part_0423
    gPool2p32_pool32_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0426 : BasePool := (.node gPool2p32_pool32_part_0422
    gPool2p32_pool32_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0427 : BasePool := (.node gPool2p32_pool32_part_0419
    gPool2p32_pool32_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0428 : BasePool := (.leaf ⟨((-4947, -2646, -1710),
    (-1530,
    -765,
    5610), (-2754, 5178, -45)), 0, 1, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0429 : BasePool := (.leaf ⟨((-45, 1710, -5610), (5742,
    1155,
    306),
    (1194, -5490, -1683)), 0, 2, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0430 : BasePool := (.node gPool2p32_pool32_part_0428
    gPool2p32_pool32_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0431 : BasePool := (.leaf ⟨((-4077, -3330, -2586), (4014,
    -1965,
    -3798), (1290, -4410, 3645)), 0, 2, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0432 : BasePool := (.leaf ⟨((5715, 990, 870), (558,
    -5325,
    2394),
    (1194, -2250, -5283)), 0, 2, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0433 : BasePool := (.node gPool2p32_pool32_part_0431
    gPool2p32_pool32_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0434 : BasePool := (.node gPool2p32_pool32_part_0430
    gPool2p32_pool32_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0435 : BasePool := (.leaf ⟨((1155, -4410, 3690), (-4662,
    1485, 3234), (-3366, -3570, -3213)), 0, 2, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0436 : BasePool := (.leaf ⟨((-723, 1314, 5670), (-270,
    -5715,
    1290), (5814, -102, 765)), 0, 4, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0437 : BasePool := (.node gPool2p32_pool32_part_0435
    gPool2p32_pool32_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0438 : BasePool := (.leaf ⟨((-1965, 4770, -2790), (3330,
    -1341,
    -4638), (-4410, -3138, -2259)), 0, 5, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0439 : BasePool := (.leaf ⟨((2975, 740, 5000), (-3740,
    4225,
    1600), (-3400, -4000, 2615)), 1, 0, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0440 : BasePool := (.node gPool2p32_pool32_part_0438
    gPool2p32_pool32_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0441 : BasePool := (.node gPool2p32_pool32_part_0437
    gPool2p32_pool32_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0442 : BasePool := (.node gPool2p32_pool32_part_0434
    gPool2p32_pool32_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0443 : BasePool := (.node gPool2p32_pool32_part_0427
    gPool2p32_pool32_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0444 : BasePool := (.node gPool2p32_pool32_part_0412
    gPool2p32_pool32_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0445 : BasePool := (.leaf ⟨((935, 3020, -4940), (3740,
    -4135, -1820), (-4420, -2860, -2585)), 2, 0, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0446 : BasePool := (.leaf ⟨((535, -4720, 3440), (5840,
    385,
    -380), (80, 3460, 4735)), 4, 0, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0447 : BasePool := (.node gPool2p32_pool32_part_0445
    gPool2p32_pool32_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0448 : BasePool := (.leaf ⟨((-2019, -3042, -4590), (1458,
    4419, -3570), (5310, -2370, -765)), 0, 1, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0449 : BasePool := (.leaf ⟨((-2637, 3834, -3570), (2790,
    -2355, -4590), (-4434, -3762, -765)), 0, 1, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0450 : BasePool := (.node gPool2p32_pool32_part_0448
    gPool2p32_pool32_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0451 : BasePool := (.node gPool2p32_pool32_part_0447
    gPool2p32_pool32_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0452 : BasePool := (.leaf ⟨((765, -4230, -3990), (-5814,
    -627, -450), (-102, 4014, -4275)), 0, 1, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0453 : BasePool := (.leaf ⟨((-3213, -4590, -1734),
    (-4734,
    2355, 2538), (-1290, 2790, -4995)), 0, 2, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0454 : BasePool := (.node gPool2p32_pool32_part_0452
    gPool2p32_pool32_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0455 : BasePool := (.leaf ⟨((5283, 2250, 1194), (2394,
    -5325, -558), (870, 990, -5715)), 0, 2, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0456 : BasePool := (.leaf ⟨((-1683, 2910, 4806), (5406,
    2205, 558), (-1530, 4590, -3315)), 0, 2, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0457 : BasePool := (.node gPool2p32_pool32_part_0455
    gPool2p32_pool32_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0458 : BasePool := (.node gPool2p32_pool32_part_0454
    gPool2p32_pool32_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0459 : BasePool := (.node gPool2p32_pool32_part_0451
    gPool2p32_pool32_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0460 : BasePool := (.leaf ⟨((2205, -4590, -2910), (-5346,
    -2397, -270), (-978, 2754,
    -5085)), 0, 4, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0461 : BasePool := (.leaf ⟨((2205, 426, 5418), (3990,
    3843,
    -1926), (-3690, 4410, 1155)),
    0, 5, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0462 : BasePool := (.node gPool2p32_pool32_part_0460
    gPool2p32_pool32_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0463 : BasePool := (.leaf ⟨((-765, -4434, -3762), (-3570,
    -2637, 3834), (-4590, 2790,
    -2355)), 0, 5, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0464 : BasePool := (.leaf ⟨((-2835, 3570, 3690), (210,
    -4131, 4158), (5130, 2142, 1869)),
    0, 6, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0465 : BasePool := (.node gPool2p32_pool32_part_0463
    gPool2p32_pool32_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0466 : BasePool := (.node gPool2p32_pool32_part_0462
    gPool2p32_pool32_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0467 : BasePool := (.leaf ⟨((2835, -810, -5070), (4230,
    3651, 1782), (2910, -4518,
    2349)), 0, 6, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0468 : BasePool := (.leaf ⟨((-5281, 1292, -2200), (2420,
    935, -5260), (-808, -5644,
    -1375)), 1, 1, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0469 : BasePool := (.node gPool2p32_pool32_part_0467
    gPool2p32_pool32_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0470 : BasePool := (.leaf ⟨((-599, 1768, 5560), (-5800,
    425,
    -760), (-632, -5576,
    1705)), 1, 1, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0471 : BasePool := (.leaf ⟨((-3455, 1360, 4540), (4672,
    1921, 2980), (-796, 5372, -2215)),
    1, 1, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0472 : BasePool := (.node gPool2p32_pool32_part_0470
    gPool2p32_pool32_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0473 : BasePool := (.node gPool2p32_pool32_part_0469
    gPool2p32_pool32_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0474 : BasePool := (.node gPool2p32_pool32_part_0466
    gPool2p32_pool32_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0475 : BasePool := (.node gPool2p32_pool32_part_0459
    gPool2p32_pool32_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0476 : BasePool := (.leaf ⟨((-4009, 2888, -3160), (4280,
    2615,
    -3040), (-88, -4384, -3895)), 1, 1, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0477 : BasePool := (.leaf ⟨((1097, -3304, -4720), (-3304,
    -4297,
    2240), (-4720, 2240, -2665)), 1, 1, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0478 : BasePool := (.node gPool2p32_pool32_part_0476
    gPool2p32_pool32_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0479 : BasePool := (.leaf ⟨((-1057, -3976, -4180),
    (-1976,
    -3743, 4060), (-5420, 2140, -665)), 1, 1, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0480 : BasePool := (.leaf ⟨((833, 4844, 3200), (5644,
    -1433,
    700), (1360, 2980, -4865)), 1, 1, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0481 : BasePool := (.node gPool2p32_pool32_part_0479
    gPool2p32_pool32_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0482 : BasePool := (.node gPool2p32_pool32_part_0478
    gPool2p32_pool32_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0483 : BasePool := (.leaf ⟨((1559, -1360, -5488),
    (4912, 3145, 616), (2800, -4760, 1975)), 1, 2, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0484 : BasePool := (.leaf ⟨((3937, 1060, 4216), (-1180,
    5735, -340), (-4184, -620, 4063)), 1, 2, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0485 : BasePool := (.node gPool2p32_pool32_part_0483
    gPool2p32_pool32_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0486 : BasePool := (.leaf ⟨((-4279, -1480, 3728), (3272,
    1865, 4496), (-2320, 5360, -535)), 1, 2, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0487 : BasePool := (.leaf ⟨((1759, 3820, -4088), (-5588,
    985,
    -1484), (-280, 4340, 3935)), 1, 2, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0488 : BasePool := (.node gPool2p32_pool32_part_0486
    gPool2p32_pool32_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0489 : BasePool := (.node gPool2p32_pool32_part_0485
    gPool2p32_pool32_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0490 : BasePool := (.node gPool2p32_pool32_part_0482
    gPool2p32_pool32_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0491 : BasePool := (.leaf ⟨((2215, -3860,
    3820), (-1844, -4415, -3392), (5108, 80, -2881)), 1, 2, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0492 : BasePool := (.leaf ⟨((-425, 760, 5800),
    (136, 5815, -752), (-5848, 80, -439)), 1, 2, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0493 : BasePool := (.node gPool2p32_pool32_part_0491
    gPool2p32_pool32_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0494 : BasePool := (.leaf ⟨((-3545, -3140, 3460),
    (-3524, -1055, -4568), (3068, -4840, -1249)), 1, 3, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0495 : BasePool := (.leaf ⟨((-359, -5420, 2212),
    (5812, -65, 784), (-700, 2240, 5375)), 1, 3, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0496 : BasePool := (.node gPool2p32_pool32_part_0494
    gPool2p32_pool32_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0497 : BasePool := (.node gPool2p32_pool32_part_0493
    gPool2p32_pool32_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0498 : BasePool := (.leaf ⟨((-4265, 1720,
    3640), (-632, 4951, -3080), (-3976, -2632, -3415)), 1, 4, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0499 : BasePool := (.leaf ⟨((1921, -3728,
    -4100), (-2720, -4415, 2740), (-4828, 1004, -3175)), 1, 4, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0500 : BasePool := (.node gPool2p32_pool32_part_0498
    gPool2p32_pool32_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0501 : BasePool := (.leaf ⟨((415,
    -164, 5848), (5540, 1895, -340), (-1880, 5548, 289)), 1, 5, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0502 : BasePool := (.leaf ⟨((2615, 4352,
    2936), (-5120, 2839, 352), (-1160, -2720, 5065)), 1, 5, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0503 : BasePool := (.node gPool2p32_pool32_part_0501
    gPool2p32_pool32_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0504 : BasePool := (.node gPool2p32_pool32_part_0500
    gPool2p32_pool32_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0505 : BasePool := (.node gPool2p32_pool32_part_0497
    gPool2p32_pool32_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0506 : BasePool := (.node gPool2p32_pool32_part_0490
    gPool2p32_pool32_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0507 : BasePool := (.node gPool2p32_pool32_part_0475
    gPool2p32_pool32_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0508 : BasePool := (.node gPool2p32_pool32_part_0444
    gPool2p32_pool32_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0509 : BasePool := (.node gPool2p32_pool32_part_0381
    gPool2p32_pool32_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p32_pool32_part_0510 : BasePool := (.node gPool2p32_pool32_part_0254
    gPool2p32_pool32_part_0509)

/-- Generated certificate root. -/
noncomputable def pool32 : BasePool := gPool2p32_pool32_part_0510

theorem pool32_ok : poolValid 17 23 dirs17 dirs23 pool32 = true := by
  decide +kernel

end Sun273568.Quad.Geo2
