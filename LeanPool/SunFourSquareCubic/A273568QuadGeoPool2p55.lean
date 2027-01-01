/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable2

/-! # Quad Geo Pool2p55 -/

@[expose] public section

namespace Sun273568.Quad.Geo2
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool55` for the quad geo pool2p55 case. -/
noncomputable abbrev gPool2p55_pool55_part_0000 : BasePool := (.leaf ⟨((3411, 102, 4770), (-1302,
    5661, 810), (-4590, -1530, 3315)), 0, 4, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0001 : BasePool := (.leaf ⟨((-675, 4650, 3510), (-1734,
    3213,
    -4590), (-5562, -1566, 1005)), 0, 1, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0002 : BasePool := (.node gPool2p55_pool55_part_0000
    gPool2p55_pool55_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0003 : BasePool := (.leaf ⟨((-425, 5800, -760), (5848,
    439,
    80), (136, -752, -5815)), 2, 1, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0004 : BasePool := (.leaf ⟨((-2665, 5120, -1040), (-2432,
    -2249, -4840),
    (-4624, -1768, 3145)), 2, 4, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0005 : BasePool := (.node gPool2p55_pool55_part_0003
    gPool2p55_pool55_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0006 : BasePool := (.node gPool2p55_pool55_part_0002
    gPool2p55_pool55_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0007 : BasePool := (.leaf ⟨((3895, -704, 4328), (2560,
    5065,
    -1480), (-3560, 2872, 3671)), 2, 5, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0008 : BasePool := (.leaf ⟨((985, -5236, 2452), (-140,
    2465,
    5320),
    (-5780, -952, 289)), 3, 5, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0009 : BasePool := (.node gPool2p55_pool55_part_0007
    gPool2p55_pool55_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0010 : BasePool := (.leaf ⟨((3895, 704, -4328), (-2560,
    5065, -1480),
    (3560, 2872, 3671)), 3, 5, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0011 : BasePool := (.leaf ⟨((-1535, -4636, -3248), (3460,
    1895, -4340), (4480,
    -3052, 2239)), 3, 5, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0012 : BasePool := (.node gPool2p55_pool55_part_0010
    gPool2p55_pool55_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0013 : BasePool := (.node gPool2p55_pool55_part_0009
    gPool2p55_pool55_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0014 : BasePool := (.node gPool2p55_pool55_part_0006
    gPool2p55_pool55_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0015 : BasePool := (.leaf ⟨((-1985, -2860, 4720), (2420,
    4057, 3476), (-4960, 3124, -193)), 3, 5, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0016 : BasePool := (.leaf ⟨((-2135, -2200, -5000), (1240,
    5033,
    -2744), (5320, -2056, -1367)), 3, 6, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0017 : BasePool := (.node gPool2p55_pool55_part_0015
    gPool2p55_pool55_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0018 : BasePool := (.leaf ⟨((-675, -4650, -3510), (1734,
    3213, -4590), (5562, -1566, 1005)), 0, 4, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0019 : BasePool := (.leaf ⟨((3967, 3356, -2720), (3644,
    -4583,
    -340), (-2320, -1460, -5185)), 3, 1, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0020 : BasePool := (.node gPool2p55_pool55_part_0018
    gPool2p55_pool55_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0021 : BasePool := (.node gPool2p55_pool55_part_0017
    gPool2p55_pool55_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0022 : BasePool := (.leaf ⟨((-3895, -3560, -2560),
    (4328, -3671, -1480), (-704, -2872, 5065)), 3, 1, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0023 : BasePool := (.leaf ⟨((2975, -5000, 740), (-5032,
    -2849, 980), (-476, -1132, -5735)), 3, 4, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0024 : BasePool := (.node gPool2p55_pool55_part_0022
    gPool2p55_pool55_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0025 : BasePool := (.leaf ⟨((-4865, 1700, 2800),
    (-1220, -5593, 1276), (3040, 476, 4993)), 3, 5, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0026 : BasePool := (.leaf ⟨((4505, 3196, -1972), (3460,
    -2335, 4120), (1460, -4328, -3679)), 3, 5, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0027 : BasePool := (.node gPool2p55_pool55_part_0025
    gPool2p55_pool55_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0028 : BasePool := (.node gPool2p55_pool55_part_0024
    gPool2p55_pool55_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0029 : BasePool := (.node gPool2p55_pool55_part_0021
    gPool2p55_pool55_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0030 : BasePool := (.node gPool2p55_pool55_part_0014
    gPool2p55_pool55_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0031 : BasePool := (.leaf ⟨((-745, -2144, 5408), (4960,
    2615, 1720), (-3040, 4792, 1481)), 3, 5, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0032 : BasePool := (.leaf ⟨((2329,
    4828, -2380), (-4580, 415, -3640), (-2828, 3304, 3935)), 2, 4, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0033 : BasePool := (.node gPool2p55_pool55_part_0031
    gPool2p55_pool55_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0034 : BasePool := (.leaf ⟨((2615,
    1720, -4960), (3400, -4777, 136), (-4000, -2936, -3127)), 3, 6, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0035 : BasePool := (.leaf ⟨((3105, 1656,
    4692), (2760, -5175, 0), (4140, 2208, -3519)), 0, 6, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0036 : BasePool := (.node gPool2p55_pool55_part_0034
    gPool2p55_pool55_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0037 : BasePool := (.node gPool2p55_pool55_part_0033
    gPool2p55_pool55_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0038 : BasePool := (.leaf ⟨((-4163,
    -1334, 3910), (-2530, -3565, -3910), (3266, -4462, 1955)), 1, 1, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0039 : BasePool := (.leaf ⟨((3411, -102,
    -4770), (1302, 5661, 810), (4590, -1530, 3315)), 0, 1, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0040 : BasePool := (.node gPool2p55_pool55_part_0038
    gPool2p55_pool55_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0041 : BasePool := (.leaf ⟨((2585, 220,
    5260), (-940, 5785, 220), (-5180, -940, 2585)), 4, 0, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0042 : BasePool := (.leaf ⟨((5185, 80, -2740),
    (1360, 5015, 2720), (2380, -3040, 4415)), 4, 0, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0043 : BasePool := (.node gPool2p55_pool55_part_0041
    gPool2p55_pool55_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0044 : BasePool := (.node gPool2p55_pool55_part_0040
    gPool2p55_pool55_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0045 : BasePool := (.node gPool2p55_pool55_part_0037
    gPool2p55_pool55_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0046 : BasePool := (.leaf ⟨((2615, -3400, -4000), (5000,
    2975, 740), (1600, -3740, 4225)), 1, 0, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0047 : BasePool := (.leaf ⟨((-2615, -1600, -5000),
    (-4000,
    4225, 740), (3400, 3740, -2975)), 3, 0, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0048 : BasePool := (.node gPool2p55_pool55_part_0046
    gPool2p55_pool55_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0049 : BasePool := (.leaf ⟨((-4385, 3820, 760), (-2732,
    -2201, -4700), (-2776, -3868, 3425)), 1, 1, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0050 : BasePool := (.leaf ⟨((-3073, -3964, -3040), (4964,
    -2023, -2380), (560, -3820, 4415)), 1, 1, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0051 : BasePool := (.node gPool2p55_pool55_part_0049
    gPool2p55_pool55_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0052 : BasePool := (.node gPool2p55_pool55_part_0048
    gPool2p55_pool55_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0053 : BasePool := (.leaf ⟨((2399, -5068, -1720), (-4660,
    -2905, 2060), (-2632, 524, -5215)), 1, 1,
    14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0054 : BasePool := (.leaf ⟨((-4447, -1396, 3560), (2804,
    -4903, 1580), (2600, 2900, 4385)), 1, 1, 15,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0055 : BasePool := (.node gPool2p55_pool55_part_0053
    gPool2p55_pool55_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0056 : BasePool := (.leaf ⟨((3241, -4760, -1112), (4888,
    3145, 784), (-40, -1360, 5705)), 1, 2, 3,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0057 : BasePool := (.leaf ⟨((-3935, 2380, 3640), (-2828,
    2329, -4580), (-3304, -4828, -415)), 1, 4, 3,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0058 : BasePool := (.node gPool2p55_pool55_part_0056
    gPool2p55_pool55_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0059 : BasePool := (.node gPool2p55_pool55_part_0055
    gPool2p55_pool55_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0060 : BasePool := (.node gPool2p55_pool55_part_0052
    gPool2p55_pool55_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0061 : BasePool := (.node gPool2p55_pool55_part_0045
    gPool2p55_pool55_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0062 : BasePool := (.node gPool2p55_pool55_part_0030
    gPool2p55_pool55_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0063 : BasePool := (.leaf ⟨((5705, -1240, 560), (1192,
    5719,
    520),
    (-656, -392, 5815)), 1, 4, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0064 : BasePool := (.leaf ⟨((-2719, 1892, -4840), (3740,
    4505, -340), (3608,
    -3244, -3295)), 1, 4, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0065 : BasePool := (.node gPool2p55_pool55_part_0063
    gPool2p55_pool55_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0066 : BasePool := (.leaf ⟨((1367, 2744, 5000), (2056,
    -5033, 2200), (5320,
    1240, -2135)), 1, 4, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0067 : BasePool := (.leaf ⟨((1111, 5752, 280), (3400,
    -425,
    -4760), (-4648, 1064,
    -3415)), 1, 4, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0068 : BasePool := (.node gPool2p55_pool55_part_0066
    gPool2p55_pool55_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0069 : BasePool := (.node gPool2p55_pool55_part_0065
    gPool2p55_pool55_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0070 : BasePool := (.leaf ⟨((4009, 88, -4280), (-3160,
    -3895, -3040),
    (-2888, 4384, -2615)), 1, 4, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0071 : BasePool := (.leaf ⟨((415, -4580, -3640), (4828,
    2329, -2380),
    (3304, -2828, 3935)), 2, 1, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0072 : BasePool := (.node gPool2p55_pool55_part_0070
    gPool2p55_pool55_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0073 : BasePool := (.leaf ⟨((-1975, 4760, 2800), (-616,
    -3145, 4912),
    (5488, 1360, 1559)), 2, 2, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0074 : BasePool := (.leaf ⟨((-3937, -520, -4316), (2600,
    4385, -2900), (3484,
    -3860, -2713)), 2, 2, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0075 : BasePool := (.node gPool2p55_pool55_part_0073
    gPool2p55_pool55_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0076 : BasePool := (.node gPool2p55_pool55_part_0072
    gPool2p55_pool55_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0077 : BasePool := (.node gPool2p55_pool55_part_0069
    gPool2p55_pool55_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0078 : BasePool := (.leaf ⟨((-551, -2900, -5068), (-5332,
    -1825, 1624), (-2380, 4760, -2465)), 2, 2, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0079 : BasePool := (.leaf ⟨((-193, 976, 5780), (5024,
    3007,
    -340), (-3020, 4940, -935)), 3, 1, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0080 : BasePool := (.node gPool2p55_pool55_part_0078
    gPool2p55_pool55_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0081 : BasePool := (.leaf ⟨((-3415, 280, 4760), (4648,
    -1111,
    3400), (1064, 5752, 425)), 3, 1, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0082 : BasePool := (.leaf ⟨((1367, 2056, -5320), (-2744,
    5033, 1240),
    (5000, 2200, 2135)), 3, 1, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0083 : BasePool := (.node gPool2p55_pool55_part_0081
    gPool2p55_pool55_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0084 : BasePool := (.node gPool2p55_pool55_part_0080
    gPool2p55_pool55_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0085 : BasePool := (.leaf ⟨((3329, -80, -4828), (4672,
    1535,
    3196), (1220, -5660, 935)), 3, 2, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0086 : BasePool := (.leaf ⟨((-2431, -3740, -3808),
    (-2492,
    -2905, 4444),
    (-4720, 3460, -385)), 3, 2, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0087 : BasePool := (.node gPool2p55_pool55_part_0085
    gPool2p55_pool55_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0088 : BasePool := (.leaf ⟨((2399, 1720, -5068), (-2632,
    5215, 524),
    (4660, 2060, 2905)), 3, 2, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0089 : BasePool := (.leaf ⟨((-5033, -2200, 2056), (1240,
    2135, 5320), (-2744,
    5000, -1367)), 3, 2, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0090 : BasePool := (.node gPool2p55_pool55_part_0088
    gPool2p55_pool55_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0091 : BasePool := (.node gPool2p55_pool55_part_0087
    gPool2p55_pool55_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0092 : BasePool := (.node gPool2p55_pool55_part_0084
    gPool2p55_pool55_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0093 : BasePool := (.node gPool2p55_pool55_part_0077
    gPool2p55_pool55_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0094 : BasePool := (.leaf ⟨((3553, -4420, -1496),
    (-4420, -2585, -2860), (1496, 2860, -4897)), 3, 2, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0095 : BasePool := (.leaf ⟨((-2585, -2356, 4708),
    (-5260, 1375, -2200), (-220, -5192, -2719)), 3, 6, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0096 : BasePool := (.node gPool2p55_pool55_part_0094
    gPool2p55_pool55_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0097 : BasePool := (.leaf ⟨((-3935, -2380,
    -3640), (2828, 2329, -4580), (3304, -4828, -415)), 4, 1, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0098 : BasePool := (.leaf ⟨((-2537, 2384, -4720),
    (4016, -2537, -3440), (-3440, -4720, -535)), 4, 1, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0099 : BasePool := (.node gPool2p55_pool55_part_0097
    gPool2p55_pool55_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0100 : BasePool := (.node gPool2p55_pool55_part_0096
    gPool2p55_pool55_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0101 : BasePool := (.leaf ⟨((4895,
    760, -3140), (-2936, 3425, -3748), (1348, 4700, 3239)), 4, 2, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0102 : BasePool := (.leaf ⟨((1535, -1760,
    5380), (-5456, 1025, 1892), (-1508, -5500, -1369)), 4, 2, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0103 : BasePool := (.node gPool2p55_pool55_part_0101
    gPool2p55_pool55_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0104 : BasePool := (.leaf ⟨((3713, 1180,
    4384), (4540, -985, -3580), (16, 5660, -1537)), 4, 2, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0105 : BasePool := (.leaf ⟨((-2023, 2380, -4964),
    (3820, 4415, 560), (3964, -3040, -3073)), 4, 2, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0106 : BasePool := (.node gPool2p55_pool55_part_0104
    gPool2p55_pool55_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0107 : BasePool := (.node gPool2p55_pool55_part_0103
    gPool2p55_pool55_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0108 : BasePool := (.node gPool2p55_pool55_part_0100
    gPool2p55_pool55_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0109 : BasePool := (.leaf ⟨((-1753, 100, 5596), (5540,
    865,
    1720), (-796, 5800, -353)), 4, 2, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0110 : BasePool := (.leaf ⟨((-1319,
    5492, 1580), (-4660, -95, -3560), (-3308, -2056, 4385)), 4, 4, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0111 : BasePool := (.node gPool2p55_pool55_part_0109
    gPool2p55_pool55_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0112 : BasePool := (.leaf ⟨((-3073, 3964, 3040), (-4964,
    -2023, -2380), (-560, -3820, 4415)), 4, 4, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0113 : BasePool := (.leaf ⟨((865, 4580, 3560), (-1948,
    -3161, 4540), (5464, -1852, 1055)), 4, 4, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0114 : BasePool := (.node gPool2p55_pool55_part_0112
    gPool2p55_pool55_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0115 : BasePool := (.node gPool2p55_pool55_part_0111
    gPool2p55_pool55_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0116 : BasePool := (.leaf ⟨((3161, 52, -4940), (4940,
    -95,
    3160), (-52, -5864, -95)), 4, 4, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0117 : BasePool := (.leaf ⟨((799, -2632, 5180), (4760,
    3295,
    940), (-3332, 4076, 2585)), 4, 4, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0118 : BasePool := (.node gPool2p55_pool55_part_0116
    gPool2p55_pool55_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0119 : BasePool := (.leaf ⟨((665, 2140, -5420), (4060,
    3743,
    1976), (4180, -3976, -1057)), 4, 6, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0120 : BasePool := (.leaf ⟨((535,
    3728, 4496), (2320, -4279, 3272), (5360, 1480, -1865)), 4, 6, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0121 : BasePool := (.node gPool2p55_pool55_part_0119
    gPool2p55_pool55_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0122 : BasePool := (.node gPool2p55_pool55_part_0118
    gPool2p55_pool55_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0123 : BasePool := (.node gPool2p55_pool55_part_0115
    gPool2p55_pool55_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0124 : BasePool := (.node gPool2p55_pool55_part_0108
    gPool2p55_pool55_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0125 : BasePool := (.node gPool2p55_pool55_part_0093
    gPool2p55_pool55_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0126 : BasePool := (.node gPool2p55_pool55_part_0062
    gPool2p55_pool55_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0127 : BasePool := (.leaf ⟨((-3815, 308, -4444), (2420,
    -4769, -2408), (-3740, -3400,
    2975)), 4, 6, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0128 : BasePool := (.leaf ⟨((5015, 1888, -2384), (2720,
    -4841, 1888), (-1360, -2720,
    -5015)), 4, 6, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0129 : BasePool := (.node gPool2p55_pool55_part_0127
    gPool2p55_pool55_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0130 : BasePool := (.leaf ⟨((-5287, 884, 2380), (1484,
    5537,
    1240), (-2060, 1720,
    -5215)), 2, 1, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0131 : BasePool := (.leaf ⟨((1895, -340, -5540), (-5548,
    -289, -1880), (-164, 5848,
    -415)), 2, 1, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0132 : BasePool := (.node gPool2p55_pool55_part_0130
    gPool2p55_pool55_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0133 : BasePool := (.node gPool2p55_pool55_part_0129
    gPool2p55_pool55_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0134 : BasePool := (.leaf ⟨((-3937, 2216, -3740), (-3784,
    737, 4420),
    (2140, 5380, 935)), 2, 4, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0135 : BasePool := (.leaf ⟨((935, 4940, -3020), (340,
    3007,
    5024), (5780, -976,
    193)), 2, 6, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0136 : BasePool := (.node gPool2p55_pool55_part_0134
    gPool2p55_pool55_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0137 : BasePool := (.leaf ⟨((-425, -5752, -1064), (3400,
    -1111, 4648), (-4760,
    -280, 3415)), 3, 6, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0138 : BasePool := (.leaf ⟨((765, -5670, -1290), (-5814,
    -723, -270), (102, 1314,
    -5715)), 0, 4, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0139 : BasePool := (.node gPool2p55_pool55_part_0137
    gPool2p55_pool55_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0140 : BasePool := (.node gPool2p55_pool55_part_0136
    gPool2p55_pool55_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0141 : BasePool := (.node gPool2p55_pool55_part_0133
    gPool2p55_pool55_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0142 : BasePool := (.leaf ⟨((-3679, 4328, -1460), (4120,
    2335,
    -3460), (-1972, -3196, -4505)), 2, 1, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0143 : BasePool := (.leaf ⟨((-4995, -1734, -2538), (1290,
    3213,
    -4734), (2790, -4590, -2355)), 0, 6, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0144 : BasePool := (.node gPool2p55_pool55_part_0142
    gPool2p55_pool55_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0145 : BasePool := (.leaf ⟨((-2615, 1600, 5000), (4000,
    4225, 740), (-3400, 3740, -2975)), 2, 0, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0146 : BasePool := (.leaf ⟨((-4995, 1734, 2538), (-1290,
    3213,
    -4734), (-2790, -4590, -2355)), 0, 6, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0147 : BasePool := (.node gPool2p55_pool55_part_0145
    gPool2p55_pool55_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0148 : BasePool := (.node gPool2p55_pool55_part_0144
    gPool2p55_pool55_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0149 : BasePool := (.leaf ⟨((1825, -2900, -4760),
    (-3052, -4711, 1700), (-4664, 1948, -2975)), 1, 1, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0150 : BasePool := (.leaf ⟨((-4385, 520, 3860), (3512,
    3041, 3580), (-1684, 4988, -2585)), 2, 1, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0151 : BasePool := (.node gPool2p55_pool55_part_0149
    gPool2p55_pool55_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0152 : BasePool := (.leaf ⟨((4895, -760, -3140), (-472,
    5471, -2060), (3196, 1972, 4505)), 2, 4, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0153 : BasePool := (.leaf ⟨((679, 5572, 1700), (3260,
    1055,
    -4760), (-4828, 1496, -2975)), 2, 1, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0154 : BasePool := (.node gPool2p55_pool55_part_0152
    gPool2p55_pool55_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0155 : BasePool := (.node gPool2p55_pool55_part_0151
    gPool2p55_pool55_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0156 : BasePool := (.node gPool2p55_pool55_part_0148
    gPool2p55_pool55_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0157 : BasePool := (.node gPool2p55_pool55_part_0141
    gPool2p55_pool55_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0158 : BasePool := (.leaf ⟨((-2615,
    -5120, 1160), (-4352, 2839, 2720), (-2936, 352, -5065)), 2, 1, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0159 : BasePool := (.leaf ⟨((935, -4940,
    3020), (-340, 3007, 5024), (-5780, -976, 193)), 3, 6, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0160 : BasePool := (.node gPool2p55_pool55_part_0158
    gPool2p55_pool55_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0161 : BasePool := (.leaf ⟨((765, -4230,
    3990), (-5814, -627, 450), (102, -4014, -4275)), 0, 1, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0162 : BasePool := (.leaf ⟨((4275, -3978, 546),
    (-3510, -3315, 3330), (-1950, -2754, -4797)), 0, 5, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0163 : BasePool := (.node gPool2p55_pool55_part_0161
    gPool2p55_pool55_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0164 : BasePool := (.node gPool2p55_pool55_part_0160
    gPool2p55_pool55_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0165 : BasePool := (.leaf ⟨((2835,
    -3690, 3570), (1638, 4515, 3366), (-4866, -630, 3213)), 0, 3, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0166 : BasePool := (.leaf ⟨((1535, -3460,
    4480), (-4636, 1895, 3052), (-3248, -4340, -2239)), 2, 2, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0167 : BasePool := (.node gPool2p55_pool55_part_0165
    gPool2p55_pool55_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0168 : BasePool := (.leaf ⟨((-4265,
    3640, -1720), (-3976, -3415, 2632), (632, 3080, 4951)), 2, 2, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0169 : BasePool := (.leaf ⟨((-3241, -3400,
    -3512), (-4088, -425, 4184), (-2680, 4760, -2135)), 2, 3, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0170 : BasePool := (.node gPool2p55_pool55_part_0168
    gPool2p55_pool55_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0171 : BasePool := (.node gPool2p55_pool55_part_0167
    gPool2p55_pool55_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0172 : BasePool := (.node gPool2p55_pool55_part_0164
    gPool2p55_pool55_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0173 : BasePool := (.leaf ⟨((-2335, -1468, 5176), (1220,
    5351, 2068), (-5240, 1900, -1825)), 2, 5, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0174 : BasePool := (.leaf ⟨((415, -164, -5848), (5540,
    1895,
    340), (1880, -5548, 289)), 2, 6, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0175 : BasePool := (.node gPool2p55_pool55_part_0173
    gPool2p55_pool55_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0176 : BasePool := (.leaf ⟨((-865, 3560, -4580), (-3400,
    -4063, -2516), (-4700, 2284, 2663)), 2, 6, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0177 : BasePool := (.leaf ⟨((2399, 2632, -4660), (-1720,
    5215, 2060), (5068, 524, 2905)), 3, 1, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0178 : BasePool := (.node gPool2p55_pool55_part_0176
    gPool2p55_pool55_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0179 : BasePool := (.node gPool2p55_pool55_part_0175
    gPool2p55_pool55_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0180 : BasePool := (.leaf ⟨((-1753, 5596, -100), (-796,
    -353, -5800), (-5540, -1720, 865)), 3, 1, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0181 : BasePool := (.leaf ⟨((425, -2600, 5240), (1768,
    -4951, -2600), (5576, 1768, 425)), 3, 1, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0182 : BasePool := (.node gPool2p55_pool55_part_0180
    gPool2p55_pool55_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0183 : BasePool := (.leaf ⟨((935, -2420, -5260), (-1292,
    -5281, 2200), (-5644, 808, -1375)), 3, 1, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0184 : BasePool := (.leaf ⟨((4063, -3880, 1684), (-3400,
    -4385, -1900), (2516, 340, -5287)), 3, 2, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0185 : BasePool := (.node gPool2p55_pool55_part_0183
    gPool2p55_pool55_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0186 : BasePool := (.node gPool2p55_pool55_part_0182
    gPool2p55_pool55_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0187 : BasePool := (.node gPool2p55_pool55_part_0179
    gPool2p55_pool55_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0188 : BasePool := (.node gPool2p55_pool55_part_0172
    gPool2p55_pool55_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0189 : BasePool := (.node gPool2p55_pool55_part_0157
    gPool2p55_pool55_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0190 : BasePool := (.leaf ⟨((3295, -940, -4760), (-4076,
    2585, -3332), (2632, 5180,
    799)), 3, 3, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0191 : BasePool := (.leaf ⟨((3895, -3160, 3040), (-4184,
    -3895, 1312), (1312, -3040,
    -4841)), 3, 3, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0192 : BasePool := (.node gPool2p55_pool55_part_0190
    gPool2p55_pool55_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0193 : BasePool := (.leaf ⟨((-3937, 2140, -3784), (3740,
    -935, -4420), (-2216,
    -5380, -737)), 3, 3, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0194 : BasePool := (.leaf ⟨((-3553, 3400, -3196), (-760,
    -4385, -3820), (-4604,
    -1900, 3097)), 3, 3, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0195 : BasePool := (.node gPool2p55_pool55_part_0193
    gPool2p55_pool55_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0196 : BasePool := (.node gPool2p55_pool55_part_0192
    gPool2p55_pool55_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0197 : BasePool := (.leaf ⟨((-5209, 2212, -1540), (-1820,
    -415,
    5560), (1988, 5416, 1055)), 3, 4, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0198 : BasePool := (.leaf ⟨((-5185, -1904, -1972),
    (-2560,
    1855,
    4940), (-980, 5228, -2471)), 3, 5, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0199 : BasePool := (.node gPool2p55_pool55_part_0197
    gPool2p55_pool55_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0200 : BasePool := (.leaf ⟨((985, -4540, 3580), (-1180,
    -3713, -4384), (5660, 16, -1537)), 3, 5, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0201 : BasePool := (.leaf ⟨((-3785, 4448, -536), (-2720,
    -2839,
    -4352), (-3560, -2560, 3895)), 3, 5, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0202 : BasePool := (.node gPool2p55_pool55_part_0200
    gPool2p55_pool55_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0203 : BasePool := (.node gPool2p55_pool55_part_0199
    gPool2p55_pool55_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0204 : BasePool := (.node gPool2p55_pool55_part_0196
    gPool2p55_pool55_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0205 : BasePool := (.leaf ⟨((415, -4828,
    3304), (4580, 2329, 2828), (-3640, 2380, 3935)), 3, 6, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0206 : BasePool := (.leaf ⟨((-4135, 700, 4100),
    (1820, 5503, 896), (-3740, 1904, -4097)), 3, 6, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0207 : BasePool := (.node gPool2p55_pool55_part_0205
    gPool2p55_pool55_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0208 : BasePool := (.leaf ⟨((4895, 1348, 2936),
    (-3140, 3239, 3748), (-760, -4700, 3425)), 3, 6, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0209 : BasePool := (.leaf ⟨((-935, -340, -5780), (4940,
    3007, -976), (3020, -5024, -193)), 3, 6, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0210 : BasePool := (.node gPool2p55_pool55_part_0208
    gPool2p55_pool55_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0211 : BasePool := (.node gPool2p55_pool55_part_0207
    gPool2p55_pool55_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0212 : BasePool := (.leaf ⟨((1985, 4084, -3712),
    (2860, -4135, -3020), (-4720, -788, -3391)), 3, 6, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0213 : BasePool := (.leaf ⟨((-3607, 4624, 80), (1424,
    1207, -5560), (-4400, -3400, -1865)), 3, 1, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0214 : BasePool := (.node gPool2p55_pool55_part_0212
    gPool2p55_pool55_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0215 : BasePool := (.leaf ⟨((-2177, 4964, -2240),
    (964, -2023, -5420), (-5360, -2380, -65)), 3, 1, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0216 : BasePool := (.leaf ⟨((3815, 2420, -3740), (-4180,
    3647, -1904), (1540, 3904, 4097)), 2, 5, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0217 : BasePool := (.node gPool2p55_pool55_part_0215
    gPool2p55_pool55_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0218 : BasePool := (.node gPool2p55_pool55_part_0214
    gPool2p55_pool55_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0219 : BasePool := (.node gPool2p55_pool55_part_0211
    gPool2p55_pool55_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0220 : BasePool := (.node gPool2p55_pool55_part_0204
    gPool2p55_pool55_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0221 : BasePool := (.leaf ⟨((-5185, 1708, 2144), (-2380,
    -5081, -1708), (1360, -2380, 5185)), 3, 5, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0222 : BasePool := (.leaf ⟨((-1855, 4660, -3040), (4940,
    -95, -3160), (-2560, -3560, -3895)), 3, 0, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0223 : BasePool := (.node gPool2p55_pool55_part_0221
    gPool2p55_pool55_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0224 : BasePool := (.leaf ⟨((-115, -2714, 5198), (-4370,
    -3427, -1886), (3910, -3910, -1955)), 3, 5, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0225 : BasePool := (.leaf ⟨((985, 5236, -2452), (140,
    2465,
    5320), (5780, -952, 289)), 2, 5, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0226 : BasePool := (.node gPool2p55_pool55_part_0224
    gPool2p55_pool55_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0227 : BasePool := (.node gPool2p55_pool55_part_0223
    gPool2p55_pool55_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0228 : BasePool := (.leaf ⟨((-1535, 4636, 3248), (-3460,
    1895, -4340), (-4480, -3052, 2239)), 2, 5, 11,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0229 : BasePool := (.leaf ⟨((-1985, 2860, -4720), (-2420,
    4057, 3476), (4960, 3124, -193)), 2, 5, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0230 : BasePool := (.node gPool2p55_pool55_part_0228
    gPool2p55_pool55_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0231 : BasePool := (.leaf ⟨((-425, -5800, 760), (-5848,
    439,
    80), (-136, -752, -5815)), 3, 4, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0232 : BasePool := (.leaf ⟨((-4865, -1700, -2800), (1220,
    -5593, 1276), (-3040, 476, 4993)), 2, 5, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0233 : BasePool := (.node gPool2p55_pool55_part_0231
    gPool2p55_pool55_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0234 : BasePool := (.node gPool2p55_pool55_part_0230
    gPool2p55_pool55_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0235 : BasePool := (.node gPool2p55_pool55_part_0227
    gPool2p55_pool55_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0236 : BasePool := (.leaf ⟨((4505, -3196, 1972), (-3460,
    -2335, 4120), (-1460, -4328,
    -3679)), 2, 5, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0237 : BasePool := (.leaf ⟨((2615, -1720, 4960), (-3400,
    -4777, 136), (4000, -2936,
    -3127)), 2, 6, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0238 : BasePool := (.node gPool2p55_pool55_part_0236
    gPool2p55_pool55_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0239 : BasePool := (.leaf ⟨((2329, -4828, 2380), (4580,
    415,
    -3640), (2828, 3304,
    3935)), 3, 1, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0240 : BasePool := (.leaf ⟨((3967, -3356, 2720), (-3644,
    -4583, -340), (2320, -1460,
    -5185)), 2, 4, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0241 : BasePool := (.node gPool2p55_pool55_part_0239
    gPool2p55_pool55_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0242 : BasePool := (.node gPool2p55_pool55_part_0238
    gPool2p55_pool55_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0243 : BasePool := (.leaf ⟨((-1053, -4770, -3246),
    (-2754,
    3315, -3978),
    (5070, 810, -2835)), 0, 3, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0244 : BasePool := (.leaf ⟨((-3679, -4120, 1972), (-4328,
    2335, -3196),
    (1460, -3460, -4505)), 2, 3, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0245 : BasePool := (.node gPool2p55_pool55_part_0243
    gPool2p55_pool55_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0246 : BasePool := (.leaf ⟨((-5849, 340, -268), (268,
    5695,
    1376),
    (340, 1360, -5695)), 2, 3, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0247 : BasePool := (.leaf ⟨((-679, 4828, 3260), (-1700,
    2975, -4760), (-5572,
    -1496, 1055)), 3, 1, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0248 : BasePool := (.node gPool2p55_pool55_part_0246
    gPool2p55_pool55_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0249 : BasePool := (.node gPool2p55_pool55_part_0245
    gPool2p55_pool55_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0250 : BasePool := (.node gPool2p55_pool55_part_0242
    gPool2p55_pool55_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0251 : BasePool := (.node gPool2p55_pool55_part_0235
    gPool2p55_pool55_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0252 : BasePool := (.node gPool2p55_pool55_part_0220
    gPool2p55_pool55_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0253 : BasePool := (.node gPool2p55_pool55_part_0189
    gPool2p55_pool55_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0254 : BasePool := (.node gPool2p55_pool55_part_0126
    gPool2p55_pool55_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0255 : BasePool := (.leaf ⟨((5695, 1360, -340), (1040,
    -3145, 4840), (940, -4760, -3295)), 2, 0, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0256 : BasePool := (.leaf ⟨((-1865,
    3400, 4400), (-5560, -1207, -1424), (80, -4624, 3607)), 2, 6, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0257 : BasePool := (.node gPool2p55_pool55_part_0255
    gPool2p55_pool55_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0258 : BasePool := (.leaf ⟨((-5569,
    -1600, -908), (1808, -4225, -3644), (340, -3740, 4505)), 2, 3, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0259 : BasePool := (.leaf ⟨((-4163, 1334,
    -3910), (2530, -3565, -3910), (-3266, -4462, 1955)), 4, 4, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0260 : BasePool := (.node gPool2p55_pool55_part_0258
    gPool2p55_pool55_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0261 : BasePool := (.node gPool2p55_pool55_part_0257
    gPool2p55_pool55_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0262 : BasePool := (.leaf ⟨((2585, -220, -5260), (940,
    5785,
    220), (5180, -940, 2585)), 1, 0, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0263 : BasePool := (.leaf ⟨((5185,
    -80, 2740), (-1360, 5015, 2720), (-2380, -3040, 4415)), 1, 0, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0264 : BasePool := (.node gPool2p55_pool55_part_0262
    gPool2p55_pool55_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0265 : BasePool := (.leaf ⟨((2615,
    3400, 4000), (-5000, 2975, 740), (-1600, -3740, 4225)), 4, 0, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0266 : BasePool := (.leaf ⟨((865, -4580,
    -3560), (1948, -3161, 4540), (-5464, -1852, 1055)), 1, 1, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0267 : BasePool := (.node gPool2p55_pool55_part_0265
    gPool2p55_pool55_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0268 : BasePool := (.node gPool2p55_pool55_part_0264
    gPool2p55_pool55_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0269 : BasePool := (.node gPool2p55_pool55_part_0261
    gPool2p55_pool55_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0270 : BasePool := (.leaf ⟨((-1319, -5492, -1580), (4660,
    -95, -3560), (3308, -2056, 4385)), 1, 1, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0271 : BasePool := (.leaf ⟨((3161, -52, 4940), (-4940,
    -95,
    3160), (52, -5864, -95)), 1, 1, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0272 : BasePool := (.node gPool2p55_pool55_part_0270
    gPool2p55_pool55_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0273 : BasePool := (.leaf ⟨((799, 2632, -5180), (-4760,
    3295, 940), (3332, 4076, 2585)), 1, 1, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0274 : BasePool := (.leaf ⟨((1535,
    1760, -5380), (5456, 1025, 1892), (1508, -5500, -1369)), 1, 3, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0275 : BasePool := (.node gPool2p55_pool55_part_0273
    gPool2p55_pool55_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0276 : BasePool := (.node gPool2p55_pool55_part_0272
    gPool2p55_pool55_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0277 : BasePool := (.leaf ⟨((4895, -760, 3140), (2936,
    3425,
    -3748), (-1348, 4700, 3239)), 1, 3, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0278 : BasePool := (.leaf ⟨((3713,
    -1180, -4384), (-4540, -985, -3580), (-16, 5660, -1537)), 1, 3, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0279 : BasePool := (.node gPool2p55_pool55_part_0277
    gPool2p55_pool55_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0280 : BasePool := (.leaf ⟨((-2023, -2380, 4964), (-3820,
    4415, 560), (-3964, -3040, -3073)), 1, 3, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0281 : BasePool := (.leaf ⟨((-1753, -100, -5596), (-5540,
    865, 1720), (796, 5800, -353)), 1, 3, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0282 : BasePool := (.node gPool2p55_pool55_part_0280
    gPool2p55_pool55_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0283 : BasePool := (.node gPool2p55_pool55_part_0279
    gPool2p55_pool55_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0284 : BasePool := (.node gPool2p55_pool55_part_0276
    gPool2p55_pool55_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0285 : BasePool := (.node gPool2p55_pool55_part_0269
    gPool2p55_pool55_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0286 : BasePool := (.leaf ⟨((-2537, -2384, 4720), (-4016,
    -2537, -3440), (3440, -4720,
    -535)), 1, 4, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0287 : BasePool := (.leaf ⟨((-3815, -308, 4444), (-2420,
    -4769, -2408), (3740, -3400,
    2975)), 1, 6, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0288 : BasePool := (.node gPool2p55_pool55_part_0286
    gPool2p55_pool55_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0289 : BasePool := (.leaf ⟨((535, -3728, -4496), (-2320,
    -4279, 3272), (-5360,
    1480, -1865)), 1, 6, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0290 : BasePool := (.leaf ⟨((665, -2140, 5420), (-4060,
    3743, 1976), (-4180, -3976,
    -1057)), 1, 6, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0291 : BasePool := (.node gPool2p55_pool55_part_0289
    gPool2p55_pool55_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0292 : BasePool := (.node gPool2p55_pool55_part_0288
    gPool2p55_pool55_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0293 : BasePool := (.leaf ⟨((5015, -1888, 2384), (-2720,
    -4841, 1888),
    (1360, -2720, -5015)), 1, 6, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0294 : BasePool := (.leaf ⟨((3329, 80, 4828), (-4672,
    1535,
    3196), (-1220,
    -5660, 935)), 2, 3, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0295 : BasePool := (.node gPool2p55_pool55_part_0293
    gPool2p55_pool55_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0296 : BasePool := (.leaf ⟨((-5033, 2200, -2056), (-1240,
    2135, 5320), (2744,
    5000, -1367)), 2, 3, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0297 : BasePool := (.leaf ⟨((2399, -1720, 5068), (2632,
    5215, 524), (-4660, 2060,
    2905)), 2, 3, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0298 : BasePool := (.node gPool2p55_pool55_part_0296
    gPool2p55_pool55_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0299 : BasePool := (.node gPool2p55_pool55_part_0295
    gPool2p55_pool55_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0300 : BasePool := (.node gPool2p55_pool55_part_0292
    gPool2p55_pool55_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0301 : BasePool := (.leaf ⟨((-2431, 3740, 3808), (2492,
    -2905,
    4444), (4720, 3460, -385)), 2, 3, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0302 : BasePool := (.leaf ⟨((3553, 4420, 1496), (4420,
    -2585, -2860),
    (-1496, 2860, -4897)), 2, 3, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0303 : BasePool := (.node gPool2p55_pool55_part_0301
    gPool2p55_pool55_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0304 : BasePool := (.leaf ⟨((-3415, -280, -4760), (-4648,
    -1111,
    3400), (-1064, 5752, 425)), 2, 4, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0305 : BasePool := (.leaf ⟨((-193, -976, -5780), (-5024,
    3007, -340),
    (3020, 4940, -935)), 2, 4, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0306 : BasePool := (.node gPool2p55_pool55_part_0304
    gPool2p55_pool55_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0307 : BasePool := (.node gPool2p55_pool55_part_0303
    gPool2p55_pool55_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0308 : BasePool := (.leaf ⟨((-1975, -4760, -2800), (616,
    -3145, 4912), (-5488, 1360, 1559)), 3, 3, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0309 : BasePool := (.leaf ⟨((-551, 2900, 5068), (5332,
    -1825,
    1624), (2380, 4760, -2465)), 3, 3, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0310 : BasePool := (.node gPool2p55_pool55_part_0308
    gPool2p55_pool55_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0311 : BasePool := (.leaf ⟨((415, 4580, 3640), (-4828,
    2329,
    -2380), (-3304, -2828, 3935)), 3, 4, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0312 : BasePool := (.leaf ⟨((-2719, -1892, 4840), (-3740,
    4505,
    -340), (-3608, -3244, -3295)), 4, 1, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0313 : BasePool := (.node gPool2p55_pool55_part_0311
    gPool2p55_pool55_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0314 : BasePool := (.node gPool2p55_pool55_part_0310
    gPool2p55_pool55_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0315 : BasePool := (.node gPool2p55_pool55_part_0307
    gPool2p55_pool55_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0316 : BasePool := (.node gPool2p55_pool55_part_0300
    gPool2p55_pool55_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0317 : BasePool := (.node gPool2p55_pool55_part_0285
    gPool2p55_pool55_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0318 : BasePool := (.leaf ⟨((5705, 1240, -560), (-1192,
    5719, 520), (656, -392, 5815)), 4, 1, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0319 : BasePool := (.leaf ⟨((4009,
    -88, 4280), (3160, -3895, -3040), (2888, 4384, -2615)), 4, 1, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0320 : BasePool := (.node gPool2p55_pool55_part_0318
    gPool2p55_pool55_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0321 : BasePool := (.leaf ⟨((1111,
    -5752, -280), (-3400, -425, -4760), (4648, 1064, -3415)), 4, 1, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0322 : BasePool := (.leaf ⟨((1367, -2744,
    -5000), (-2056, -5033, 2200), (-5320, 1240, -2135)), 4, 1, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0323 : BasePool := (.node gPool2p55_pool55_part_0321
    gPool2p55_pool55_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0324 : BasePool := (.node gPool2p55_pool55_part_0320
    gPool2p55_pool55_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0325 : BasePool := (.leaf ⟨((3241, 4760, 1112), (-4888,
    3145, 784), (40, -1360, 5705)), 4, 3, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0326 : BasePool := (.leaf ⟨((-4385,
    -3820, -760), (2732, -2201, -4700), (2776, -3868, 3425)), 4, 4, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0327 : BasePool := (.node gPool2p55_pool55_part_0325
    gPool2p55_pool55_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0328 : BasePool := (.leaf ⟨((-4447, 1396, -3560), (-2804,
    -4903, 1580), (-2600, 2900, 4385)), 4, 4, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0329 : BasePool := (.leaf ⟨((2399, 5068, 1720), (4660,
    -2905, 2060), (2632, 524, -5215)), 4, 4, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0330 : BasePool := (.node gPool2p55_pool55_part_0328
    gPool2p55_pool55_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0331 : BasePool := (.node gPool2p55_pool55_part_0327
    gPool2p55_pool55_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0332 : BasePool := (.node gPool2p55_pool55_part_0324
    gPool2p55_pool55_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0333 : BasePool := (.leaf ⟨((-425, 5752, 1064), (-3400,
    -1111, 4648), (4760, -280, 3415)), 2, 6, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0334 : BasePool := (.leaf ⟨((-3937, -2216, 3740), (3784,
    737, 4420), (-2140, 5380, 935)), 3, 1, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0335 : BasePool := (.node gPool2p55_pool55_part_0333
    gPool2p55_pool55_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0336 : BasePool := (.leaf ⟨((1895, 340, 5540), (5548,
    -289,
    -1880), (164, 5848, -415)), 3, 4, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0337 : BasePool := (.leaf ⟨((765, 5670, 1290), (5814,
    -723,
    -270), (-102, 1314, -5715)), 0, 1, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0338 : BasePool := (.node gPool2p55_pool55_part_0336
    gPool2p55_pool55_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0339 : BasePool := (.node gPool2p55_pool55_part_0335
    gPool2p55_pool55_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0340 : BasePool := (.leaf ⟨((-3679, -4328, 1460), (-4120,
    2335, -3460), (1972, -3196, -4505)), 3, 4, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0341 : BasePool := (.leaf ⟨((4895, 760, 3140), (472,
    5471,
    -2060), (-3196, 1972, 4505)), 3, 1, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0342 : BasePool := (.node gPool2p55_pool55_part_0340
    gPool2p55_pool55_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0343 : BasePool := (.leaf ⟨((-4385, -520, -3860), (-3512,
    3041, 3580), (1684, 4988, -2585)), 3, 4, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0344 : BasePool := (.leaf ⟨((1825, 2900, 4760), (3052,
    -4711, 1700), (4664, 1948, -2975)), 4, 4, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0345 : BasePool := (.node gPool2p55_pool55_part_0343
    gPool2p55_pool55_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0346 : BasePool := (.node gPool2p55_pool55_part_0342
    gPool2p55_pool55_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0347 : BasePool := (.node gPool2p55_pool55_part_0339
    gPool2p55_pool55_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0348 : BasePool := (.node gPool2p55_pool55_part_0332
    gPool2p55_pool55_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0349 : BasePool := (.leaf ⟨((679, -5572, -1700), (-3260,
    1055, -4760), (4828, 1496,
    -2975)), 3, 4, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0350 : BasePool := (.leaf ⟨((-2615, 5120, -1160), (4352,
    2839, 2720), (2936, 352, -5065)),
    3, 4, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0351 : BasePool := (.node gPool2p55_pool55_part_0349
    gPool2p55_pool55_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0352 : BasePool := (.leaf ⟨((-5287, -884, -2380), (-1484,
    5537, 1240), (2060, 1720,
    -5215)), 3, 4, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0353 : BasePool := (.leaf ⟨((5085, 2922, -54), (-2490,
    4275,
    -3150), (-1530, 2754,
    4947)), 0, 5, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0354 : BasePool := (.node gPool2p55_pool55_part_0352
    gPool2p55_pool55_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0355 : BasePool := (.node gPool2p55_pool55_part_0351
    gPool2p55_pool55_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0356 : BasePool := (.leaf ⟨((-1155, -1710, -5490), (5742,
    -45, -1194),
    (306, -5610, 1683)), 0, 2, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0357 : BasePool := (.leaf ⟨((3455, -3260, 3440), (-4540,
    -1055, 3560), (-1360,
    -4760, -3145)), 3, 0, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0358 : BasePool := (.node gPool2p55_pool55_part_0356
    gPool2p55_pool55_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0359 : BasePool := (.leaf ⟨((5085, 870, -2790), (2490,
    -4221, 3222),
    (-1530, -3978, -4029)), 0, 5, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0360 : BasePool := (.leaf ⟨((5665, -980, -1160), (1388,
    5159, 2420), (616,
    -2612, 5215)), 1, 1, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0361 : BasePool := (.node gPool2p55_pool55_part_0359
    gPool2p55_pool55_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0362 : BasePool := (.node gPool2p55_pool55_part_0358
    gPool2p55_pool55_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0363 : BasePool := (.node gPool2p55_pool55_part_0355
    gPool2p55_pool55_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0364 : BasePool := (.leaf ⟨((5719, 1192, 520), (-1240,
    5705,
    560), (-392, -656, 5815)), 1, 1, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0365 : BasePool := (.leaf ⟨((3937, -4184, 1180), (4216,
    4063, 340),
    (-1060, 620, 5735)), 1, 1, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0366 : BasePool := (.node gPool2p55_pool55_part_0364
    gPool2p55_pool55_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0367 : BasePool := (.leaf ⟨((-2665, -4720, 2240), (-3472,
    3479,
    3200), (-3904, 128, -4375)), 1, 1, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0368 : BasePool := (.leaf ⟨((2111, 5420, 752), (4748,
    -2215,
    2636),
    (2720, -340, -5185)), 1, 3, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0369 : BasePool := (.node gPool2p55_pool55_part_0367
    gPool2p55_pool55_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0370 : BasePool := (.node gPool2p55_pool55_part_0366
    gPool2p55_pool55_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0371 : BasePool := (.leaf ⟨((1537, 4384, 3580), (16,
    -3713,
    4540), (5660, -1180, -985)), 1, 4, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0372 : BasePool := (.leaf ⟨((-4777, 2936, -1720), (-136,
    -3127,
    -4960), (-3400, -4000, 2615)), 1, 4, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0373 : BasePool := (.node gPool2p55_pool55_part_0371
    gPool2p55_pool55_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0374 : BasePool := (.leaf ⟨((535, 3568, 4624), (-4720,
    2999, -1768), (-3440, -3560, 3145)), 1, 5, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0375 : BasePool := (.leaf ⟨((2849, -2968, 4180), (-2840,
    -4895, -1540), (4268, -1276, -3815)), 2, 1, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0376 : BasePool := (.node gPool2p55_pool55_part_0374
    gPool2p55_pool55_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0377 : BasePool := (.node gPool2p55_pool55_part_0373
    gPool2p55_pool55_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0378 : BasePool := (.node gPool2p55_pool55_part_0370
    gPool2p55_pool55_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0379 : BasePool := (.node gPool2p55_pool55_part_0363
    gPool2p55_pool55_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0380 : BasePool := (.node gPool2p55_pool55_part_0348
    gPool2p55_pool55_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0381 : BasePool := (.node gPool2p55_pool55_part_0317
    gPool2p55_pool55_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0382 : BasePool := (.leaf ⟨((-2329, -4372, -3140), (340,
    3295, -4840), (5372, -2104, -1055)), 2, 1, 18,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0383 : BasePool := (.leaf ⟨((-833, -5780, -544), (-5620,
    665, 1540), (-1456, 740, -5633)), 2, 2, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0384 : BasePool := (.node gPool2p55_pool55_part_0382
    gPool2p55_pool55_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0385 : BasePool := (.leaf ⟨((4513, -3020, 2216), (3700,
    4135, -1900), (-584, 2860, 5087)), 2, 3, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0386 : BasePool := (.leaf ⟨((4681, -3440, -808), (-2992,
    -3145, -3944), (1880, 3560, -4265)), 2, 3, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0387 : BasePool := (.node gPool2p55_pool55_part_0385
    gPool2p55_pool55_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0388 : BasePool := (.node gPool2p55_pool55_part_0384
    gPool2p55_pool55_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0389 : BasePool := (.leaf ⟨((-4225, -4000, -740), (-2032,
    1151, 5380), (-3524, 4132, -2215)), 2, 4,
    9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0390 : BasePool := (.leaf ⟨((289, 5848, -340), (3560, 95,
    4660), (4652, -436, -3545)), 2, 4, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0391 : BasePool := (.node gPool2p55_pool55_part_0389
    gPool2p55_pool55_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0392 : BasePool := (.leaf ⟨((-4297, -3304, -2240),
    (-3304,
    1097, 4720), (-2240, 4720, -2665)), 2, 4, 15,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0393 : BasePool := (.leaf ⟨((4777, 3064, -1480), (-136,
    -2377, -5360), (-3400, 4400, -1865)), 2, 4, 18,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0394 : BasePool := (.node gPool2p55_pool55_part_0392
    gPool2p55_pool55_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0395 : BasePool := (.node gPool2p55_pool55_part_0391
    gPool2p55_pool55_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0396 : BasePool := (.node gPool2p55_pool55_part_0388
    gPool2p55_pool55_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0397 : BasePool := (.leaf ⟨((-2335, 296, -5372), (40,
    -5855,
    -340), (-5380, -172,
    2329)), 2, 5, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0398 : BasePool := (.leaf ⟨((2335, 3196, 4328), (3460,
    -4505, 1460), (4120, 1972, -3679)),
    2, 5, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0399 : BasePool := (.node gPool2p55_pool55_part_0397
    gPool2p55_pool55_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0400 : BasePool := (.leaf ⟨((2663, 4084, 3260), (3916,
    863,
    -4280), (-3460, 4120, -2335)),
    3, 1, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0401 : BasePool := (.leaf ⟨((-961, -4448, -3700), (3440,
    -3455, 3260), (-4652, -1636, 3175)), 3, 1,
    8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0402 : BasePool := (.node gPool2p55_pool55_part_0400
    gPool2p55_pool55_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0403 : BasePool := (.node gPool2p55_pool55_part_0399
    gPool2p55_pool55_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0404 : BasePool := (.leaf ⟨((-1369, -1892, -5380), (5500,
    1025, -1760), (1508, -5456,
    1535)), 3, 1, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0405 : BasePool := (.leaf ⟨((-5785, 220, -940), (-388,
    -5759, 1040), (-884, 1088, 5695)),
    3, 1, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0406 : BasePool := (.node gPool2p55_pool55_part_0404
    gPool2p55_pool55_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0407 : BasePool := (.leaf ⟨((-3145, -4760, -1360),
    (-3736,
    1225, 4352), (-3248, 3200,
    -3689)), 3, 2, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0408 : BasePool := (.leaf ⟨((-3145, -4760, -1360), (-616,
    1975, -5488), (4912, -2800,
    -1559)), 3, 2, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0409 : BasePool := (.node gPool2p55_pool55_part_0407
    gPool2p55_pool55_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0410 : BasePool := (.node gPool2p55_pool55_part_0406
    gPool2p55_pool55_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0411 : BasePool := (.node gPool2p55_pool55_part_0403
    gPool2p55_pool55_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0412 : BasePool := (.node gPool2p55_pool55_part_0396
    gPool2p55_pool55_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0413 : BasePool := (.leaf ⟨((4169, 4120, -208), (3608,
    -3785, -2656), (-2000, 1760, -5225)), 3, 2, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0414 : BasePool := (.leaf ⟨((-3607, -4400, 1424), (80,
    -1865, -5560), (4624, -3400, 1207)), 3, 2, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0415 : BasePool := (.node gPool2p55_pool55_part_0413
    gPool2p55_pool55_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0416 : BasePool := (.leaf ⟨((-457, 520, -5824), (520,
    -5815, -560), (-5824, -560, 407)), 3, 3, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0417 : BasePool := (.leaf ⟨((-1249, -4568, -3460), (4840,
    1055,
    -3140), (3068, -3524, 3545)), 3, 4, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0418 : BasePool := (.node gPool2p55_pool55_part_0416
    gPool2p55_pool55_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0419 : BasePool := (.node gPool2p55_pool55_part_0415
    gPool2p55_pool55_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0420 : BasePool := (.leaf ⟨((665, 2140, 5420), (4060,
    3743, -1976), (-4180, 3976, -1057)), 3, 5, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0421 : BasePool := (.leaf ⟨((2975, 1948, 4664), (1700,
    4711,
    -3052), (-4760, 2900, 1825)), 3, 5, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0422 : BasePool := (.node gPool2p55_pool55_part_0420
    gPool2p55_pool55_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0423 : BasePool := (.leaf ⟨((-4057, -3476, -2420), (3124,
    -193, -4960), (2860, -4720, 1985)), 4, 1, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0424 : BasePool := (.leaf ⟨((-1129, -2720, -5072), (-928,
    -5015, 2896), (-5680, 1360, 535)), 4, 2, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0425 : BasePool := (.node gPool2p55_pool55_part_0423
    gPool2p55_pool55_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0426 : BasePool := (.node gPool2p55_pool55_part_0422
    gPool2p55_pool55_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0427 : BasePool := (.node gPool2p55_pool55_part_0419
    gPool2p55_pool55_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0428 : BasePool := (.leaf ⟨((-4135,
    -3740, -1820), (476, -2975, 5032), (-4132, 3400, 2401)), 4, 3, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0429 : BasePool := (.leaf ⟨((3743, 3976,
    2140), (-1976, -1057, 5420), (4060, -4180, 665)), 4, 4, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0430 : BasePool := (.node gPool2p55_pool55_part_0428
    gPool2p55_pool55_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0431 : BasePool := (.leaf ⟨((-1921,
    -5372, 1360), (2980, -2215, -4540), (4672, -796, 3455)), 4, 4, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0432 : BasePool := (.leaf ⟨((3895, 4352,
    536), (-2560, 2839, -4448), (-3560, 2720, 3785)), 4, 5, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0433 : BasePool := (.node gPool2p55_pool55_part_0431
    gPool2p55_pool55_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0434 : BasePool := (.node gPool2p55_pool55_part_0430
    gPool2p55_pool55_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0435 : BasePool := (.leaf ⟨((-4385, -3796, 872), (340,
    935,
    5780), (-3880, 4372, -479)), 4, 5, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0436 : BasePool := (.leaf ⟨((-2135,
    -712, -5416), (-5320, 1591, 1888), (1240, 5600, -1225)), 4, 5, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0437 : BasePool := (.node gPool2p55_pool55_part_0435
    gPool2p55_pool55_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0438 : BasePool := (.leaf ⟨((-4865, 3200, -700), (-2480,
    -4417, -2956), (-2140, -2156, 5017)), 4, 5, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0439 : BasePool := (.leaf ⟨((-5119, -1180, -2608), (892,
    -5735, 844), (-2720, 340, 5185)), 1, 3, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0440 : BasePool := (.node gPool2p55_pool55_part_0438
    gPool2p55_pool55_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0441 : BasePool := (.node gPool2p55_pool55_part_0437
    gPool2p55_pool55_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0442 : BasePool := (.node gPool2p55_pool55_part_0434
    gPool2p55_pool55_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0443 : BasePool := (.node gPool2p55_pool55_part_0427
    gPool2p55_pool55_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0444 : BasePool := (.node gPool2p55_pool55_part_0412
    gPool2p55_pool55_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0445 : BasePool := (.leaf ⟨((2303, -2980, 4496), (-5180,
    -2585, 940), (1504, -4340,
    -3647)), 1, 3, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0446 : BasePool := (.leaf ⟨((1855, 3040, 4660), (-2416,
    4865, -2212), (-5012, -1220,
    2791)), 1, 3, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0447 : BasePool := (.node gPool2p55_pool55_part_0445
    gPool2p55_pool55_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0448 : BasePool := (.leaf ⟨((5087, 2216, 1900), (584,
    -4513,
    3700), (2860, -3020,
    -4135)), 2, 1, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0449 : BasePool := (.leaf ⟨((3145, 1360, 4760), (4496,
    -3145, -2072), (2072, 4760,
    -2729)), 2, 2, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0450 : BasePool := (.node gPool2p55_pool55_part_0448
    gPool2p55_pool55_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0451 : BasePool := (.node gPool2p55_pool55_part_0447
    gPool2p55_pool55_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0452 : BasePool := (.leaf ⟨((-4327, 980, -3836), (2380,
    5185, -1360),
    (3164, -2560, -4223)), 2, 2, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0453 : BasePool := (.leaf ⟨((1481, -3040, 4792), (5408,
    -745, -2144), (1720,
    4960, 2615)), 2, 3, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0454 : BasePool := (.node gPool2p55_pool55_part_0452
    gPool2p55_pool55_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0455 : BasePool := (.leaf ⟨((-415, -1820, -5560), (2212,
    -5209, 1540),
    (-5416, -1988, 1055)), 3, 1, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0456 : BasePool := (.leaf ⟨((-2663, -2284, -4700),
    (-2516,
    -4063, 3400),
    (-4580, 3560, 865)), 3, 1, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0457 : BasePool := (.node gPool2p55_pool55_part_0455
    gPool2p55_pool55_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0458 : BasePool := (.node gPool2p55_pool55_part_0454
    gPool2p55_pool55_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0459 : BasePool := (.node gPool2p55_pool55_part_0451
    gPool2p55_pool55_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0460 : BasePool := (.leaf ⟨((1055, -3140, -4840),
    (-3524, 3545, -3068), (4568, 3460, -1249)), 3, 3, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0461 : BasePool := (.leaf ⟨((2975, -4760, 1700),
    (-4664, -1825, 3052), (-1948, -2900, -4711)), 3, 3, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0462 : BasePool := (.node gPool2p55_pool55_part_0460
    gPool2p55_pool55_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0463 : BasePool := (.leaf ⟨((3267, -3906,
    2910), (-4050, -4125, -990), (2706, -1458, -4995)), 0, 4, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0464 : BasePool := (.leaf ⟨((-1705, 2840,
    -4840), (-3992, -4169, -1040), (-3944, 2992, 3145)), 1, 4, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0465 : BasePool := (.node gPool2p55_pool55_part_0463
    gPool2p55_pool55_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0466 : BasePool := (.node gPool2p55_pool55_part_0462
    gPool2p55_pool55_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0467 : BasePool := (.leaf ⟨((-3455, 3440, -3260), (2816,
    4735, 2012), (3812, -380, -4441)), 3, 3, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0468 : BasePool := (.leaf ⟨((3007, 340, -5024), (4940,
    935,
    3020), (976, -5780, 193)), 1, 2, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0469 : BasePool := (.node gPool2p55_pool55_part_0467
    gPool2p55_pool55_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0470 : BasePool := (.leaf ⟨((4009, -88, -4280), (3160,
    -3895, 3040), (-2888, -4384, -2615)), 3, 1, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0471 : BasePool := (.leaf ⟨((-5325, 2142, 1206), (990,
    -765,
    5730), (2250, 5406, 333)), 0, 5, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0472 : BasePool := (.node gPool2p55_pool55_part_0470
    gPool2p55_pool55_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0473 : BasePool := (.node gPool2p55_pool55_part_0469
    gPool2p55_pool55_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0474 : BasePool := (.node gPool2p55_pool55_part_0466
    gPool2p55_pool55_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0475 : BasePool := (.node gPool2p55_pool55_part_0459
    gPool2p55_pool55_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0476 : BasePool := (.leaf ⟨((-5815, 80, -760), (-752,
    439,
    5800), (136, 5848, -425)), 1, 1, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0477 : BasePool := (.leaf ⟨((-1705, -4840, 2840), (2728,
    1879, 4840), (-4904, 2728, 1705)), 1, 1, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0478 : BasePool := (.node gPool2p55_pool55_part_0476
    gPool2p55_pool55_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0479 : BasePool := (.leaf ⟨((5081, -1708, -2380), (2380,
    5185, 1360), (1708, -2144, 5185)), 1, 4, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0480 : BasePool := (.leaf ⟨((-4697, 3004, 1820), (604,
    -2303, 5360), (3460, 4480, 1535)), 2, 1, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0481 : BasePool := (.node gPool2p55_pool55_part_0479
    gPool2p55_pool55_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0482 : BasePool := (.node gPool2p55_pool55_part_0478
    gPool2p55_pool55_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0483 : BasePool := (.leaf ⟨((-2585, 2980, 4340), (-5180,
    -2303, -1504), (940, -4496, 3647)), 2, 5, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0484 : BasePool := (.leaf ⟨((-2329, -5372, -340), (5380,
    -2335, 40), (-172, -296, 5855)), 3, 1, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0485 : BasePool := (.node gPool2p55_pool55_part_0483
    gPool2p55_pool55_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0486 : BasePool := (.leaf ⟨((4199, -3332, -2380), (1820,
    -1535, 5360), (-3668, -4576, -65)), 3, 4, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0487 : BasePool := (.leaf ⟨((-5665, -340, -1480), (1516,
    -935, -5588), (88, -5780, 991)), 1, 3, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0488 : BasePool := (.node gPool2p55_pool55_part_0486
    gPool2p55_pool55_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0489 : BasePool := (.node gPool2p55_pool55_part_0485
    gPool2p55_pool55_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0490 : BasePool := (.node gPool2p55_pool55_part_0482
    gPool2p55_pool55_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0491 : BasePool := (.leaf ⟨((-4865, -2140, -2480),
    (-2876,
    665, 5068), (-1568, 5420, -1601)), 3, 3, 8,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0492 : BasePool := (.leaf ⟨((-2975, 4760, -1700), (5032,
    2975, -476), (476, -1700, -5593)), 3, 3, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0493 : BasePool := (.node gPool2p55_pool55_part_0491
    gPool2p55_pool55_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0494 : BasePool := (.leaf ⟨((5325, -2250, -990), (-2394,
    -5283, -870), (-558, 1194, -5715)), 0, 4, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0495 : BasePool := (.leaf ⟨((-3455, 4540, 1360), (4708,
    3481, 340), (-544, 1292, -5695)), 1, 4, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0496 : BasePool := (.node gPool2p55_pool55_part_0494
    gPool2p55_pool55_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0497 : BasePool := (.node gPool2p55_pool55_part_0493
    gPool2p55_pool55_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0498 : BasePool := (.leaf ⟨((-4895, -2840, 1540), (-2968,
    2849, -4180), (1276, -4268, -3815)), 1, 4, 13,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0499 : BasePool := (.leaf ⟨((-5017, -2140, -2156), (-700,
    4865, -3200), (2956, -2480, -4417)), 2, 2, 14,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0500 : BasePool := (.node gPool2p55_pool55_part_0498
    gPool2p55_pool55_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0501 : BasePool := (.leaf ⟨((5159, -2420, 1388), (2612,
    5215, -616), (-980, 1160, 5665)), 3, 3, 5,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0502 : BasePool := (.leaf ⟨((-2849, 2840, -4268), (-2968,
    -4895, -1276), (-4180, 1540, 3815)), 3, 3, 7,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0503 : BasePool := (.node gPool2p55_pool55_part_0501
    gPool2p55_pool55_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0504 : BasePool := (.node gPool2p55_pool55_part_0500
    gPool2p55_pool55_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0505 : BasePool := (.node gPool2p55_pool55_part_0497
    gPool2p55_pool55_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0506 : BasePool := (.node gPool2p55_pool55_part_0490
    gPool2p55_pool55_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0507 : BasePool := (.node gPool2p55_pool55_part_0475
    gPool2p55_pool55_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0508 : BasePool := (.node gPool2p55_pool55_part_0444
    gPool2p55_pool55_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0509 : BasePool := (.node gPool2p55_pool55_part_0381
    gPool2p55_pool55_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p55_pool55_part_0510 : BasePool := (.node gPool2p55_pool55_part_0254
    gPool2p55_pool55_part_0509)

/-- Generated certificate root. -/
noncomputable def pool55 : BasePool := gPool2p55_pool55_part_0510

theorem pool55_ok : poolValid 17 23 dirs17 dirs23 pool55 = true := by
  decide +kernel

end Sun273568.Quad.Geo2
