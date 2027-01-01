/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable8

/-! # Quad Geo Pool8p100 -/

@[expose] public section

namespace Sun273568.Quad.Geo8
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool100` for the quad geo pool8p100 case. -/
noncomputable abbrev gPool8p100_pool100_part_0000 : BasePool := (.leaf ⟨((5893, 2540, 7676), (-7300,
    5755, 3700), (-3476, -7780, 5243)), 4, 3, 5, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0001 : BasePool := (.leaf ⟨((8845, -4640, 580), (32,
    1301,
    9920), (-4676, -8768, 1165)), 1, 1, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0002 : BasePool := (.node gPool8p100_pool100_part_0000
    gPool8p100_pool100_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0003 : BasePool := (.leaf ⟨((4915, -1280, 8620), (8704,
    235,
    -4928), (428, 9920, 1229)), 1, 2, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0004 : BasePool := (.leaf ⟨((3733, 6160, -6944), (6160,
    3955, 6820),
    (6944, -6820, -2317)), 1, 3, 6, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0005 : BasePool := (.node gPool8p100_pool100_part_0003
    gPool8p100_pool100_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0006 : BasePool := (.node gPool8p100_pool100_part_0002
    gPool8p100_pool100_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0007 : BasePool := (.leaf ⟨((-3115, -3880, -8680),
    (8584,
    -5075, -812), (-4088, -7700, 4909)), 1, 3, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0008 : BasePool := (.leaf ⟨((4211, -8848, -2020),
    (-4880,
    -4085, 7720), (-7652, -2264, -6035)), 1, 4, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0009 : BasePool := (.node gPool8p100_pool100_part_0007
    gPool8p100_pool100_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0010 : BasePool := (.leaf ⟨((5069, -2320, 8308),
    (7792, 5365, -3256), (-3700, 8120, 4525)), 2, 3, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0011 : BasePool := (.leaf ⟨((-6835, -7280, -620),
    (-6448,
    5611, 5200), (-3436, 3952, -8525)), 4, 1, 24, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0012 : BasePool := (.node gPool8p100_pool100_part_0010
    gPool8p100_pool100_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0013 : BasePool := (.node gPool8p100_pool100_part_0009
    gPool8p100_pool100_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0014 : BasePool := (.node gPool8p100_pool100_part_0006
    gPool8p100_pool100_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0015 : BasePool := (.leaf ⟨((8051,
    4420, -3968), (-3268, -2285, -9176), (-4960, 8680, -395)), 4, 3, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0016 : BasePool := (.leaf ⟨((-7027,
    7120, -164), (3440, 3595, 8680), (6236, 6040, -4973)), 4, 3, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0017 : BasePool := (.node gPool8p100_pool100_part_0015
    gPool8p100_pool100_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0018 : BasePool := (.leaf ⟨((1709,
    -3212, -9320), (5300, 8275, -1880), (8312, -4616, 3115)), 4, 4, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0019 : BasePool := (.leaf ⟨((3595, 9104,
    2072), (4880, -3725, 7900), (7960, -1828, -5779)), 4, 5, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0020 : BasePool := (.node gPool8p100_pool100_part_0018
    gPool8p100_pool100_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0021 : BasePool := (.node gPool8p100_pool100_part_0017
    gPool8p100_pool100_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0022 : BasePool := (.leaf ⟨((-3335, 7406, -5842),
    (-6670,
    -6233, -4094), (-6670, 2530, 7015)), 4, 5, 0, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0023 : BasePool := (.leaf ⟨((43, -7976, 6040), (-9976,
    -493, -580), (760, -6020, -7955)), 1, 1, 20, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0024 : BasePool := (.node gPool8p100_pool100_part_0022
    gPool8p100_pool100_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0025 : BasePool := (.leaf ⟨((-83, 9944, 1100), (3256,
    1067, -9400), (-9460, 280, -3245)), 4, 4, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0026 : BasePool := (.leaf ⟨((-4617,
    7470, 4794), (8406, 5415, -342), (-2850, 3870, -8775)), 0, 2, 24, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0027 : BasePool := (.node gPool8p100_pool100_part_0025
    gPool8p100_pool100_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0028 : BasePool := (.node gPool8p100_pool100_part_0024
    gPool8p100_pool100_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0029 : BasePool := (.node gPool8p100_pool100_part_0021
    gPool8p100_pool100_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0030 : BasePool := (.node gPool8p100_pool100_part_0014
    gPool8p100_pool100_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0031 : BasePool := (.leaf ⟨((4147, 8896, -1940), (6496,
    -1397, 7480), (6380, -4360, -6355)), 1, 1,
    10, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0032 : BasePool := (.leaf ⟨((-5995, 8000, -400), (4480,
    3763, 8116), (6640, 4684, -5837)), 1, 6, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0033 : BasePool := (.node gPool8p100_pool100_part_0031
    gPool8p100_pool100_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0034 : BasePool := (.leaf ⟨((-2923, -9040, 3136),
    (-8240,
    4045, 3980), (-4864, -1420, -8627)), 2, 2, 14,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0035 : BasePool := (.leaf ⟨((2245, 5908, -7756),
    (-8260,
    5381, 1708), (5180, 6020, 6085)), 2, 5, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0036 : BasePool := (.node gPool8p100_pool100_part_0034
    gPool8p100_pool100_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0037 : BasePool := (.node gPool8p100_pool100_part_0033
    gPool8p100_pool100_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0038 : BasePool := (.leaf ⟨((7315, 6428, -2296), (6820,
    -7021, 2072), (-280, -3080, -9515)), 4, 5,
    15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0039 : BasePool := (.leaf ⟨((965, 724, -9932), (9020,
    4165, 1180), (4220, -9068, -251)), 4, 6, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0040 : BasePool := (.node gPool8p100_pool100_part_0038
    gPool8p100_pool100_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0041 : BasePool := (.leaf ⟨((5933, 20, -8056), (3500,
    9005, 2600), (7256, -4360, 5333)), 1, 2, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0042 : BasePool := (.leaf ⟨((7405, -4220, -5240), (-4,
    -7795, 6272), (-6728, -4640, -5771)), 1, 3, 9, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0043 : BasePool := (.node gPool8p100_pool100_part_0041
    gPool8p100_pool100_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0044 : BasePool := (.node gPool8p100_pool100_part_0040
    gPool8p100_pool100_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0045 : BasePool := (.node gPool8p100_pool100_part_0037
    gPool8p100_pool100_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0046 : BasePool := (.leaf ⟨((4205, -8680, -2660),
    (8120,
    2285, 5380), (-4060, -4420, 8005)),
    2, 0, 1, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0047 : BasePool := (.leaf ⟨((-9491, 3112, 580), (3160,
    9205, 2320), (188, 2384, -9715)), 1, 1, 4,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0048 : BasePool := (.node gPool8p100_pool100_part_0046
    gPool8p100_pool100_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0049 : BasePool := (.leaf ⟨((773, 3164, -9460), (9164,
    -3973, -580), (-3940, -8620, -3205)), 1, 1,
    16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0050 : BasePool := (.leaf ⟨((3853, 2080, -8996), (8320,
    3445, 4360), (4004, -9160, -403)), 1, 2, 7,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0051 : BasePool := (.node gPool8p100_pool100_part_0049
    gPool8p100_pool100_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0052 : BasePool := (.node gPool8p100_pool100_part_0048
    gPool8p100_pool100_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0053 : BasePool := (.leaf ⟨((-8467, 4220, -3256),
    (-5180,
    -7955, 3160), (-1256, 4360,
    8917)), 1, 2, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0054 : BasePool := (.leaf ⟨((-4213, -8800, 2216),
    (-1280,
    2995, 9460), (-8984, 3700,
    -2387)), 1, 2, 18, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0055 : BasePool := (.node gPool8p100_pool100_part_0053
    gPool8p100_pool100_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0056 : BasePool := (.leaf ⟨((2059, 9640, -1712), (9512,
    -1555, 2684), (2320,
    -2180, -9485)), 1, 3, 20, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0057 : BasePool := (.leaf ⟨((-1459, -9460, 2912),
    (-7412,
    2995, 6016), (-6560,
    -1280, -7445)), 1, 3, 24, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0058 : BasePool := (.node gPool8p100_pool100_part_0056
    gPool8p100_pool100_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0059 : BasePool := (.node gPool8p100_pool100_part_0055
    gPool8p100_pool100_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0060 : BasePool := (.node gPool8p100_pool100_part_0052
    gPool8p100_pool100_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0061 : BasePool := (.node gPool8p100_pool100_part_0045
    gPool8p100_pool100_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0062 : BasePool := (.node gPool8p100_pool100_part_0030
    gPool8p100_pool100_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0063 : BasePool := (.leaf ⟨((-325, -9724,
    -2332), (6380, 1595, -7540), (7700, -1732, 6149)), 1, 5, 20, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0064 : BasePool := (.leaf ⟨((1715, 8852,
    -4336), (-9580, 461, -2848), (-2320, 4640, 8555)), 1, 6, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0065 : BasePool := (.node gPool8p100_pool100_part_0063
    gPool8p100_pool100_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0066 : BasePool := (.leaf ⟨((5837,
    -7120, 3916), (7120, 6805, 1760), (-3916, 1760, 9037)), 2, 2, 22, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0067 : BasePool := (.leaf ⟨((-2939, -3620,
    8852), (7052, 5435, 4564), (-6460, 7580, 955)), 2, 3, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0068 : BasePool := (.node gPool8p100_pool100_part_0066
    gPool8p100_pool100_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0069 : BasePool := (.node gPool8p100_pool100_part_0065
    gPool8p100_pool100_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0070 : BasePool := (.leaf ⟨((3829,
    9040, 1928), (6128, -4045, 6796), (6920, -1420, -7085)), 2, 3, 22, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0071 : BasePool := (.leaf ⟨((-6835, 7280,
    -620), (6448, 5611, -5200), (-3436, -3952, -8525)), 2, 4, 7, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0072 : BasePool := (.node gPool8p100_pool100_part_0070
    gPool8p100_pool100_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0073 : BasePool := (.leaf ⟨((-2995,
    9260, 2320), (-4652, -3539, 8120), (8336, 1352, 5365)), 2, 4, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0074 : BasePool := (.leaf ⟨((827, 9764,
    2020), (2764, 1723, -9460), (-9580, 1340, -2555)), 2, 4, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0075 : BasePool := (.node gPool8p100_pool100_part_0073
    gPool8p100_pool100_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0076 : BasePool := (.node gPool8p100_pool100_part_0072
    gPool8p100_pool100_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0077 : BasePool := (.node gPool8p100_pool100_part_0069
    gPool8p100_pool100_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0078 : BasePool := (.leaf ⟨((-7685, 4756, 4292),
    (-5020,
    -8635, 580), (3980, -1708, 9019)), 2, 6, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0079 : BasePool := (.leaf ⟨((4045, -8084, -4288),
    (-8980,
    -2605, -3560), (1760, 5288, -8309)), 2, 6, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0080 : BasePool := (.node gPool8p100_pool100_part_0078
    gPool8p100_pool100_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0081 : BasePool := (.leaf ⟨((395, 9920, 1240), (-4960,
    -883, 8644), (8680, -956, 4883)), 2, 6, 16, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0082 : BasePool := (.leaf ⟨((109, 2012, -9800), (-3100,
    9325, 1880), (9512, 3016, 725)), 3, 1, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0083 : BasePool := (.node gPool8p100_pool100_part_0081
    gPool8p100_pool100_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0084 : BasePool := (.node gPool8p100_pool100_part_0080
    gPool8p100_pool100_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0085 : BasePool := (.leaf ⟨((4147, -1504, 8980),
    (-6496,
    -7403, 1760), (6380, -6560, -4045)), 3, 1, 5, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0086 : BasePool := (.leaf ⟨((-4843, -7424, 4640),
    (-8576,
    2957, -4220), (1760, -6020, -7795)), 3, 1, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0087 : BasePool := (.node gPool8p100_pool100_part_0085
    gPool8p100_pool100_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0088 : BasePool := (.leaf ⟨((-965, -8380, 5380), (2036,
    5125, 8348), (-9748, 1900, 1211)), 3, 2, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0089 : BasePool := (.leaf ⟨((-3763, 4480, -8116),
    (8000,
    5995, -400), (4684, -6640, -5837)), 3, 3, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0090 : BasePool := (.node gPool8p100_pool100_part_0088
    gPool8p100_pool100_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0091 : BasePool := (.node gPool8p100_pool100_part_0087
    gPool8p100_pool100_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0092 : BasePool := (.node gPool8p100_pool100_part_0084
    gPool8p100_pool100_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0093 : BasePool := (.node gPool8p100_pool100_part_0077
    gPool8p100_pool100_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0094 : BasePool := (.leaf ⟨((5509, -5380, 6388), (2188,
    8315, 5116), (-8060, -1420,
    5755)), 3, 3, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0095 : BasePool := (.leaf ⟨((9613, 560, 2716), (560,
    9205,
    -3880), (-2716, 3880, 8813)), 3,
    3, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0096 : BasePool := (.node gPool8p100_pool100_part_0094
    gPool8p100_pool100_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0097 : BasePool := (.leaf ⟨((-9595, 2380, -1540),
    (-2716,
    -9275, 2588), (-812, 2900, 9541)),
    3, 3, 24, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0098 : BasePool := (.leaf ⟨((-725, -9880, -1400),
    (3016,
    -1555, 9412), (-9512, 260, 3091)), 3, 3,
    24, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0099 : BasePool := (.node gPool8p100_pool100_part_0097
    gPool8p100_pool100_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0100 : BasePool := (.node gPool8p100_pool100_part_0096
    gPool8p100_pool100_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0101 : BasePool := (.leaf ⟨((-493, -7976, 6020), (9976,
    -43, 760), (-580, 6040, 7955)),
    3, 4, 9, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0102 : BasePool := (.leaf ⟨((-7685, 6380, 580), (1628,
    2821, -9460), (-6196, -7172, -3205)), 3, 4,
    17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0103 : BasePool := (.node gPool8p100_pool100_part_0101
    gPool8p100_pool100_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0104 : BasePool := (.leaf ⟨((7819, -4792, 4000), (5240,
    1555, -8380), (3392, 8644, 3725)), 3, 4,
    23, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0105 : BasePool := (.leaf ⟨((1555, -7528, -6404),
    (3560,
    -5621, 7472), (-9220, -3440, 1805)), 3, 5, 9,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0106 : BasePool := (.node gPool8p100_pool100_part_0104
    gPool8p100_pool100_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0107 : BasePool := (.node gPool8p100_pool100_part_0103
    gPool8p100_pool100_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0108 : BasePool := (.node gPool8p100_pool100_part_0100
    gPool8p100_pool100_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0109 : BasePool := (.leaf ⟨((-3595, -9008, 2456),
    (-560,
    -2419, -9692), (9320,
    -3620, 365)), 3, 5, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0110 : BasePool := (.leaf ⟨((-8845, 3760, 2780),
    (-2320,
    -8693, 4376), (4060, 3224,
    8557)), 3, 5, 23, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0111 : BasePool := (.node gPool8p100_pool100_part_0109
    gPool8p100_pool100_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0112 : BasePool := (.leaf ⟨((-3205, 2092, -9244),
    (-3940,
    8581, 3308), (8620,
    4700, -1925)), 3, 5, 24, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0113 : BasePool := (.leaf ⟨((-8435, 5072, -1796), (-80,
    3221, 9472), (5380, 8000,
    -2675)), 3, 6, 19, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0114 : BasePool := (.node gPool8p100_pool100_part_0112
    gPool8p100_pool100_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0115 : BasePool := (.node gPool8p100_pool100_part_0111
    gPool8p100_pool100_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0116 : BasePool := (.leaf ⟨((8309, -5288, -1760),
    (-3560,
    -2605, -8980),
    (4288, 8084, -4045)), 4, 1, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0117 : BasePool := (.leaf ⟨((-629, -5272, 8480),
    (-3160,
    -7955, -5180),
    (9472, -3004, -1165)), 4, 1, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0118 : BasePool := (.node gPool8p100_pool100_part_0116
    gPool8p100_pool100_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0119 : BasePool := (.leaf ⟨((-7213, 6700, -1784),
    (4820,
    2995,
    -8240), (-4984, -6800, -5387)), 4, 2, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0120 : BasePool := (.leaf ⟨((-3475, -9380, -200),
    (3676,
    -1165,
    -9232), (8632, -3280, 3851)), 4, 2, 22, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0121 : BasePool := (.node gPool8p100_pool100_part_0119
    gPool8p100_pool100_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0122 : BasePool := (.node gPool8p100_pool100_part_0118
    gPool8p100_pool100_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0123 : BasePool := (.node gPool8p100_pool100_part_0115
    gPool8p100_pool100_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0124 : BasePool := (.node gPool8p100_pool100_part_0108
    gPool8p100_pool100_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0125 : BasePool := (.node gPool8p100_pool100_part_0093
    gPool8p100_pool100_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0126 : BasePool := (.node gPool8p100_pool100_part_0062
    gPool8p100_pool100_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0127 : BasePool := (.leaf ⟨((1291, -4360, 8912), (4088,
    -7955, -4484), (9040, 4220, 755)), 4, 3, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0128 : BasePool := (.leaf ⟨((139, 9848, 1760), (-4040,
    -1555, 9020), (9152, -836, 3955)), 4, 4, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0129 : BasePool := (.node gPool8p100_pool100_part_0127
    gPool8p100_pool100_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0130 : BasePool := (.leaf ⟨((2005, 9800, 200), (-7960,
    1747, -5804), (-5720, 1004, 8147)), 4, 5, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0131 : BasePool := (.leaf ⟨((109,
    -9800, -2012), (9512, 725, -3016), (3100, -1880, 9325)), 1, 3, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0132 : BasePool := (.node gPool8p100_pool100_part_0130
    gPool8p100_pool100_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0133 : BasePool := (.node gPool8p100_pool100_part_0129
    gPool8p100_pool100_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0134 : BasePool := (.leaf ⟨((-8635, 2780, 4220),
    (-3668,
    2299, -9020), (-3476, -9332, -965)), 1, 4, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0135 : BasePool := (.leaf ⟨((9845, -832, -1576),
    (-1760,
    -3149, -9332), (280, 9460, -3245)), 1, 5, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0136 : BasePool := (.node gPool8p100_pool100_part_0134
    gPool8p100_pool100_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0137 : BasePool := (.leaf ⟨((8005, -5900, -1100),
    (4060,
    3973, 8236), (-4420, -7036, 5573)), 1, 6, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0138 : BasePool := (.leaf ⟨((-1555, 9640, -2180),
    (9512,
    2059, 2320), (2684, -1712, -9485)), 4, 4, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0139 : BasePool := (.node gPool8p100_pool100_part_0137
    gPool8p100_pool100_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0140 : BasePool := (.node gPool8p100_pool100_part_0136
    gPool8p100_pool100_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0141 : BasePool := (.node gPool8p100_pool100_part_0133
    gPool8p100_pool100_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0142 : BasePool := (.leaf ⟨((-6667, 7400, 944), (-4760,
    -3245, -8180), (-5744, -5900,
    5683)), 1, 2, 22, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0143 : BasePool := (.leaf ⟨((3307, -9440, 224), (8800,
    2995, -3700), (3424, 1420, 9293)),
    2, 3, 19, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0144 : BasePool := (.node gPool8p100_pool100_part_0142
    gPool8p100_pool100_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0145 : BasePool := (.leaf ⟨((3595, -8680, 3440),
    (-6040,
    -4973, -6236), (7120, 164,
    -7027)), 4, 6, 19, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0146 : BasePool := (.leaf ⟨((-6349, -5932, -4960),
    (7340,
    -2605, -6280), (2432, -7624,
    6005)), 1, 1, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0147 : BasePool := (.node gPool8p100_pool100_part_0145
    gPool8p100_pool100_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0148 : BasePool := (.node gPool8p100_pool100_part_0144
    gPool8p100_pool100_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0149 : BasePool := (.leaf ⟨((-7213, -6700, 1784),
    (-4820,
    2995, -8240),
    (4984, -6800, -5387)), 1, 3, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0150 : BasePool := (.leaf ⟨((-1067, 280, -9944),
    (-9400,
    3245, 1100),
    (3256, 9460, -83)), 1, 3, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0151 : BasePool := (.node gPool8p100_pool100_part_0149
    gPool8p100_pool100_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0152 : BasePool := (.leaf ⟨((-685, -1420, 9880), (9484,
    2995, 1088),
    (-3112, 9440, 1141)), 2, 3, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0153 : BasePool := (.leaf ⟨((-5573, -8236, 1100),
    (-7036,
    3973, -5900),
    (4420, -4060, -8005)), 4, 4, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0154 : BasePool := (.node gPool8p100_pool100_part_0152
    gPool8p100_pool100_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0155 : BasePool := (.node gPool8p100_pool100_part_0151
    gPool8p100_pool100_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0156 : BasePool := (.node gPool8p100_pool100_part_0148
    gPool8p100_pool100_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0157 : BasePool := (.node gPool8p100_pool100_part_0141
    gPool8p100_pool100_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0158 : BasePool := (.leaf ⟨((-8525, -304,
    5228), (4880, -4085, 7720), (1900, 9128, 3629)), 4, 5, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0159 : BasePool := (.leaf ⟨((-8659, -40, 5012),
    (-4088, 5845, -7016), (-2900, -8120, -5075)), 1, 3, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0160 : BasePool := (.node gPool8p100_pool100_part_0158
    gPool8p100_pool100_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0161 : BasePool := (.leaf ⟨((-4213, -2216,
    8800), (-8984, 2387, -3700), (-1280, -9460, -2995)), 4, 4, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0162 : BasePool := (.leaf ⟨((4805, -4060,
    -7780), (-3508, -9019, 2540), (-8044, 1508, -5755)), 1, 1, 20, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0163 : BasePool := (.node gPool8p100_pool100_part_0161
    gPool8p100_pool100_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0164 : BasePool := (.node gPool8p100_pool100_part_0160
    gPool8p100_pool100_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0165 : BasePool := (.leaf ⟨((3829, 9040, -1928), (6128,
    -4045, -6796), (-6920, 1420, -7085)), 1, 2, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0166 : BasePool := (.leaf ⟨((-2555, 2020, 9460),
    (-1396,
    9605, -2428), (-9572, -1940, -2171)), 1, 2, 5, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0167 : BasePool := (.node gPool8p100_pool100_part_0165
    gPool8p100_pool100_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0168 : BasePool := (.leaf ⟨((-3445, -9376, -568),
    (8320,
    -2765, -4820), (4360, -2132, 8749)), 1, 5, 17, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0169 : BasePool := (.leaf ⟨((-2411, -9248, 2960),
    (4000,
    -3725, -8380), (8848, -836, 4595)), 2, 1, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0170 : BasePool := (.node gPool8p100_pool100_part_0168
    gPool8p100_pool100_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0171 : BasePool := (.node gPool8p100_pool100_part_0167
    gPool8p100_pool100_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0172 : BasePool := (.node gPool8p100_pool100_part_0164
    gPool8p100_pool100_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0173 : BasePool := (.leaf ⟨((-9325, 2012, 3016), (3100,
    109, 9512), (1880, 9800, -725)), 2,
    5, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0174 : BasePool := (.leaf ⟨((7675, -5852, 2636),
    (-5300,
    -3461, 7748), (-3620, -7340, -5755)), 2, 6, 1,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0175 : BasePool := (.node gPool8p100_pool100_part_0173
    gPool8p100_pool100_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0176 : BasePool := (.leaf ⟨((-4805, 6076, 6332), (5620,
    7675, -3100), (-6740, 2068, -7099)), 2, 6,
    19, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0177 : BasePool := (.leaf ⟨((-3595, -560, 9320), (9008,
    2419, 3620), (-2456, 9692, -365)), 3, 1, 9,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0178 : BasePool := (.node gPool8p100_pool100_part_0176
    gPool8p100_pool100_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0179 : BasePool := (.node gPool8p100_pool100_part_0175
    gPool8p100_pool100_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0180 : BasePool := (.leaf ⟨((-6469, 7108, 2780), (7340,
    4795, 4820), (2092, 5156, -8315)),
    3, 1, 10, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0181 : BasePool := (.leaf ⟨((-6635, -5680, -4880),
    (6128,
    -371, -7900), (4304, -8228, 3725)), 3,
    1, 19, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0182 : BasePool := (.node gPool8p100_pool100_part_0180
    gPool8p100_pool100_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0183 : BasePool := (.leaf ⟨((6355, -7720, 340), (-2936,
    -2005, 9352), (-7148, -6040, -3539)),
    3, 2, 9, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0184 : BasePool := (.leaf ⟨((395, 1240, 9920), (8680,
    4883, -956), (-4960, 8644, -883)), 3, 5, 9,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0185 : BasePool := (.node gPool8p100_pool100_part_0183
    gPool8p100_pool100_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0186 : BasePool := (.node gPool8p100_pool100_part_0182
    gPool8p100_pool100_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0187 : BasePool := (.node gPool8p100_pool100_part_0179
    gPool8p100_pool100_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0188 : BasePool := (.node gPool8p100_pool100_part_0172
    gPool8p100_pool100_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0189 : BasePool := (.node gPool8p100_pool100_part_0157
    gPool8p100_pool100_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0190 : BasePool := (.leaf ⟨((-6635, -7312, -1616),
    (-7120,
    5491,
    4388), (-2320, 4060, -8845)), 3, 5, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0191 : BasePool := (.leaf ⟨((8821, -4672, 680), (4640,
    8845, 580),
    (-872, -196, 9965)), 4, 1, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0192 : BasePool := (.node gPool8p100_pool100_part_0190
    gPool8p100_pool100_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0193 : BasePool := (.leaf ⟨((-3725, -4000, -8380),
    (9248,
    -2411,
    -2960), (-836, -8848, 4595)), 4, 1, 19, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0194 : BasePool := (.leaf ⟨((1715, -8852, 4336), (9580,
    461, -2848),
    (2320, 4640, 8555)), 4, 6, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0195 : BasePool := (.node gPool8p100_pool100_part_0193
    gPool8p100_pool100_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0196 : BasePool := (.node gPool8p100_pool100_part_0192
    gPool8p100_pool100_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0197 : BasePool := (.leaf ⟨((3445, -4360, -8320),
    (9160,
    -403,
    4004), (-2080, -8996, 3853)), 4, 6, 22, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0198 : BasePool := (.leaf ⟨((-5751, 6282, 5250),
    (-7182,
    -6951,
    450), (3930, -3510, 8505)), 0, 1, 7, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0199 : BasePool := (.node gPool8p100_pool100_part_0197
    gPool8p100_pool100_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0200 : BasePool := (.leaf ⟨((-5075, 8404, -1928),
    (-6380,
    -5165, -5720), (-5800, -1672, 7979)), 1, 5, 13, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0201 : BasePool := (.leaf ⟨((755, 9040, 4220), (6800,
    -3563,
    6416), (7300, 2384, -6413)), 3, 5, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0202 : BasePool := (.node gPool8p100_pool100_part_0200
    gPool8p100_pool100_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0203 : BasePool := (.node gPool8p100_pool100_part_0199
    gPool8p100_pool100_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0204 : BasePool := (.node gPool8p100_pool100_part_0196
    gPool8p100_pool100_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0205 : BasePool := (.leaf ⟨((-7085, -6796,
    -1928), (-1420, 4045, -9040), (6920, -6128, -3829)), 3, 5, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0206 : BasePool := (.leaf ⟨((2629, -700,
    -9628), (-6028, 7675, -2204), (7540, 6380, 1595)), 4, 2, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0207 : BasePool := (.node gPool8p100_pool100_part_0205
    gPool8p100_pool100_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0208 : BasePool := (.leaf ⟨((6355,
    -5972, -4904), (-1940, -7379, 6472), (-7480, -3160, -5845)), 1, 6, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0209 : BasePool := (.leaf ⟨((-3475,
    9380, -200), (-3676, -1165, 9232), (8632, 3280, 3851)), 2, 2, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0210 : BasePool := (.node gPool8p100_pool100_part_0208
    gPool8p100_pool100_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0211 : BasePool := (.node gPool8p100_pool100_part_0207
    gPool8p100_pool100_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0212 : BasePool := (.leaf ⟨((-903, 9954, 450), (1530,
    585,
    -9870), (-9846, -822, -1575)), 0, 4, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0213 : BasePool := (.leaf ⟨((-1331,
    -9908, -400), (1460, -595, 9880), (-9808, 1256, 1525)), 2, 1, 21, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0214 : BasePool := (.node gPool8p100_pool100_part_0212
    gPool8p100_pool100_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0215 : BasePool := (.leaf ⟨((2317,
    -8060, 5456), (-8060, 1555, 5720), (-5456, -5720, -6133)), 2, 2, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0216 : BasePool := (.leaf ⟨((3851, 8240,
    4168), (1168, 4045, -9076), (-9160, 3980, 595)), 2, 2, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0217 : BasePool := (.node gPool8p100_pool100_part_0215
    gPool8p100_pool100_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0218 : BasePool := (.node gPool8p100_pool100_part_0214
    gPool8p100_pool100_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0219 : BasePool := (.node gPool8p100_pool100_part_0211
    gPool8p100_pool100_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0220 : BasePool := (.node gPool8p100_pool100_part_0204
    gPool8p100_pool100_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0221 : BasePool := (.leaf ⟨((-1235, 9880, 980), (-9064,
    -1525, 3952), (4052, -400, 9139)), 2, 3, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0222 : BasePool := (.leaf ⟨((-9325, 1880, 3100), (3016,
    -725, 9512), (2012, 9800, 109)), 2, 3, 10, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0223 : BasePool := (.node gPool8p100_pool100_part_0221
    gPool8p100_pool100_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0224 : BasePool := (.leaf ⟨((6035, -6712, -4316),
    (7720,
    3541, 5288), (-2020, -6520, 7315)), 2, 5, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0225 : BasePool := (.leaf ⟨((-6635, 7312, 1616), (7120,
    5491, 4388), (2320, 4060, -8845)), 2, 5, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0226 : BasePool := (.node gPool8p100_pool100_part_0224
    gPool8p100_pool100_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0227 : BasePool := (.node gPool8p100_pool100_part_0223
    gPool8p100_pool100_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0228 : BasePool := (.leaf ⟨((-7435, -5128, -4304),
    (-6280,
    7571, 1828), (2320, 4060, -8845)), 2, 5, 10,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0229 : BasePool := (.leaf ⟨((-6005, -200, 8000), (6520,
    5677, 5036), (-4640, 8236, -3277)), 2, 5, 23, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0230 : BasePool := (.node gPool8p100_pool100_part_0228
    gPool8p100_pool100_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0231 : BasePool := (.leaf ⟨((-2605, 7340, 6280), (8980,
    -557, 4376), (3560, 6776, -6443)), 2, 6, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0232 : BasePool := (.leaf ⟨((-3725, -9104, -1828),
    (4880,
    -3595, 7960), (-7900, 2072, 5779)), 2, 6, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0233 : BasePool := (.node gPool8p100_pool100_part_0231
    gPool8p100_pool100_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0234 : BasePool := (.node gPool8p100_pool100_part_0230
    gPool8p100_pool100_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0235 : BasePool := (.node gPool8p100_pool100_part_0227
    gPool8p100_pool100_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0236 : BasePool := (.leaf ⟨((-2995, -9260, -2320),
    (4652,
    -3539, 8120), (-8336, 1352,
    5365)), 3, 1, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0237 : BasePool := (.leaf ⟨((1901, 9820, -232), (-668,
    365, 9976), (9800, -1880, 725)), 3,
    2, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0238 : BasePool := (.node gPool8p100_pool100_part_0236
    gPool8p100_pool100_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0239 : BasePool := (.leaf ⟨((6451, -6160, -4532),
    (7568,
    5995, 2624), (1100, -5120, 8525)), 3,
    2, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0240 : BasePool := (.leaf ⟨((827, 7780, 6236), (-5620,
    -4805, 6740), (8236, -4060, 3973)), 3, 2, 21,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0241 : BasePool := (.node gPool8p100_pool100_part_0239
    gPool8p100_pool100_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0242 : BasePool := (.node gPool8p100_pool100_part_0238
    gPool8p100_pool100_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0243 : BasePool := (.leaf ⟨((3733, -6160, -6944),
    (-6160,
    3955, -6820), (6944, 6820,
    -2317)), 3, 3, 21, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0244 : BasePool := (.leaf ⟨((9395, -3380, -640),
    (-2740,
    -6227, -7336), (2080, 7064,
    -6773)), 3, 5, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0245 : BasePool := (.node gPool8p100_pool100_part_0243
    gPool8p100_pool100_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0246 : BasePool := (.leaf ⟨((4795, -7108, -5156),
    (-7340,
    -6469, 2092), (-4820,
    2780, -8315)), 3, 6, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0247 : BasePool := (.leaf ⟨((-3445, -9272, -1504),
    (7160,
    -3629, 5972), (-6080, 980,
    7885)), 3, 6, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0248 : BasePool := (.node gPool8p100_pool100_part_0246
    gPool8p100_pool100_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0249 : BasePool := (.node gPool8p100_pool100_part_0245
    gPool8p100_pool100_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0250 : BasePool := (.node gPool8p100_pool100_part_0242
    gPool8p100_pool100_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0251 : BasePool := (.node gPool8p100_pool100_part_0235
    gPool8p100_pool100_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0252 : BasePool := (.node gPool8p100_pool100_part_0220
    gPool8p100_pool100_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0253 : BasePool := (.node gPool8p100_pool100_part_0189
    gPool8p100_pool100_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0254 : BasePool := (.node gPool8p100_pool100_part_0126
    gPool8p100_pool100_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0255 : BasePool := (.leaf ⟨((9227,
    -2864, -2600), (3664, 8627, 3500), (1240, -4180, 9005)), 4, 1, 7, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0256 : BasePool := (.leaf ⟨((3245, 9460,
    280), (9332, -3149, -1760), (-1576, 832, -9845)), 4, 1, 8, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0257 : BasePool := (.node gPool8p100_pool100_part_0255
    gPool8p100_pool100_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0258 : BasePool := (.leaf ⟨((-469, -9992,
    -200), (-9320, 365, 3620), (-3608, 356, -9325)), 4, 1, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0259 : BasePool := (.leaf ⟨((-3083, 7256, -6160),
    (8744, 4717, 1180), (3760, -5020, -7795)), 4, 1, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0260 : BasePool := (.node gPool8p100_pool100_part_0258
    gPool8p100_pool100_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0261 : BasePool := (.node gPool8p100_pool100_part_0257
    gPool8p100_pool100_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0262 : BasePool := (.leaf ⟨((3955,
    -6820, -6160), (-4004, -7315, 5528), (-8272, 280, -5621)), 4, 2, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0263 : BasePool := (.leaf ⟨((-557,
    -8980, 4376), (-7340, -2605, -6280), (6776, -3560, -6443)), 4, 3, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0264 : BasePool := (.node gPool8p100_pool100_part_0262
    gPool8p100_pool100_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0265 : BasePool := (.leaf ⟨((139, 1760, 9848), (-9152,
    -3955, 836), (4040, -9020, 1555)), 4, 3, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0266 : BasePool := (.leaf ⟨((2699,
    8968, 3520), (5320, -4435, 7220), (8032, -76, -5965)), 4, 4, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0267 : BasePool := (.node gPool8p100_pool100_part_0265
    gPool8p100_pool100_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0268 : BasePool := (.node gPool8p100_pool100_part_0264
    gPool8p100_pool100_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0269 : BasePool := (.node gPool8p100_pool100_part_0261
    gPool8p100_pool100_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0270 : BasePool := (.leaf ⟨((-9325, 2332, 2776),
    (-3100,
    -9101, -2768), (1880, -3440, 9205)), 4, 5, 20, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0271 : BasePool := (.leaf ⟨((3475, -3676, -8632),
    (9380,
    1165, 3280), (-200, -9232, 3851)), 4, 6, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0272 : BasePool := (.node gPool8p100_pool100_part_0270
    gPool8p100_pool100_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0273 : BasePool := (.leaf ⟨((1165, 8252, -5536), (5180,
    -5261, -6752), (-8480, -2080, -4885)), 4, 6, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0274 : BasePool := (.leaf ⟨((-5771, -6728, 4640),
    (-5240,
    7405, 4220), (-6272, 4, -7795)), 2, 1, 21, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0275 : BasePool := (.node gPool8p100_pool100_part_0273
    gPool8p100_pool100_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0276 : BasePool := (.node gPool8p100_pool100_part_0272
    gPool8p100_pool100_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0277 : BasePool := (.leaf ⟨((1747, -5804, -7960),
    (-1004,
    -8147, 5720), (-9800, -200, -2005)), 2,
    1, 23, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0278 : BasePool := (.leaf ⟨((7213, -4820, -4984),
    (6700,
    2995, 6800), (-1784, -8240, 5387)), 2, 3,
    13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0279 : BasePool := (.node gPool8p100_pool100_part_0277
    gPool8p100_pool100_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0280 : BasePool := (.leaf ⟨((6035, 2264, -7652), (7720,
    -4085, 4880), (-2020, -8848, -4211)), 2,
    6, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0281 : BasePool := (.leaf ⟨((5075, -6380, -5800),
    (8404,
    5165, 1672), (1928, -5720, 7979)), 3, 2, 13,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0282 : BasePool := (.node gPool8p100_pool100_part_0280
    gPool8p100_pool100_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0283 : BasePool := (.node gPool8p100_pool100_part_0279
    gPool8p100_pool100_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0284 : BasePool := (.node gPool8p100_pool100_part_0276
    gPool8p100_pool100_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0285 : BasePool := (.node gPool8p100_pool100_part_0269
    gPool8p100_pool100_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0286 : BasePool := (.leaf ⟨((1747, 4696, 8660), (-2296,
    8747, -4280),
    (-9580, -1240, 2605)), 2, 1, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0287 : BasePool := (.leaf ⟨((6355, 4360, 6380), (-7480,
    1397, 6496), (1940,
    -8896, 4147)), 2, 5, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0288 : BasePool := (.node gPool8p100_pool100_part_0286
    gPool8p100_pool100_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0289 : BasePool := (.leaf ⟨((-3541, 6520, -6712),
    (5288,
    7315, 4316), (7720,
    -2020, -6035)), 3, 3, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0290 : BasePool := (.leaf ⟨((-3205, 3940, -8620),
    (2092,
    -8581, -4700), (-9244,
    -3308, 1925)), 3, 4, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0291 : BasePool := (.node gPool8p100_pool100_part_0289
    gPool8p100_pool100_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0292 : BasePool := (.node gPool8p100_pool100_part_0288
    gPool8p100_pool100_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0293 : BasePool := (.leaf ⟨((-2677, -9640, 64), (9320,
    -2605, -2540),
    (2464, -620, 9677)), 2, 2, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0294 : BasePool := (.leaf ⟨((6451, -6160, 4532), (7568,
    5995, -2624), (-1100,
    5120, 8525)), 4, 3, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0295 : BasePool := (.node gPool8p100_pool100_part_0293
    gPool8p100_pool100_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0296 : BasePool := (.leaf ⟨((-7157, 6800, -1624),
    (-1520,
    755, 9860), (6824,
    7300, 493)), 4, 3, 19, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0297 : BasePool := (.leaf ⟨((5845, -6520, -4840),
    (-3160,
    3667, -8756), (7480, 6644,
    83)), 4, 6, 13, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0298 : BasePool := (.node gPool8p100_pool100_part_0296
    gPool8p100_pool100_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0299 : BasePool := (.node gPool8p100_pool100_part_0295
    gPool8p100_pool100_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0300 : BasePool := (.node gPool8p100_pool100_part_0292
    gPool8p100_pool100_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0301 : BasePool := (.leaf ⟨((-3445, -4360, 8320),
    (-568,
    -8749,
    -4820), (9376, -2132, 2765)), 2, 1, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0302 : BasePool := (.leaf ⟨((2605, -9428, -2104),
    (-2540,
    -2771,
    9272), (-9320, -1880, -3115)), 2, 5, 23, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0303 : BasePool := (.node gPool8p100_pool100_part_0301
    gPool8p100_pool100_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0304 : BasePool := (.leaf ⟨((-5299, 8468, -560),
    (-7700,
    -5075, -3880), (-3568, -1624, 9205)), 2, 1, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0305 : BasePool := (.leaf ⟨((-1285, -9820, 1420),
    (9716,
    -955, 2188), (-2012, 1660, 9659)), 2, 2, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0306 : BasePool := (.node gPool8p100_pool100_part_0304
    gPool8p100_pool100_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0307 : BasePool := (.node gPool8p100_pool100_part_0303
    gPool8p100_pool100_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0308 : BasePool := (.leaf ⟨((-6835, 620, -7280),
    (3436, -8525, -3952), (-6448, -5200, 5611)), 2, 2, 20, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0309 : BasePool := (.leaf ⟨((2765, -8320, -4820),
    (-4672, 3221, -8240), (8404, 4528, -2995)), 2, 4, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0310 : BasePool := (.node gPool8p100_pool100_part_0308
    gPool8p100_pool100_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0311 : BasePool := (.leaf ⟨((5435, -580, 8380),
    (-3892, -9019, 1900), (7444, -4292, -5125)), 2, 4, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0312 : BasePool := (.leaf ⟨((3245, -9460, 280),
    (-9332, -3149, 1760), (-1576, -832, -9845)), 2, 4, 23, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0313 : BasePool := (.node gPool8p100_pool100_part_0311
    gPool8p100_pool100_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0314 : BasePool := (.node gPool8p100_pool100_part_0310
    gPool8p100_pool100_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0315 : BasePool := (.node gPool8p100_pool100_part_0307
    gPool8p100_pool100_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0316 : BasePool := (.node gPool8p100_pool100_part_0300
    gPool8p100_pool100_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0317 : BasePool := (.node gPool8p100_pool100_part_0285
    gPool8p100_pool100_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0318 : BasePool := (.leaf ⟨((-9275, -2588, -2716),
    (-2900,
    9541, 812), (2380, 1540, -9595)), 2, 6, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0319 : BasePool := (.leaf ⟨((5771, 928, 8120), (-1280,
    -9715, 2020), (8072, -2204, -5485)), 3, 1, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0320 : BasePool := (.node gPool8p100_pool100_part_0318
    gPool8p100_pool100_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0321 : BasePool := (.leaf ⟨((2059, 1712, 9640), (-2320,
    -9485, 2180), (9512, -2684, -1555)), 3, 1, 17, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0322 : BasePool := (.leaf ⟨((6139, -7900, 52), (-6548,
    -5125, -5564), (4420, 3380, -8315)), 3, 2, 21, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0323 : BasePool := (.node gPool8p100_pool100_part_0321
    gPool8p100_pool100_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0324 : BasePool := (.node gPool8p100_pool100_part_0320
    gPool8p100_pool100_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0325 : BasePool := (.leaf ⟨((8053, 4640, -3704), (4480,
    -8845, -1340), (-3896, -580, -9197)), 3, 3,
    4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0326 : BasePool := (.leaf ⟨((9797, 2020, -196), (1940,
    -9605, -2020), (-596, 1940, -9797)), 3, 3, 13,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0327 : BasePool := (.node gPool8p100_pool100_part_0325
    gPool8p100_pool100_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0328 : BasePool := (.leaf ⟨((-6349, -2900, -7168),
    (-5332,
    -5075, 6776), (-5600, 8120, 1675)), 3, 3,
    19, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0329 : BasePool := (.leaf ⟨((-6005, 4640, 6520), (2048,
    -6989, 6860), (7736, 5452, 3245)), 3, 4, 2,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0330 : BasePool := (.node gPool8p100_pool100_part_0328
    gPool8p100_pool100_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0331 : BasePool := (.node gPool8p100_pool100_part_0327
    gPool8p100_pool100_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0332 : BasePool := (.node gPool8p100_pool100_part_0324
    gPool8p100_pool100_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0333 : BasePool := (.leaf ⟨((6035, 6712, 4316), (-7720,
    3541, 5288), (2020, -6520,
    7315)), 3, 5, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0334 : BasePool := (.leaf ⟨((-245, 200, 10000), (7480,
    -6637, 316), (6640, 7484, 13)), 3, 6,
    5, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0335 : BasePool := (.node gPool8p100_pool100_part_0333
    gPool8p100_pool100_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0336 : BasePool := (.leaf ⟨((5755, -8044, -1508),
    (7780,
    4805, 4060), (-2540, -3508, 9019)), 3,
    6, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0337 : BasePool := (.leaf ⟨((-755, -7300, -6800),
    (9860,
    493, -1624), (1520, -6824, 7157)), 3, 6, 8,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0338 : BasePool := (.node gPool8p100_pool100_part_0336
    gPool8p100_pool100_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0339 : BasePool := (.node gPool8p100_pool100_part_0335
    gPool8p100_pool100_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0340 : BasePool := (.leaf ⟨((7685, 6268, -1324), (6380,
    -7301, 2468), (580, -2740, -9605)),
    3, 6, 11, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0341 : BasePool := (.leaf ⟨((-3205, 9460, 580), (-7172,
    -2821, 6380), (6196, 1628, 7685)), 4, 1,
    5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0342 : BasePool := (.node gPool8p100_pool100_part_0340
    gPool8p100_pool100_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0343 : BasePool := (.leaf ⟨((-6443, -7624, 680),
    (-1624,
    493, -9860), (7480, -6460, -1555)), 4, 1,
    16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0344 : BasePool := (.leaf ⟨((-7979, -1672, -5800),
    (5720,
    -5165, -6380), (-1928, -8404, 5075)), 4, 1,
    18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0345 : BasePool := (.node gPool8p100_pool100_part_0343
    gPool8p100_pool100_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0346 : BasePool := (.node gPool8p100_pool100_part_0342
    gPool8p100_pool100_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0347 : BasePool := (.node gPool8p100_pool100_part_0339
    gPool8p100_pool100_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0348 : BasePool := (.node gPool8p100_pool100_part_0332
    gPool8p100_pool100_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0349 : BasePool := (.leaf ⟨((-5509, -8060, 2188),
    (6388,
    -5755, -5116),
    (5380, -1420, 8315)), 4, 2, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0350 : BasePool := (.leaf ⟨((-4435, -7220, 5320), (76,
    -5965, -8032), (8968,
    -3520, 2699)), 4, 2, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0351 : BasePool := (.node gPool8p100_pool100_part_0349
    gPool8p100_pool100_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0352 : BasePool := (.leaf ⟨((5069, 2320, 8308), (-7792,
    5365, 3256), (-3700,
    -8120, 4525)), 4, 3, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0353 : BasePool := (.leaf ⟨((-3115, -1880, -9320),
    (-9272,
    2771, 2540), (2104, 9428,
    -2605)), 4, 4, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0354 : BasePool := (.node gPool8p100_pool100_part_0352
    gPool8p100_pool100_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0355 : BasePool := (.node gPool8p100_pool100_part_0351
    gPool8p100_pool100_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0356 : BasePool := (.leaf ⟨((8635, 4220, 2780), (2548,
    -8389, 4820),
    (4364, -3452, -8315)), 4, 4, 23, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0357 : BasePool := (.leaf ⟨((-6005, 8000, 200), (4960,
    3917, -7756),
    (-6280, -4556, -6317)), 4, 6, 19, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0358 : BasePool := (.node gPool8p100_pool100_part_0356
    gPool8p100_pool100_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0359 : BasePool := (.leaf ⟨((1287, 5034, -8550), (3630,
    7785,
    5130), (9234, -3762, -825)), 0, 4, 24, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0360 : BasePool := (.leaf ⟨((-493, 7976, -6020),
    (-9976,
    -43, 760),
    (580, 6040, 7955)), 2, 1, 12, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0361 : BasePool := (.node gPool8p100_pool100_part_0359
    gPool8p100_pool100_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0362 : BasePool := (.node gPool8p100_pool100_part_0358
    gPool8p100_pool100_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0363 : BasePool := (.node gPool8p100_pool100_part_0355
    gPool8p100_pool100_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0364 : BasePool := (.leaf ⟨((-245, 10000, 200), (6640,
    13, 7484), (7480, 316, -6637)), 2, 5, 23, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0365 : BasePool := (.leaf ⟨((-365, 1880, 9820), (9976,
    725, 232),
    (-668, 9800, -1901)), 3, 3, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0366 : BasePool := (.node gPool8p100_pool100_part_0364
    gPool8p100_pool100_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0367 : BasePool := (.leaf ⟨((-1141, -9440, -3112),
    (-1088,
    -2995,
    9484), (-9880, 1420, -685)), 3, 3, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0368 : BasePool := (.leaf ⟨((5491, -7120, -4388),
    (-7312,
    -6635,
    1616), (-4060, 2320, -8845)), 3, 3, 20, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0369 : BasePool := (.node gPool8p100_pool100_part_0367
    gPool8p100_pool100_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0370 : BasePool := (.node gPool8p100_pool100_part_0366
    gPool8p100_pool100_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0371 : BasePool := (.leaf ⟨((1421, -9860, -928),
    (8572, 755, 5104), (-4960, -1520, 8555)), 3, 3, 21, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0372 : BasePool := (.leaf ⟨((5365, 4280, -7280), (6728,
    -7379, 620), (-5104, -5228, -6835)), 3, 4, 1, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0373 : BasePool := (.node gPool8p100_pool100_part_0371
    gPool8p100_pool100_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0374 : BasePool := (.leaf ⟨((-1525, -1256, -9808),
    (-9880, 595, 1460), (400, 9908, -1331)), 3, 5, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0375 : BasePool := (.leaf ⟨((3829, -9040, 1928),
    (-6128,
    -4045, -6796), (6920, 1420, -7085)), 4, 3, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0376 : BasePool := (.node gPool8p100_pool100_part_0374
    gPool8p100_pool100_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0377 : BasePool := (.node gPool8p100_pool100_part_0373
    gPool8p100_pool100_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0378 : BasePool := (.node gPool8p100_pool100_part_0370
    gPool8p100_pool100_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0379 : BasePool := (.node gPool8p100_pool100_part_0363
    gPool8p100_pool100_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0380 : BasePool := (.node gPool8p100_pool100_part_0348
    gPool8p100_pool100_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0381 : BasePool := (.node gPool8p100_pool100_part_0317
    gPool8p100_pool100_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0382 : BasePool := (.leaf ⟨((5491, 5312, -6460),
    (-5600,
    8075, 1880), (6212, 2584, 7405)), 4, 4, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0383 : BasePool := (.leaf ⟨((7795, 1280, 6140), (6080,
    -3947, -6896), (1540, 9104, -3853)), 4, 5, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0384 : BasePool := (.node gPool8p100_pool100_part_0382
    gPool8p100_pool100_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0385 : BasePool := (.leaf ⟨((-755, 6800, -7300),
    (-1520,
    7157, 6824), (9860, 1624, 493)), 4, 6, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0386 : BasePool := (.leaf ⟨((-1595, 6380, -7540),
    (-9860,
    -1477, 836), (-580, 7564, 6523)), 4, 6, 16, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0387 : BasePool := (.node gPool8p100_pool100_part_0385
    gPool8p100_pool100_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0388 : BasePool := (.node gPool8p100_pool100_part_0384
    gPool8p100_pool100_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0389 : BasePool := (.leaf ⟨((-1165, 8480, -5180),
    (-9472,
    629, 3160), (3004, 5272, 7955)), 2, 1, 5,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0390 : BasePool := (.leaf ⟨((-4165, 9068, 724), (-1180,
    251, -9932), (-9020, -4220, 965)), 2, 5, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0391 : BasePool := (.node gPool8p100_pool100_part_0389
    gPool8p100_pool100_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0392 : BasePool := (.leaf ⟨((-1715, -7604, 6272),
    (-8780,
    -1715, -4480), (4480, -6272, -6379)), 2, 6, 21,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0393 : BasePool := (.leaf ⟨((4525, 8120, 3700), (-7064,
    725, 7048), (5452, -5800, 6061)), 3, 2, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0394 : BasePool := (.node gPool8p100_pool100_part_0392
    gPool8p100_pool100_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0395 : BasePool := (.node gPool8p100_pool100_part_0391
    gPool8p100_pool100_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0396 : BasePool := (.node gPool8p100_pool100_part_0388
    gPool8p100_pool100_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0397 : BasePool := (.leaf ⟨((-5365, -1352, 8336),
    (8120,
    -3539, 4652), (2320, 9260, 2995)),
    3, 6, 2, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0398 : BasePool := (.leaf ⟨((-2939, 8852, -3620),
    (6460,
    -955, -7580), (-7052, -4564, -5435)), 3,
    4, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0399 : BasePool := (.node gPool8p100_pool100_part_0397
    gPool8p100_pool100_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0400 : BasePool := (.leaf ⟨((-2605, 6280, 7340), (3560,
    -6443, 6776), (8980, 4376, -557)), 3,
    5, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0401 : BasePool := (.leaf ⟨((-7675, 3620, -5300),
    (-2636,
    5755, 7748), (5852, 7340, -3461)), 2, 3, 4,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0402 : BasePool := (.node gPool8p100_pool100_part_0400
    gPool8p100_pool100_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0403 : BasePool := (.node gPool8p100_pool100_part_0399
    gPool8p100_pool100_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0404 : BasePool := (.leaf ⟨((-3115, -7880, -5320),
    (1624,
    5075, -8468), (9368, -3500,
    -301)), 3, 2, 20, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0405 : BasePool := (.leaf ⟨((-5611, 7952, 2320), (8240,
    5645, 580), (-848, 2236, -9715)),
    2, 1, 21, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0406 : BasePool := (.node gPool8p100_pool100_part_0404
    gPool8p100_pool100_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0407 : BasePool := (.leaf ⟨((9779, -928, 1900), (1760,
    8555, -4880), (-1172, 5104, 8525)),
    2, 1, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0408 : BasePool := (.leaf ⟨((8341, 5488, -640), (1520,
    -1165, 9820), (5312, -8284, -1805)), 2, 1,
    11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0409 : BasePool := (.node gPool8p100_pool100_part_0407
    gPool8p100_pool100_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0410 : BasePool := (.node gPool8p100_pool100_part_0406
    gPool8p100_pool100_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0411 : BasePool := (.node gPool8p100_pool100_part_0403
    gPool8p100_pool100_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0412 : BasePool := (.node gPool8p100_pool100_part_0396
    gPool8p100_pool100_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0413 : BasePool := (.leaf ⟨((-725, -7384, 6712), (8120,
    3475, 4700),
    (-5800, 5788, 5741)), 3, 6, 5, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0414 : BasePool := (.leaf ⟨((-7213, -1784, 6700),
    (-4984,
    -5387, -6800),
    (4820, -8240, 2995)), 4, 1, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0415 : BasePool := (.node gPool8p100_pool100_part_0413
    gPool8p100_pool100_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0416 : BasePool := (.leaf ⟨((5751, -6390, 5118),
    (-2430,
    -7305,
    -6390), (7818, 2430, -5751)), 0, 2, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0417 : BasePool := (.leaf ⟨((8809, 4462, -1610),
    (-4738,
    8441,
    -2530), (230, 2990, 9545)), 1, 1, 0, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0418 : BasePool := (.node gPool8p100_pool100_part_0416
    gPool8p100_pool100_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0419 : BasePool := (.node gPool8p100_pool100_part_0415
    gPool8p100_pool100_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0420 : BasePool := (.leaf ⟨((-8845, -4060, -2320),
    (-1828, 7571, -6280), (4304, -5128, -7435)), 1, 1, 1, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0421 : BasePool := (.leaf ⟨((-725, -9800, -1880),
    (9512, -109, -3100), (3016, -2012, 9325)), 1, 1, 11, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0422 : BasePool := (.node gPool8p100_pool100_part_0420
    gPool8p100_pool100_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0423 : BasePool := (.leaf ⟨((5675, 8120, 1400),
    (-7336, 4205, 5348), (3752, -4060, 8339)), 1, 3, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0424 : BasePool := (.leaf ⟨((3955, 6820, 6160), (4004,
    -7315, 5528), (8272, 280, -5621)), 1, 3, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0425 : BasePool := (.node gPool8p100_pool100_part_0423
    gPool8p100_pool100_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0426 : BasePool := (.node gPool8p100_pool100_part_0422
    gPool8p100_pool100_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0427 : BasePool := (.node gPool8p100_pool100_part_0419
    gPool8p100_pool100_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0428 : BasePool := (.leaf ⟨((-245,
    -8120, -5840), (4664, 5075, -7252), (8848, -2900, 3661)), 1, 3, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0429 : BasePool := (.leaf ⟨((-5243, 3700,
    -7676), (-7780, -5755, 2540), (-3476, 7300, 5893)), 1, 3, 17, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0430 : BasePool := (.node gPool8p100_pool100_part_0428
    gPool8p100_pool100_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0431 : BasePool := (.leaf ⟨((-6101,
    -7832, 1240), (-7480, 5165, -4180), (2632, -3476, -9005)), 1, 4, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0432 : BasePool := (.leaf ⟨((725, -5800,
    8120), (-6712, 5741, 4700), (-7384, -5788, -3475)), 1, 4, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0433 : BasePool := (.node gPool8p100_pool100_part_0431
    gPool8p100_pool100_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0434 : BasePool := (.node gPool8p100_pool100_part_0430
    gPool8p100_pool100_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0435 : BasePool := (.leaf ⟨((-4787, -8084, -3440),
    (8084,
    -5587, 1880), (-3440, -1880, 9205)), 1, 4, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0436 : BasePool := (.leaf ⟨((6227, 7064, 3380), (7336,
    -6773, 640), (2740, 2080, -9395)), 1, 4, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0437 : BasePool := (.node gPool8p100_pool100_part_0435
    gPool8p100_pool100_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0438 : BasePool := (.leaf ⟨((9101, 3632, -2020),
    (-1520,
    7435, 6520), (3868, -5624, 7315)), 1, 4, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0439 : BasePool := (.leaf ⟨((-1595, 5044, -8492),
    (-580,
    -8635, -5020), (-9860, -308, 1669)), 1, 6, 19, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0440 : BasePool := (.node gPool8p100_pool100_part_0438
    gPool8p100_pool100_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0441 : BasePool := (.node gPool8p100_pool100_part_0437
    gPool8p100_pool100_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0442 : BasePool := (.node gPool8p100_pool100_part_0434
    gPool8p100_pool100_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0443 : BasePool := (.node gPool8p100_pool100_part_0427
    gPool8p100_pool100_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0444 : BasePool := (.node gPool8p100_pool100_part_0412
    gPool8p100_pool100_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0445 : BasePool := (.leaf ⟨((2629, 700, -9628), (6028,
    7675, 2204), (7540, -6380,
    1595)), 2, 2, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0446 : BasePool := (.leaf ⟨((7027, -6236, 3440), (164,
    4973, 8680), (-7120, -6040, 3595)),
    2, 4, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0447 : BasePool := (.node gPool8p100_pool100_part_0445
    gPool8p100_pool100_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0448 : BasePool := (.leaf ⟨((5125, 8572, 596), (6700,
    -4421, 5972), (5380, -2660, -8005)),
    2, 5, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0449 : BasePool := (.leaf ⟨((2885, 4388, -8516), (20,
    8891, 4588), (9580, -1340, 2555)), 2, 5, 15,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0450 : BasePool := (.node gPool8p100_pool100_part_0448
    gPool8p100_pool100_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0451 : BasePool := (.node gPool8p100_pool100_part_0447
    gPool8p100_pool100_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0452 : BasePool := (.leaf ⟨((3205, -6140, 7220), (9260,
    3653, -1004), (-2020, 7004, 6853)),
    2, 6, 24, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0453 : BasePool := (.leaf ⟨((-5771, 6272, -5240),
    (-4640,
    -7795, -4220), (-6728, -4, 7405)), 3, 1,
    23, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0454 : BasePool := (.node gPool8p100_pool100_part_0452
    gPool8p100_pool100_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0455 : BasePool := (.leaf ⟨((2677, -4480, 8536),
    (-6560,
    5645, 5020), (-7064, -6940, -1427)), 3,
    2, 22, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0456 : BasePool := (.leaf ⟨((1723, 1340, -9764), (9460,
    2555, 2020), (2764, -9580, -827)), 3, 3, 17,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0457 : BasePool := (.node gPool8p100_pool100_part_0455
    gPool8p100_pool100_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0458 : BasePool := (.node gPool8p100_pool100_part_0454
    gPool8p100_pool100_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0459 : BasePool := (.node gPool8p100_pool100_part_0451
    gPool8p100_pool100_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0460 : BasePool := (.leaf ⟨((3917, -4556, 8000), (7756,
    6317, -200), (-4960, 6280,
    6005)), 3, 4, 2, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0461 : BasePool := (.leaf ⟨((7027, 3440, 6236), (-7120,
    3595, 6040), (-164, -8680, 4973)),
    4, 2, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0462 : BasePool := (.node gPool8p100_pool100_part_0460
    gPool8p100_pool100_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0463 : BasePool := (.leaf ⟨((-8683, -4880, -944),
    (3920,
    -5555, -7340), (3056, -6740,
    6733)), 4, 2, 23, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0464 : BasePool := (.leaf ⟨((-1907, -9820, 176), (4700,
    -755, 8800), (-8624, 1760, 4757)),
    4, 3, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0465 : BasePool := (.node gPool8p100_pool100_part_0463
    gPool8p100_pool100_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0466 : BasePool := (.node gPool8p100_pool100_part_0462
    gPool8p100_pool100_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0467 : BasePool := (.leaf ⟨((2059, 8240, 5288), (-7888,
    -1805, 5884), (5800,
    -5380, 6125)), 4, 3, 14, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0468 : BasePool := (.leaf ⟨((2827, 8264, 4880), (7736,
    -4973, 3940), (5680, 2660,
    -7795)), 4, 4, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0469 : BasePool := (.node gPool8p100_pool100_part_0467
    gPool8p100_pool100_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0470 : BasePool := (.leaf ⟨((7163, -6916, 980), (-5684,
    -6587, -4940), (4060,
    2980, -8645)), 1, 1, 2, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0471 : BasePool := (.leaf ⟨((187, 2380, -9716), (1540,
    9595, 2380), (9884, -1540,
    -187)), 1, 3, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0472 : BasePool := (.node gPool8p100_pool100_part_0470
    gPool8p100_pool100_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0473 : BasePool := (.node gPool8p100_pool100_part_0469
    gPool8p100_pool100_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0474 : BasePool := (.node gPool8p100_pool100_part_0466
    gPool8p100_pool100_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0475 : BasePool := (.node gPool8p100_pool100_part_0459
    gPool8p100_pool100_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0476 : BasePool := (.leaf ⟨((-5683, 8180, 944), (-5900,
    -3245, -7400), (-5744, -4760, 6667)), 1, 3, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0477 : BasePool := (.leaf ⟨((5125, 1900, 8380), (8348,
    1211,
    -5380), (-2036, 9748, -965)), 1, 4, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0478 : BasePool := (.node gPool8p100_pool100_part_0476
    gPool8p100_pool100_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0479 : BasePool := (.leaf ⟨((5621, 7472, 3560), (3440,
    1805,
    -9220), (-7528, 6404, -1555)), 1, 4, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0480 : BasePool := (.leaf ⟨((4525, -8600, 2380),
    (-7832,
    -2549,
    5680), (-4276, -4432, -7885)), 1, 4, 8, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0481 : BasePool := (.node gPool8p100_pool100_part_0479
    gPool8p100_pool100_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0482 : BasePool := (.node gPool8p100_pool100_part_0478
    gPool8p100_pool100_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0483 : BasePool := (.leaf ⟨((-5683, 944, 8180),
    (-5744, 6667, -4760), (-5900, -7400, -3245)), 1, 4, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0484 : BasePool := (.leaf ⟨((1595, 2204, -9628),
    (6380, -7675, -700), (-7540, -6028, -2629)), 1, 5, 15, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0485 : BasePool := (.node gPool8p100_pool100_part_0483
    gPool8p100_pool100_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0486 : BasePool := (.leaf ⟨((955, 9892,
    -1156), (-9940, 1019, 508), (620, 1100, 9925)), 2, 6, 11, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0487 : BasePool := (.leaf ⟨((-4045, -6380, 6560),
    (4204, 5075, 7528), (-8128, 5800, 629)), 3, 3, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0488 : BasePool := (.node gPool8p100_pool100_part_0486
    gPool8p100_pool100_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0489 : BasePool := (.node gPool8p100_pool100_part_0485
    gPool8p100_pool100_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0490 : BasePool := (.node gPool8p100_pool100_part_0482
    gPool8p100_pool100_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0491 : BasePool := (.leaf ⟨((6835,
    7220, 1120), (6196, -4915, -6128), (-3872, 4880, -7829)), 3, 3, 15, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0492 : BasePool := (.leaf ⟨((2419, 560,
    -9692), (9008, 3595, 2456), (3620, -9320, 365)), 3, 3, 19, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0493 : BasePool := (.node gPool8p100_pool100_part_0491
    gPool8p100_pool100_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0494 : BasePool := (.leaf ⟨((5125, -7900,
    -3380), (-3508, 1669, -9220), (7844, 5908, -1915)), 3, 4, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0495 : BasePool := (.leaf ⟨((1747, -4696,
    -8660), (2296, 8747, -4280), (9580, -1240, 2605)), 3, 4, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0496 : BasePool := (.node gPool8p100_pool100_part_0494
    gPool8p100_pool100_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0497 : BasePool := (.node gPool8p100_pool100_part_0493
    gPool8p100_pool100_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0498 : BasePool := (.leaf ⟨((-1861, 5452, -8180),
    (-5020,
    -7685, -3980), (-8452, 3364, 4165)), 4, 1, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0499 : BasePool := (.leaf ⟨((6293, 6976, -3440),
    (-7424,
    6707, 20), (2320, 2540, 9395)), 4, 4, 12, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0500 : BasePool := (.node gPool8p100_pool100_part_0498
    gPool8p100_pool100_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0501 : BasePool := (.leaf ⟨((-4085, 5720, 7120),
    (-8536,
    -5165, -748), (3248, -6380, 6989)), 3, 2, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0502 : BasePool := (.leaf ⟨((3629, 7720, 5228), (9128,
    -4085, -304), (1900, 4880, -8525)), 3, 3, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0503 : BasePool := (.node gPool8p100_pool100_part_0501
    gPool8p100_pool100_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0504 : BasePool := (.node gPool8p100_pool100_part_0500
    gPool8p100_pool100_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0505 : BasePool := (.node gPool8p100_pool100_part_0497
    gPool8p100_pool100_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0506 : BasePool := (.node gPool8p100_pool100_part_0490
    gPool8p100_pool100_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0507 : BasePool := (.node gPool8p100_pool100_part_0475
    gPool8p100_pool100_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0508 : BasePool := (.node gPool8p100_pool100_part_0444
    gPool8p100_pool100_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0509 : BasePool := (.node gPool8p100_pool100_part_0381
    gPool8p100_pool100_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p100_pool100_part_0510 : BasePool := (.node gPool8p100_pool100_part_0254
    gPool8p100_pool100_part_0509)

/-- Generated certificate root. -/
noncomputable def pool100 : BasePool := gPool8p100_pool100_part_0510

theorem pool100_ok : poolValid 23 29 dirs23 dirs29 pool100 = true := by
  decide +kernel

end Sun273568.Quad.Geo8
