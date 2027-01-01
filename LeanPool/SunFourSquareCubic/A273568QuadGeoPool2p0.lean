/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable2

/-! # Quad Geo Pool2p0 -/

@[expose] public section

namespace Sun273568.Quad.Geo2
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool0` for the quad geo pool2p0 case. -/
noncomputable abbrev gPool2p0_pool0_part_0000 : BasePool := (.leaf ⟨((-1955, -3910, -3910), (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0001 : BasePool := (.leaf ⟨((3519, 4692, 0), (4692, -3519,
    0),
    (0, 0, -5865)), 0, 1, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0002 : BasePool := (.node gPool2p0_pool0_part_0000
    gPool2p0_pool0_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0003 : BasePool := (.leaf ⟨((-5865, 0, 0), (0, 3519, 4692),
    (0, 4692,
    -3519)), 0, 5, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0004 : BasePool := (.leaf ⟨((-765, 4590, 3570), (1530,
    -3315,
    4590), (5610, 1530, -765)),
    0, 0, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0005 : BasePool := (.node gPool2p0_pool0_part_0003
    gPool2p0_pool0_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0006 : BasePool := (.node gPool2p0_pool0_part_0002
    gPool2p0_pool0_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0007 : BasePool := (.leaf ⟨((-3315, -4590, -1530), (-1530,
    -765, 5610), (-4590,
    3570, -765)), 0, 0, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0008 : BasePool := (.leaf ⟨((115, 2530, 5290), (-4370,
    3565,
    -1610), (-3910, -3910,
    1955)), 1, 0, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0009 : BasePool := (.node gPool2p0_pool0_part_0007
    gPool2p0_pool0_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0010 : BasePool := (.leaf ⟨((5635, -1610, -230), (1610,
    5405,
    1610), (-230, -1610,
    5635)), 1, 0, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0011 : BasePool := (.leaf ⟨((5635, 1610, -230), (-1610,
    5405,
    -1610), (-230, 1610, 5635)),
    3, 0, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0012 : BasePool := (.node gPool2p0_pool0_part_0010
    gPool2p0_pool0_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0013 : BasePool := (.node gPool2p0_pool0_part_0009
    gPool2p0_pool0_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0014 : BasePool := (.node gPool2p0_pool0_part_0006
    gPool2p0_pool0_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0015 : BasePool := (.leaf ⟨((5635, 230, -1610), (230, 5635,
    1610), (1610,
    -1610, 5405)), 3, 0, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0016 : BasePool := (.leaf ⟨((-5185, -1360, 2380), (1360,
    3145,
    4760), (-2380, 4760,
    -2465)), 2, 0, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0017 : BasePool := (.node gPool2p0_pool0_part_0015
    gPool2p0_pool0_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0018 : BasePool := (.leaf ⟨((-425, -4760, -3400), (-3400,
    2975, -3740), (4760,
    1700, -2975)), 2, 0, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0019 : BasePool := (.leaf ⟨((5185, -2720, 340), (2720,
    5015,
    -1360), (340, 1360,
    5695)), 1, 0, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0020 : BasePool := (.node gPool2p0_pool0_part_0018
    gPool2p0_pool0_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0021 : BasePool := (.node gPool2p0_pool0_part_0017
    gPool2p0_pool0_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0022 : BasePool := (.leaf ⟨((-935, 340, -5780), (-3740,
    -4505,
    340),
    (-4420, 3740, 935)), 1, 0, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0023 : BasePool := (.leaf ⟨((5185, 2720, 340), (-2720,
    5015,
    1360), (340,
    -1360, 5695)), 3, 0, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0024 : BasePool := (.node gPool2p0_pool0_part_0022
    gPool2p0_pool0_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0025 : BasePool := (.leaf ⟨((-4071, -4140, -828), (-828,
    -345,
    5796),
    (-4140, 4140, -345)), 0, 2, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0026 : BasePool := (.leaf ⟨((-5175, 2760, 0), (1656, 3105,
    4692), (2208,
    4140, -3519)), 0, 3, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0027 : BasePool := (.node gPool2p0_pool0_part_0025
    gPool2p0_pool0_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0028 : BasePool := (.node gPool2p0_pool0_part_0024
    gPool2p0_pool0_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0029 : BasePool := (.node gPool2p0_pool0_part_0021
    gPool2p0_pool0_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0030 : BasePool := (.node gPool2p0_pool0_part_0014
    gPool2p0_pool0_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0031 : BasePool := (.leaf ⟨((3105, 2760, -4140),
    (-1656, 5175, 2208), (4692, 0, 3519)), 0, 3, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0032 : BasePool := (.leaf ⟨((3519, 4140, 2208), (-4692,
    3105, 1656), (0, -2760, 5175)), 0, 3, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0033 : BasePool := (.node gPool2p0_pool0_part_0031
    gPool2p0_pool0_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0034 : BasePool := (.leaf ⟨((345, 4140, 4140), (828, 4071,
    -4140), (-5796, 828, -345)), 0, 4, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0035 : BasePool := (.leaf ⟨((3519, 2208, -4140), (0, 5175,
    2760),
    (4692, -1656, 3105)), 0, 4, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0036 : BasePool := (.node gPool2p0_pool0_part_0034
    gPool2p0_pool0_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0037 : BasePool := (.node gPool2p0_pool0_part_0033
    gPool2p0_pool0_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0038 : BasePool := (.leaf ⟨((-5661, 1530, 102), (102, 765,
    -5814), (-1530, -5610, -765)), 0, 2, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0039 : BasePool := (.leaf ⟨((1683, 5406, 1530), (-306,
    1683,
    -5610),
    (-5610, 1530, 765)), 0, 4, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0040 : BasePool := (.node gPool2p0_pool0_part_0038
    gPool2p0_pool0_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0041 : BasePool := (.leaf ⟨((-3213, 1734, -4590), (3366,
    -3213,
    -3570), (-3570, -4590, 765)), 0, 4, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0042 : BasePool := (.leaf ⟨((-4947, 1530, -2754), (-1530,
    3315,
    4590), (2754, 4590, -2397)), 0, 3, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0043 : BasePool := (.node gPool2p0_pool0_part_0041
    gPool2p0_pool0_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0044 : BasePool := (.node gPool2p0_pool0_part_0040
    gPool2p0_pool0_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0045 : BasePool := (.node gPool2p0_pool0_part_0037
    gPool2p0_pool0_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0046 : BasePool := (.leaf ⟨((2397, 4590,
    2754), (-4590, 3315, -1530), (-2754, -1530, 4947)), 0, 3, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0047 : BasePool := (.leaf ⟨((-5175, 1656,
    -2208), (-2760, -3105, 4140), (0, 4692, 3519)), 0, 6, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0048 : BasePool := (.node gPool2p0_pool0_part_0046
    gPool2p0_pool0_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0049 : BasePool := (.leaf ⟨((-3105, -4140,
    2760), (276, 3105, 4968), (-4968, 2760, -1449)), 0, 2, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0050 : BasePool := (.leaf ⟨((-3105, -2760, -4140),
    (4968, -1449, -2760), (276, -4968, 3105)), 0, 4, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0051 : BasePool := (.node gPool2p0_pool0_part_0049
    gPool2p0_pool0_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0052 : BasePool := (.node gPool2p0_pool0_part_0048
    gPool2p0_pool0_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0053 : BasePool := (.leaf ⟨((-3213,
    -4590, -1734), (-3570, 765, 4590), (-3366, 3570, -3213)), 0, 2, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0054 : BasePool := (.leaf ⟨((-4131,
    -3570, 2142), (2142, 765, 5406), (-3570, 4590, 765)), 0, 2, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0055 : BasePool := (.node gPool2p0_pool0_part_0053
    gPool2p0_pool0_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0056 : BasePool := (.leaf ⟨((-1683,
    -306, -5610), (5406, -1683, -1530), (-1530, -5610, 765)), 0, 4, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0057 : BasePool := (.leaf ⟨((3565, -3910,
    2530), (-2530, -4301, -3082), (3910, 782, -4301)), 3, 6, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0058 : BasePool := (.node gPool2p0_pool0_part_0056
    gPool2p0_pool0_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0059 : BasePool := (.node gPool2p0_pool0_part_0055
    gPool2p0_pool0_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0060 : BasePool := (.node gPool2p0_pool0_part_0052
    gPool2p0_pool0_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0061 : BasePool := (.node gPool2p0_pool0_part_0045
    gPool2p0_pool0_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0062 : BasePool := (.node gPool2p0_pool0_part_0030
    gPool2p0_pool0_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0063 : BasePool := (.leaf ⟨((-1955, -782, -5474), (-5290,
    1955, 1610), (1610, 5474, -1357)), 1, 6,
    2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0064 : BasePool := (.leaf ⟨((5635, -1610, 230), (-1150,
    -4531,
    -3542), (1150, 3358, -4669)), 2, 6, 16,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0065 : BasePool := (.node gPool2p0_pool0_part_0063
    gPool2p0_pool0_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0066 : BasePool := (.leaf ⟨((-1955, -3266, -4462), (3910,
    -4163, 1334), (-3910, -2530, 3565)), 2, 6,
    18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0067 : BasePool := (.leaf ⟨((3565, 1610, -4370), (322,
    5405,
    2254), (4646, -1610, 3197)), 3, 3, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0068 : BasePool := (.node gPool2p0_pool0_part_0066
    gPool2p0_pool0_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0069 : BasePool := (.node gPool2p0_pool0_part_0065
    gPool2p0_pool0_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0070 : BasePool := (.leaf ⟨((-1955, -5290, -1610), (-782,
    1955, -5474), (5474, -1610, -1357)), 3,
    3, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0071 : BasePool := (.leaf ⟨((-4531, -3542, -1150), (-3358,
    4669, -1150), (1610, -230, -5635)), 3, 4,
    6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0072 : BasePool := (.node gPool2p0_pool0_part_0070
    gPool2p0_pool0_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0073 : BasePool := (.leaf ⟨((-115, -5290, -2530), (-5842,
    -115, 506), (-506, 2530, -5267)), 1, 3,
    6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0074 : BasePool := (.leaf ⟨((-4163, 2530, -3266), (-1334,
    3565, 4462), (3910, 3910, -1955)), 1, 3, 16,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0075 : BasePool := (.node gPool2p0_pool0_part_0073
    gPool2p0_pool0_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0076 : BasePool := (.node gPool2p0_pool0_part_0072
    gPool2p0_pool0_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0077 : BasePool := (.node gPool2p0_pool0_part_0069
    gPool2p0_pool0_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0078 : BasePool := (.leaf ⟨((4669, -230, 3542), (1150,
    5635,
    -1150), (-3358, 1610,
    4531)), 2, 2, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0079 : BasePool := (.leaf ⟨((2093, -230, 5474), (1426,
    -5635,
    -782), (5290, 1610, -1955)),
    3, 2, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0080 : BasePool := (.node gPool2p0_pool0_part_0078
    gPool2p0_pool0_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0081 : BasePool := (.leaf ⟨((4669, -3542, 230), (3358,
    4531,
    1610), (-1150, -1150, 5635)),
    2, 4, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0082 : BasePool := (.leaf ⟨((4669, 3358, -1150), (3542,
    -4531,
    1150), (-230, -1610, -5635)), 2, 4,
    16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0083 : BasePool := (.node gPool2p0_pool0_part_0081
    gPool2p0_pool0_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0084 : BasePool := (.node gPool2p0_pool0_part_0080
    gPool2p0_pool0_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0085 : BasePool := (.leaf ⟨((2975, 4760, 1700), (-952,
    2465,
    -5236), (-4964, 2380,
    2023)), 1, 2, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0086 : BasePool := (.leaf ⟨((3553, 4420, -1496), (-3196,
    935,
    -4828), (-3400, 3740, 2975)),
    1, 2, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0087 : BasePool := (.node gPool2p0_pool0_part_0085
    gPool2p0_pool0_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0088 : BasePool := (.leaf ⟨((-5015, 1360, 2720), (-2992,
    -3145, -3944), (544, -4760, 3383)),
    2, 3, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0089 : BasePool := (.leaf ⟨((-2975, -3740, -3400), (-2788,
    4505, -2516), (4216, 340, -4063)), 2, 3,
    0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0090 : BasePool := (.node gPool2p0_pool0_part_0088
    gPool2p0_pool0_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0091 : BasePool := (.node gPool2p0_pool0_part_0087
    gPool2p0_pool0_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0092 : BasePool := (.node gPool2p0_pool0_part_0084
    gPool2p0_pool0_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0093 : BasePool := (.node gPool2p0_pool0_part_0077
    gPool2p0_pool0_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0094 : BasePool := (.leaf ⟨((3553, 4420, 1496), (-3196,
    935,
    4828),
    (3400, -3740, 2975)), 2, 3, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0095 : BasePool := (.leaf ⟨((2465, -952, 5236), (4760,
    2975,
    -1700), (-2380,
    4964, 2023)), 2, 6, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0096 : BasePool := (.node gPool2p0_pool0_part_0094
    gPool2p0_pool0_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0097 : BasePool := (.leaf ⟨((-5695, -1292, -544), (340,
    935,
    -5780), (1360,
    -5644, -833)), 3, 6, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0098 : BasePool := (.leaf ⟨((4505, 1972, -3196), (340,
    -5185,
    -2720), (-3740, 1904,
    -4097)), 3, 6, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0099 : BasePool := (.node gPool2p0_pool0_part_0097
    gPool2p0_pool0_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0100 : BasePool := (.node gPool2p0_pool0_part_0096
    gPool2p0_pool0_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0101 : BasePool := (.leaf ⟨((-5695, 884, 1088), (-340,
    -5287,
    2516),
    (1360, 2380, 5185)), 1, 6, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0102 : BasePool := (.leaf ⟨((-1921, -5372, -1360), (-4828,
    2329, -2380),
    (2720, 340, -5185)), 3, 4, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0103 : BasePool := (.node gPool2p0_pool0_part_0101
    gPool2p0_pool0_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0104 : BasePool := (.leaf ⟨((4777, -136, 3400), (-3400,
    -425,
    4760),
    (136, -5848, -425)), 3, 4, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0105 : BasePool := (.leaf ⟨((-5085, 2370, -1710), (1530,
    -765,
    -5610), (-2490,
    -5310, 45)), 0, 0, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0106 : BasePool := (.node gPool2p0_pool0_part_0104
    gPool2p0_pool0_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0107 : BasePool := (.node gPool2p0_pool0_part_0103
    gPool2p0_pool0_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0108 : BasePool := (.node gPool2p0_pool0_part_0100
    gPool2p0_pool0_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0109 : BasePool := (.leaf ⟨((-2205, -3990, -3690), (4590,
    765,
    -3570), (2910, -4230, 2835)), 0, 0, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0110 : BasePool := (.leaf ⟨((-765, -5610, -1530), (-5310,
    45,
    2490),
    (-2370, 1710, -5085)), 0, 0, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0111 : BasePool := (.node gPool2p0_pool0_part_0109
    gPool2p0_pool0_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0112 : BasePool := (.leaf ⟨((4097, -3740, 1904), (-3196,
    -4505,
    -1972), (2720, 340, -5185)), 3, 3, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0113 : BasePool := (.leaf ⟨((5287, -340, -2516), (884,
    5695,
    1088),
    (2380, -1360, 5185)), 3, 3, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0114 : BasePool := (.node gPool2p0_pool0_part_0112
    gPool2p0_pool0_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0115 : BasePool := (.node gPool2p0_pool0_part_0111
    gPool2p0_pool0_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0116 : BasePool := (.leaf ⟨((5715, -270, 1290), (870, 5085,
    -2790), (-990, 2910, 4995)), 0, 0, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0117 : BasePool := (.leaf ⟨((-2835, -5130, -210), (-5070,
    2835, -810),
    (810, -210, -5805)), 0, 0, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0118 : BasePool := (.node gPool2p0_pool0_part_0116
    gPool2p0_pool0_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0119 : BasePool := (.leaf ⟨((4995, -2790, 1290), (2910,
    5085,
    -270),
    (-990, 870, 5715)), 0, 0, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0120 : BasePool := (.leaf ⟨((5715, -270, -1290), (870,
    5085,
    2790), (990,
    -2910, 4995)), 0, 0, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0121 : BasePool := (.node gPool2p0_pool0_part_0119
    gPool2p0_pool0_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0122 : BasePool := (.node gPool2p0_pool0_part_0118
    gPool2p0_pool0_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0123 : BasePool := (.node gPool2p0_pool0_part_0115
    gPool2p0_pool0_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0124 : BasePool := (.node gPool2p0_pool0_part_0108
    gPool2p0_pool0_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0125 : BasePool := (.node gPool2p0_pool0_part_0093
    gPool2p0_pool0_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0126 : BasePool := (.node gPool2p0_pool0_part_0062
    gPool2p0_pool0_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0127 : BasePool := (.leaf ⟨((4125,
    -990, 4050), (2250, 5325, -990), (-3510, 2250, 4125)), 0, 0, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0128 : BasePool := (.leaf ⟨((5715, 1290,
    270), (-990, 4995, -2910), (-870, 2790, 5085)), 0, 0, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0129 : BasePool := (.node gPool2p0_pool0_part_0127
    gPool2p0_pool0_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0130 : BasePool := (.leaf ⟨((5085, 2790,
    -870), (-2910, 4995, -990), (270, 1290, 5715)), 0, 0, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0131 : BasePool := (.leaf ⟨((-2355, 810, -5310),
    (-4590, -3315, 1530), (-2790, 4770, 1965)), 0, 0, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0132 : BasePool := (.node gPool2p0_pool0_part_0130
    gPool2p0_pool0_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0133 : BasePool := (.node gPool2p0_pool0_part_0129
    gPool2p0_pool0_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0134 : BasePool := (.leaf ⟨((1965, 630,
    5490), (-3330, -4515, 1710), (4410, -3690, -1155)), 0, 0, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0135 : BasePool := (.leaf ⟨((2835, -2910,
    4230), (3690, -2205, -3990), (3570, 4590, 765)), 0, 0, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0136 : BasePool := (.node gPool2p0_pool0_part_0134
    gPool2p0_pool0_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0137 : BasePool := (.leaf ⟨((4275, 2490,
    -3150), (-450, -4275, -3990), (-3990, 3150, -2925)), 0, 0, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0138 : BasePool := (.leaf ⟨((2835, -810,
    5070), (-210, -5805, -810), (5130, 210, -2835)), 0, 0, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0139 : BasePool := (.node gPool2p0_pool0_part_0137
    gPool2p0_pool0_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0140 : BasePool := (.node gPool2p0_pool0_part_0136
    gPool2p0_pool0_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0141 : BasePool := (.node gPool2p0_pool0_part_0133
    gPool2p0_pool0_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0142 : BasePool := (.leaf ⟨((45, 1710, 5610), (-2490, 5085,
    -1530), (-5310, -2370, 765)), 0, 0, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0143 : BasePool := (.leaf ⟨((5085,
    -2910, 270), (2790, 4995, 1290), (-870, -990, 5715)), 0, 0, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0144 : BasePool := (.node gPool2p0_pool0_part_0142
    gPool2p0_pool0_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0145 : BasePool := (.leaf ⟨((-2925,
    -3150, -3990), (3990, -4275, 450), (-3150, -2490, 4275)), 0, 0, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0146 : BasePool := (.leaf ⟨((4125, 3510,
    -2250), (-4050, 4125, -990), (990, 2250, 5325)), 0, 0, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0147 : BasePool := (.node gPool2p0_pool0_part_0145
    gPool2p0_pool0_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0148 : BasePool := (.node gPool2p0_pool0_part_0144
    gPool2p0_pool0_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0149 : BasePool := (.leaf ⟨((-3315, -1530, -4590), (-4770,
    1965, 2790), (810, 5310, -2355)), 0, 0, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0150 : BasePool := (.leaf ⟨((-4515, 1710, -3330), (-3690,
    -1155, 4410), (630, 5490, 1965)), 0, 0, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0151 : BasePool := (.node gPool2p0_pool0_part_0149
    gPool2p0_pool0_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0152 : BasePool := (.leaf ⟨((4275, 3150, 2490), (3990,
    -2925,
    -3150), (-450, 3990, -4275)), 0, 0, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0153 : BasePool := (.leaf ⟨((765, 3570, 4590), (4230, 2835,
    -2910), (-3990, 3690, -2205)), 0, 0, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0154 : BasePool := (.node gPool2p0_pool0_part_0152
    gPool2p0_pool0_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0155 : BasePool := (.node gPool2p0_pool0_part_0151
    gPool2p0_pool0_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0156 : BasePool := (.node gPool2p0_pool0_part_0148
    gPool2p0_pool0_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0157 : BasePool := (.node gPool2p0_pool0_part_0141
    gPool2p0_pool0_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0158 : BasePool := (.leaf ⟨((5085, -870, 2790), (270, 5715,
    1290), (-2910, -990, 4995)), 0,
    0, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0159 : BasePool := (.leaf ⟨((-2355, -810, -5310), (4590,
    -3315, -1530), (-2790, -4770, 1965)), 0, 0,
    7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0160 : BasePool := (.node gPool2p0_pool0_part_0158
    gPool2p0_pool0_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0161 : BasePool := (.leaf ⟨((5325, -990, 2250), (2250,
    4125,
    -3510), (-990, 4050, 4125)), 0, 0,
    13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0162 : BasePool := (.leaf ⟨((1965, 4410, 3330), (5490,
    -1155,
    -1710), (-630, 3690, -4515)), 0, 0, 13,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0163 : BasePool := (.node gPool2p0_pool0_part_0161
    gPool2p0_pool0_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0164 : BasePool := (.node gPool2p0_pool0_part_0160
    gPool2p0_pool0_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0165 : BasePool := (.leaf ⟨((-4275, 450, 3990), (-2490,
    4275,
    -3150), (-3150, -3990,
    -2925)), 0, 0, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0166 : BasePool := (.leaf ⟨((4995, 2910, -990), (-2790,
    5085,
    870), (1290, -270, 5715)),
    0, 0, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0167 : BasePool := (.node gPool2p0_pool0_part_0165
    gPool2p0_pool0_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0168 : BasePool := (.leaf ⟨((765, 2370, 5310), (-1530,
    -5085,
    2490), (5610, -1710, -45)),
    0, 0, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0169 : BasePool := (.leaf ⟨((5735, -1180, -340), (140,
    -985,
    5780), (-1220, -5660, -935)), 1, 0,
    1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0170 : BasePool := (.node gPool2p0_pool0_part_0168
    gPool2p0_pool0_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0171 : BasePool := (.node gPool2p0_pool0_part_0167
    gPool2p0_pool0_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0172 : BasePool := (.node gPool2p0_pool0_part_0164
    gPool2p0_pool0_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0173 : BasePool := (.leaf ⟨((5065, -2720, -1160), (-2560,
    -5185, 980), (-1480,
    -340, -5665)), 1, 0, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0174 : BasePool := (.leaf ⟨((-2215, -5380, 740), (340,
    -935,
    -5780), (5420, -2140,
    665)), 1, 0, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0175 : BasePool := (.node gPool2p0_pool0_part_0173
    gPool2p0_pool0_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0176 : BasePool := (.leaf ⟨((-3895, 3560, -2560), (3160,
    -95,
    -4940), (-3040, -4660,
    -1855)), 1, 0, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0177 : BasePool := (.leaf ⟨((-5665, 980, 1160), (340, 5185,
    -2720), (-1480, -2560,
    -5065)), 1, 0, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0178 : BasePool := (.node gPool2p0_pool0_part_0176
    gPool2p0_pool0_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0179 : BasePool := (.node gPool2p0_pool0_part_0175
    gPool2p0_pool0_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0180 : BasePool := (.leaf ⟨((-5735, -740, -980), (-620,
    5785,
    -740),
    (1060, -620, -5735)), 1, 0, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0181 : BasePool := (.leaf ⟨((-2585, -3860, 3580), (-2980,
    -2215, -4540),
    (4340, -3820, -985)), 1, 0, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0182 : BasePool := (.node gPool2p0_pool0_part_0180
    gPool2p0_pool0_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0183 : BasePool := (.leaf ⟨((425, 5240, 2600), (4760,
    -1825,
    2900),
    (3400, 1900, -4385)), 1, 0, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0184 : BasePool := (.leaf ⟨((-5695, -340, -1360), (-340,
    5855,
    -40), (1360,
    40, -5705)), 1, 0, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0185 : BasePool := (.node gPool2p0_pool0_part_0183
    gPool2p0_pool0_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0186 : BasePool := (.node gPool2p0_pool0_part_0182
    gPool2p0_pool0_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0187 : BasePool := (.node gPool2p0_pool0_part_0179
    gPool2p0_pool0_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0188 : BasePool := (.node gPool2p0_pool0_part_0172
    gPool2p0_pool0_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0189 : BasePool := (.node gPool2p0_pool0_part_0157
    gPool2p0_pool0_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0190 : BasePool := (.leaf ⟨((4505, -3460,
    1460), (-340, 1895, 5540), (-3740, -4340, 1255)), 1, 0, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0191 : BasePool := (.leaf ⟨((-5665, -1480, 340),
    (-1160, 5065, 2720), (-980, 2560, -5185)), 2, 0, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0192 : BasePool := (.node gPool2p0_pool0_part_0190
    gPool2p0_pool0_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0193 : BasePool := (.leaf ⟨((5855, -340, 40),
    (-340, -5695, 1360), (-40, -1360, -5705)), 2, 0, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0194 : BasePool := (.leaf ⟨((3815, 3740, -2420), (2420,
    935, 5260), (3740, -4420, -935)), 2, 0, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0195 : BasePool := (.node gPool2p0_pool0_part_0193
    gPool2p0_pool0_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0196 : BasePool := (.node gPool2p0_pool0_part_0192
    gPool2p0_pool0_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0197 : BasePool := (.leaf ⟨((-4505, 340, 3740),
    (-3140, -3545, -3460), (2060, -4660, 2905)), 2, 0, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0198 : BasePool := (.leaf ⟨((4375, -3200, 2240),
    (-3200, -4865, -700), (2240, -700, -5375)), 2, 0, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0199 : BasePool := (.node gPool2p0_pool0_part_0197
    gPool2p0_pool0_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0200 : BasePool := (.leaf ⟨((-3745, -1240,
    -4340), (-1240, 5705, -560), (4340, 560, -3905)), 2, 0, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0201 : BasePool := (.leaf ⟨((-95, 4660, 3560),
    (-4940, 1855, -2560), (-3160, -3040, 3895)), 2, 0, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0202 : BasePool := (.node gPool2p0_pool0_part_0200
    gPool2p0_pool0_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0203 : BasePool := (.node gPool2p0_pool0_part_0199
    gPool2p0_pool0_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0204 : BasePool := (.node gPool2p0_pool0_part_0196
    gPool2p0_pool0_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0205 : BasePool := (.leaf ⟨((-935, -5780, -340), (-2140,
    665,
    -5420), (5380, -740, -2215)), 2, 0, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0206 : BasePool := (.leaf ⟨((3145, 4760, 1360), (4840,
    -3295,
    340), (1040, 940, -5695)), 3, 0, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0207 : BasePool := (.node gPool2p0_pool0_part_0205
    gPool2p0_pool0_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0208 : BasePool := (.leaf ⟨((-4385, -3400, 1900), (-2600,
    425,
    -5240), (2900, -4760, -1825)), 3, 0, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0209 : BasePool := (.leaf ⟨((-2975, 1700, -4760), (4900,
    -385,
    -3200), (-1240, -5600, -1225)), 3, 0, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0210 : BasePool := (.node gPool2p0_pool0_part_0208
    gPool2p0_pool0_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0211 : BasePool := (.node gPool2p0_pool0_part_0207
    gPool2p0_pool0_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0212 : BasePool := (.leaf ⟨((1865, 1480, 5360), (-5560,
    415,
    1820), (80, -5660, 1535)), 3, 0, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0213 : BasePool := (.leaf ⟨((-4895, 2840, 1540), (760,
    -1705,
    5560), (3140, 4840, 1055)), 3, 0, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0214 : BasePool := (.node gPool2p0_pool0_part_0212
    gPool2p0_pool0_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0215 : BasePool := (.leaf ⟨((5225, -1760, 2000), (-1760,
    1025,
    5500), (-2000, -5500, 385)), 3, 0, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0216 : BasePool := (.leaf ⟨((1485, 4410, 3570), (210, 3645,
    -4590), (-5670, 1290, 765)), 0, 0, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0217 : BasePool := (.node gPool2p0_pool0_part_0215
    gPool2p0_pool0_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0218 : BasePool := (.node gPool2p0_pool0_part_0214
    gPool2p0_pool0_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0219 : BasePool := (.node gPool2p0_pool0_part_0211
    gPool2p0_pool0_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0220 : BasePool := (.node gPool2p0_pool0_part_0204
    gPool2p0_pool0_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0221 : BasePool := (.leaf ⟨((3815, 2420, 3740), (-3740,
    -935,
    4420), (2420, -5260, 935)), 1, 0, 1,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0222 : BasePool := (.leaf ⟨((5695, 1360, 340), (1040,
    -3145,
    -4840), (-940, 4760, -3295)), 1, 0, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0223 : BasePool := (.node gPool2p0_pool0_part_0221
    gPool2p0_pool0_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0224 : BasePool := (.leaf ⟨((4415, -2740, 2720), (-2380,
    -5185, -1360), (3040, -80, -5015)), 1, 0, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0225 : BasePool := (.leaf ⟨((5185, 340, -2720), (980,
    -5665,
    1160), (-2560, -1480, -5065)), 1, 0, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0226 : BasePool := (.node gPool2p0_pool0_part_0224
    gPool2p0_pool0_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0227 : BasePool := (.node gPool2p0_pool0_part_0223
    gPool2p0_pool0_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0228 : BasePool := (.leaf ⟨((-3175, -2740, 4100), (3260,
    -4825, -700), (3700, 1900, 4135)), 1, 0,
    6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0229 : BasePool := (.leaf ⟨((1535, 5660, 80), (1820, -415,
    -5560), (-5360, 1480, -1865)), 1, 0, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0230 : BasePool := (.node gPool2p0_pool0_part_0228
    gPool2p0_pool0_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0231 : BasePool := (.leaf ⟨((2665, 4720, -2240), (-1040,
    -1985, -5420), (-5120, 2860, -65)), 1, 0, 10,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0232 : BasePool := (.leaf ⟨((-985, -3580, -4540), (-4340,
    -2585, 2980), (-3820, 3860, -2215)), 1, 0, 16,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0233 : BasePool := (.node gPool2p0_pool0_part_0231
    gPool2p0_pool0_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0234 : BasePool := (.node gPool2p0_pool0_part_0230
    gPool2p0_pool0_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0235 : BasePool := (.node gPool2p0_pool0_part_0227
    gPool2p0_pool0_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0236 : BasePool := (.leaf ⟨((5065, -2720, 1160), (-2560,
    -5185, -980), (1480, 340,
    -5665)), 2, 0, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0237 : BasePool := (.leaf ⟨((4225, 1600, 3740), (-4000,
    2615,
    3400), (-740, -5000, 2975)),
    2, 0, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0238 : BasePool := (.node gPool2p0_pool0_part_0236
    gPool2p0_pool0_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0239 : BasePool := (.leaf ⟨((-935, -3740, -4420), (2420,
    3815,
    -3740), (5260, -2420, 935)),
    2, 0, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0240 : BasePool := (.leaf ⟨((-415, 1820, 5560), (5660,
    1535,
    -80), (-1480, 5360, -1865)), 2, 0, 5,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0241 : BasePool := (.node gPool2p0_pool0_part_0239
    gPool2p0_pool0_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0242 : BasePool := (.node gPool2p0_pool0_part_0238
    gPool2p0_pool0_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0243 : BasePool := (.leaf ⟨((-1375, -5260, 2200), (-2740,
    -1375, -5000), (5000, -2200,
    -2135)), 2, 0, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0244 : BasePool := (.leaf ⟨((-4895, -3140, -760), (1540,
    -1055, -5560), (2840, -4840,
    1705)), 2, 0, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0245 : BasePool := (.node gPool2p0_pool0_part_0243
    gPool2p0_pool0_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0246 : BasePool := (.leaf ⟨((-5215, 2060, 1720), (-2420,
    -1985, -4960), (-1160,
    -5120, 2615)), 2, 0, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0247 : BasePool := (.leaf ⟨((5785, 220, -940), (-940, 2585,
    -5180), (220, 5260,
    2585)), 2, 0, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0248 : BasePool := (.node gPool2p0_pool0_part_0246
    gPool2p0_pool0_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0249 : BasePool := (.node gPool2p0_pool0_part_0245
    gPool2p0_pool0_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0250 : BasePool := (.node gPool2p0_pool0_part_0242
    gPool2p0_pool0_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0251 : BasePool := (.node gPool2p0_pool0_part_0235
    gPool2p0_pool0_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0252 : BasePool := (.node gPool2p0_pool0_part_0220
    gPool2p0_pool0_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0253 : BasePool := (.node gPool2p0_pool0_part_0189
    gPool2p0_pool0_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0254 : BasePool := (.node gPool2p0_pool0_part_0126
    gPool2p0_pool0_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0255 : BasePool := (.leaf ⟨((-4415,
    -3860, 80), (-3820, 4385, 760), (-560, 520, -5815)), 2, 0, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0256 : BasePool := (.leaf ⟨((2585, 4940,
    -1820), (-4420, 935, -3740), (-2860, 3020, 4135)), 2, 0, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0257 : BasePool := (.node gPool2p0_pool0_part_0255
    gPool2p0_pool0_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0258 : BasePool := (.leaf ⟨((5185,
    2380, -1360), (-1460, -65, -5680), (-2320, 5360, 535)), 2, 0, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0259 : BasePool := (.leaf ⟨((535, 2320,
    5360), (1360, 5185, -2380), (-5680, 1460, -65)), 2, 0, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0260 : BasePool := (.node gPool2p0_pool0_part_0258
    gPool2p0_pool0_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0261 : BasePool := (.node gPool2p0_pool0_part_0257
    gPool2p0_pool0_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0262 : BasePool := (.leaf ⟨((4135, 2860, 3020), (1820,
    2585,
    -4940), (-3740, 4420, 935)), 2, 0, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0263 : BasePool := (.leaf ⟨((4865,
    3200, 700), (3200, -4375, -2240), (-700, 2240, -5375)), 2, 0, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0264 : BasePool := (.node gPool2p0_pool0_part_0262
    gPool2p0_pool0_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0265 : BasePool := (.leaf ⟨((1985,
    2420, 4960), (-2060, 5215, -1720), (-5120, -1160, 2615)), 2, 0, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0266 : BasePool := (.leaf ⟨((-385,
    -5500, -2000), (5500, -1025, 1760), (-2000, -1760, 5225)), 2, 0, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0267 : BasePool := (.node gPool2p0_pool0_part_0265
    gPool2p0_pool0_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0268 : BasePool := (.node gPool2p0_pool0_part_0264
    gPool2p0_pool0_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0269 : BasePool := (.node gPool2p0_pool0_part_0261
    gPool2p0_pool0_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0270 : BasePool := (.leaf ⟨((-5695, -1360, 340), (1360,
    -5705,
    -40), (340, 40, 5855)), 2, 0, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0271 : BasePool := (.leaf ⟨((-5185, 1360, -2380), (80,
    -5015,
    -3040), (-2740, -2720, 4415)), 3, 0, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0272 : BasePool := (.node gPool2p0_pool0_part_0270
    gPool2p0_pool0_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0273 : BasePool := (.leaf ⟨((-3785, 2720, -3560), (-2240,
    -5185, -1580), (-3880, 340, 4385)), 3, 0, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0274 : BasePool := (.leaf ⟨((5735, 340, -1180), (1220,
    -935,
    5660), (140, -5780, -985)), 3, 0, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0275 : BasePool := (.node gPool2p0_pool0_part_0273
    gPool2p0_pool0_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0276 : BasePool := (.node gPool2p0_pool0_part_0272
    gPool2p0_pool0_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0277 : BasePool := (.leaf ⟨((1895, 340, 5540), (3460, 4505,
    -1460), (-4340, 3740, 1255)), 3, 0, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0278 : BasePool := (.leaf ⟨((-3895, -3560, -2560), (-3160,
    -95, 4940), (-3040, 4660, -1855)), 3, 0, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0279 : BasePool := (.node gPool2p0_pool0_part_0277
    gPool2p0_pool0_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0280 : BasePool := (.leaf ⟨((865, 5540, 1720), (-4580,
    -415,
    3640), (3560, -1880, 4265)), 3, 0, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0281 : BasePool := (.leaf ⟨((4415, 3820, 560), (-3860,
    4385,
    520), (-80, -760, 5815)), 3, 0, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0282 : BasePool := (.node gPool2p0_pool0_part_0280
    gPool2p0_pool0_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0283 : BasePool := (.node gPool2p0_pool0_part_0279
    gPool2p0_pool0_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0284 : BasePool := (.node gPool2p0_pool0_part_0276
    gPool2p0_pool0_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0285 : BasePool := (.node gPool2p0_pool0_part_0269
    gPool2p0_pool0_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0286 : BasePool := (.leaf ⟨((2585, 5260, -220), (-5180,
    2585,
    940), (940, -220, 5785)), 3,
    0, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0287 : BasePool := (.leaf ⟨((-5695, 940, 1040), (340,
    -3295,
    4840), (1360, 4760, 3145)), 3, 0, 18,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0288 : BasePool := (.node gPool2p0_pool0_part_0286
    gPool2p0_pool0_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0289 : BasePool := (.leaf ⟨((1395, 5610, -990), (5082,
    -765,
    2826), (2574, -1530, -5043)), 0, 2, 2,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0290 : BasePool := (.leaf ⟨((-4947, -1530, 2754), (54,
    5085,
    2922), (-3150, 2490, -4275)), 0, 2, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0291 : BasePool := (.node gPool2p0_pool0_part_0289
    gPool2p0_pool0_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0292 : BasePool := (.node gPool2p0_pool0_part_0288
    gPool2p0_pool0_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0293 : BasePool := (.leaf ⟨((-4275, -2490, -3150), (3462,
    45,
    -4734), (2034, -5310, 1437)), 0, 2,
    12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0294 : BasePool := (.leaf ⟨((-5661, -1530, 102), (630,
    -1965,
    5490), (-1398, 5310, 2061)), 0, 2, 16,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0295 : BasePool := (.node gPool2p0_pool0_part_0293
    gPool2p0_pool0_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0296 : BasePool := (.leaf ⟨((2637, -870, 5166), (2166,
    -5085,
    -1962), (4770, 2790, -1965)), 0, 2,
    16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0297 : BasePool := (.leaf ⟨((3213, 1290, 4734), (-1734,
    -4995,
    2538), (4590, -2790, -2355)), 0, 2, 17,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0298 : BasePool := (.node gPool2p0_pool0_part_0296
    gPool2p0_pool0_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0299 : BasePool := (.node gPool2p0_pool0_part_0295
    gPool2p0_pool0_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0300 : BasePool := (.node gPool2p0_pool0_part_0292
    gPool2p0_pool0_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0301 : BasePool := (.leaf ⟨((-5085, 1710, -2370), (2718,
    4515,
    -2574), (1074, -3330,
    -4707)), 0, 3, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0302 : BasePool := (.leaf ⟨((-4077, 1290, -4014), (-2586,
    3645, 3798), (3330, 4410,
    -1965)), 0, 3, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0303 : BasePool := (.node gPool2p0_pool0_part_0301
    gPool2p0_pool0_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0304 : BasePool := (.leaf ⟨((4029, 3978, -1530), (-522,
    -1629,
    -5610), (-4230,
    3990, -765)), 0, 4, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0305 : BasePool := (.leaf ⟨((-819, -4758, -3330), (-3558,
    3069, -3510), (4590, 1530,
    -3315)), 0, 4, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0306 : BasePool := (.node gPool2p0_pool0_part_0304
    gPool2p0_pool0_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0307 : BasePool := (.node gPool2p0_pool0_part_0303
    gPool2p0_pool0_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0308 : BasePool := (.leaf ⟨((-5661, -102, 1530), (1398,
    2061,
    5310), (-630,
    5490, -1965)), 0, 4, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0309 : BasePool := (.leaf ⟨((675, -1950, -5490), (1614,
    5373,
    -1710), (5598, -1314,
    1155)), 0, 4, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0310 : BasePool := (.node gPool2p0_pool0_part_0308
    gPool2p0_pool0_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0311 : BasePool := (.leaf ⟨((2835, 5070, 810), (-3246,
    1053,
    4770), (3978, -2754,
    3315)), 0, 4, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0312 : BasePool := (.leaf ⟨((-5661, -1302, 810), (102,
    -3411,
    -4770), (1530, -4590,
    3315)), 0, 4, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0313 : BasePool := (.node gPool2p0_pool0_part_0311
    gPool2p0_pool0_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0314 : BasePool := (.node gPool2p0_pool0_part_0310
    gPool2p0_pool0_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0315 : BasePool := (.node gPool2p0_pool0_part_0307
    gPool2p0_pool0_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0316 : BasePool := (.node gPool2p0_pool0_part_0300
    gPool2p0_pool0_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0317 : BasePool := (.node gPool2p0_pool0_part_0285
    gPool2p0_pool0_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0318 : BasePool := (.leaf ⟨((4515, 3690, 630),
    (3690, -4221, -1722), (-630, 1722, -5571)), 0, 6, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0319 : BasePool := (.leaf ⟨((-4995, -2922, -954),
    (-1290, 3645, -4410), (2790, -3546, -3747)), 0, 6, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0320 : BasePool := (.node gPool2p0_pool0_part_0318
    gPool2p0_pool0_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0321 : BasePool := (.leaf ⟨((-1965, -5526, 18),
    (-630, 243, 5826), (-5490, 1950, -675)), 0, 6, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0322 : BasePool := (.leaf ⟨((-5325, -558, 2394), (-990,
    5715, -870), (-2250, -1194, -5283)), 0, 6, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0323 : BasePool := (.node gPool2p0_pool0_part_0321
    gPool2p0_pool0_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0324 : BasePool := (.node gPool2p0_pool0_part_0320
    gPool2p0_pool0_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0325 : BasePool := (.leaf ⟨((-1005, -5562,
    1566), (-3510, -675, -4650), (4590, -1734, -3213)), 0, 6, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0326 : BasePool := (.leaf ⟨((2205, 5418, 426),
    (3690, -1155, -4410), (-3990, 1926, -3843)), 0, 6, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0327 : BasePool := (.node gPool2p0_pool0_part_0325
    gPool2p0_pool0_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0328 : BasePool := (.leaf ⟨((5805, -774,
    -318), (810, 5757, 774), (210, -810, 5805)), 0, 6, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0329 : BasePool := (.leaf ⟨((5715, 1290, -270),
    (-990, 4995, 2910), (870, -2790, 5085)), 0, 0, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0330 : BasePool := (.node gPool2p0_pool0_part_0328
    gPool2p0_pool0_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0331 : BasePool := (.node gPool2p0_pool0_part_0327
    gPool2p0_pool0_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0332 : BasePool := (.node gPool2p0_pool0_part_0324
    gPool2p0_pool0_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0333 : BasePool := (.leaf ⟨((-1025, -3740, -4400), (3740,
    2975, -3400), (4400, -3400, 1865)), 1, 0, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0334 : BasePool := (.leaf ⟨((1985, 2060, 5120), (2420,
    -5215,
    1160), (4960, 1720, -2615)), 1, 0, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0335 : BasePool := (.node gPool2p0_pool0_part_0333
    gPool2p0_pool0_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0336 : BasePool := (.leaf ⟨((5705, -1240, 560), (-1240,
    -3745,
    4340), (-560, -4340, -3905)), 1, 0, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0337 : BasePool := (.leaf ⟨((2905, 4660, -2060), (-3460,
    3545,
    3140), (3740, -340, 4505)), 1, 0, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0338 : BasePool := (.node gPool2p0_pool0_part_0336
    gPool2p0_pool0_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0339 : BasePool := (.node gPool2p0_pool0_part_0335
    gPool2p0_pool0_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0340 : BasePool := (.leaf ⟨((-1705, -760, -5560), (-2840,
    -4895, 1540), (-4840, 3140, 1055)), 1, 0, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0341 : BasePool := (.leaf ⟨((4415, -3820, 560), (3860,
    4385,
    -520), (-80, 760, 5815)), 1, 0, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0342 : BasePool := (.node gPool2p0_pool0_part_0340
    gPool2p0_pool0_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0343 : BasePool := (.leaf ⟨((2465, 3080, 4340), (4760,
    -3415,
    -280), (2380, 3640, -3935)), 1, 0, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0344 : BasePool := (.leaf ⟨((1025, 1760, 5500), (1760,
    5225,
    -2000), (-5500, 2000, 385)), 2, 0, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0345 : BasePool := (.node gPool2p0_pool0_part_0343
    gPool2p0_pool0_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0346 : BasePool := (.node gPool2p0_pool0_part_0342
    gPool2p0_pool0_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0347 : BasePool := (.node gPool2p0_pool0_part_0339
    gPool2p0_pool0_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0348 : BasePool := (.node gPool2p0_pool0_part_0332
    gPool2p0_pool0_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0349 : BasePool := (.leaf ⟨((-425, 3400, 4760), (5800, 865,
    -100), (-760, 4700, -3425)), 2,
    0, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0350 : BasePool := (.leaf ⟨((4135, 700, 4100), (-1900,
    -4825,
    2740), (3700, -3260, -3175)), 2, 0, 8,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0351 : BasePool := (.node gPool2p0_pool0_part_0349
    gPool2p0_pool0_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0352 : BasePool := (.leaf ⟨((-2615, 1720, -4960), (1160,
    -5215, -2420), (-5120, -2060, 1985)), 2, 0,
    12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0353 : BasePool := (.leaf ⟨((-5215, 140, 2680), (2380,
    -2465,
    4760), (1240, 5320, 2135)), 2, 0, 12,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0354 : BasePool := (.node gPool2p0_pool0_part_0352
    gPool2p0_pool0_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0355 : BasePool := (.node gPool2p0_pool0_part_0351
    gPool2p0_pool0_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0356 : BasePool := (.leaf ⟨((1705, 4840, 2840), (-5560,
    1055,
    1540), (760, -3140, 4895)), 2,
    0, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0357 : BasePool := (.leaf ⟨((665, 5420, 2140), (740, -2215,
    5380), (5780, -340, -935)), 2, 0, 16,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0358 : BasePool := (.node gPool2p0_pool0_part_0356
    gPool2p0_pool0_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0359 : BasePool := (.leaf ⟨((-1895, -4340, -3460), (-5540,
    1255, 1460), (-340, 3740, -4505)), 2, 0,
    16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0360 : BasePool := (.leaf ⟨((-3145, 3440, -3560), (1360,
    -3455, -4540), (-4760, -3260, 1055)), 2, 0, 17,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0361 : BasePool := (.node gPool2p0_pool0_part_0359
    gPool2p0_pool0_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0362 : BasePool := (.node gPool2p0_pool0_part_0358
    gPool2p0_pool0_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0363 : BasePool := (.node gPool2p0_pool0_part_0355
    gPool2p0_pool0_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0364 : BasePool := (.leaf ⟨((-5015, -2480, 1760), (-1360,
    4865, 2980), (-2720, 2140,
    -4735)), 2, 0, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0365 : BasePool := (.leaf ⟨((-5695, -340, 1360), (-340,
    5855,
    40), (-1360, -40, -5705)),
    2, 0, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0366 : BasePool := (.node gPool2p0_pool0_part_0364
    gPool2p0_pool0_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0367 : BasePool := (.leaf ⟨((-5185, 2380, -1360), (2740,
    4415,
    -2720), (-80, -3040,
    -5015)), 3, 0, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0368 : BasePool := (.leaf ⟨((1025, 5500, 1760), (-5500,
    385,
    2000), (1760, -2000, 5225)),
    3, 0, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0369 : BasePool := (.node gPool2p0_pool0_part_0367
    gPool2p0_pool0_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0370 : BasePool := (.node gPool2p0_pool0_part_0366
    gPool2p0_pool0_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0371 : BasePool := (.leaf ⟨((5185, 80, 2740), (1360, 5015,
    -2720), (-2380, 3040,
    4415)), 3, 0, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0372 : BasePool := (.leaf ⟨((425, 5800, -760), (-3400, 865,
    4700), (4760, 100, 3425)), 3,
    0, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0373 : BasePool := (.node gPool2p0_pool0_part_0371
    gPool2p0_pool0_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0374 : BasePool := (.leaf ⟨((1053, 5070, 2754), (-3246,
    2835,
    -3978), (-4770, -810, 3315)), 0,
    2, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0375 : BasePool := (.leaf ⟨((-5043, 1530, -2574), (-2826,
    -765, 5082), (990, 5610, 1395)), 0, 2, 2,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0376 : BasePool := (.node gPool2p0_pool0_part_0374
    gPool2p0_pool0_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0377 : BasePool := (.node gPool2p0_pool0_part_0373
    gPool2p0_pool0_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0378 : BasePool := (.node gPool2p0_pool0_part_0370
    gPool2p0_pool0_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0379 : BasePool := (.node gPool2p0_pool0_part_0363
    gPool2p0_pool0_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0380 : BasePool := (.node gPool2p0_pool0_part_0348
    gPool2p0_pool0_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0381 : BasePool := (.node gPool2p0_pool0_part_0317
    gPool2p0_pool0_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0382 : BasePool := (.leaf ⟨((2355, 2790, 4590), (2538,
    -4995,
    1734), (4734, 1290, -3213)), 0, 2, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0383 : BasePool := (.leaf ⟨((1395, 990, 5610), (4158,
    -4125,
    -306),
    (3894, 4050, -1683)), 0, 2, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0384 : BasePool := (.node gPool2p0_pool0_part_0382
    gPool2p0_pool0_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0385 : BasePool := (.leaf ⟨((-1005, -3510, -4590), (-5562,
    -675,
    1734), (-1566, 4650, -3213)), 0, 2, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0386 : BasePool := (.leaf ⟨((-4125, 990, 4050), (4158,
    1395,
    3894),
    (-306, 5610, -1683)), 0, 2, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0387 : BasePool := (.node gPool2p0_pool0_part_0385
    gPool2p0_pool0_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0388 : BasePool := (.node gPool2p0_pool0_part_0384
    gPool2p0_pool0_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0389 : BasePool := (.leaf ⟨((2355, 5310, -810), (1998, -45,
    5514), (4986, -2490, -1827)), 0, 2, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0390 : BasePool := (.leaf ⟨((-2925, -3990, -3150), (1302,
    2925,
    -4914), (4914, -3150, -573)), 0, 2, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0391 : BasePool := (.node gPool2p0_pool0_part_0389
    gPool2p0_pool0_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0392 : BasePool := (.leaf ⟨((4125, 990, 4050), (-1458,
    -4995,
    2706), (3906, -2910, -3267)), 0, 2, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0393 : BasePool := (.leaf ⟨((5283, -870, 2394), (-1194,
    -5715,
    558),
    (2250, -990, -5325)), 0, 2, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0394 : BasePool := (.node gPool2p0_pool0_part_0392
    gPool2p0_pool0_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0395 : BasePool := (.node gPool2p0_pool0_part_0391
    gPool2p0_pool0_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0396 : BasePool := (.node gPool2p0_pool0_part_0388
    gPool2p0_pool0_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0397 : BasePool := (.leaf ⟨((-2061, -5310, -1398),
    (5490, -1965, -630), (102, -1530, 5661)), 0, 2, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0398 : BasePool := (.leaf ⟨((5757, 810, -774), (-774,
    5805, 318), (810, -210, 5805)), 0, 2, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0399 : BasePool := (.node gPool2p0_pool0_part_0397
    gPool2p0_pool0_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0400 : BasePool := (.leaf ⟨((1629, 3990, 3978), (5610,
    -765, -1530), (-522, 4230, -4029)), 0, 3, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0401 : BasePool := (.leaf ⟨((1251, 3570, 4482), (5730,
    -765,
    -990), (-18, 4590, -3651)), 0, 3, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0402 : BasePool := (.node gPool2p0_pool0_part_0400
    gPool2p0_pool0_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0403 : BasePool := (.node gPool2p0_pool0_part_0399
    gPool2p0_pool0_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0404 : BasePool := (.leaf ⟨((4419, -3570, 1458), (-2370,
    -765, 5310), (-3042, -4590, -2019)), 0, 3, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0405 : BasePool := (.leaf ⟨((5715, -1290, -270), (-102,
    765,
    -5814), (1314, 5670, 723)), 0, 3, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0406 : BasePool := (.node gPool2p0_pool0_part_0404
    gPool2p0_pool0_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0407 : BasePool := (.leaf ⟨((-4077, -1290, -4014), (2586,
    3645,
    -3798), (3330, -4410, -1965)), 0, 3, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0408 : BasePool := (.leaf ⟨((4557, 3150, -1926), (126,
    2925,
    5082),
    (3690, -3990, 2205)), 0, 3, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0409 : BasePool := (.node gPool2p0_pool0_part_0407
    gPool2p0_pool0_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0410 : BasePool := (.node gPool2p0_pool0_part_0406
    gPool2p0_pool0_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0411 : BasePool := (.node gPool2p0_pool0_part_0403
    gPool2p0_pool0_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0412 : BasePool := (.node gPool2p0_pool0_part_0396
    gPool2p0_pool0_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0413 : BasePool := (.leaf ⟨((-3987, 1950,
    -3834), (3666, 4275, -1638), (2250, -3510, -4125)), 0, 3, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0414 : BasePool := (.leaf ⟨((-2403, -4650,
    -2646), (4854, -675, -3222), (2250, -3510, 4125)), 0, 3, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0415 : BasePool := (.node gPool2p0_pool0_part_0413
    gPool2p0_pool0_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0416 : BasePool := (.leaf ⟨((-3213,
    -4590, 1734), (-4734, 2355, -2538), (1290, -2790, -4995)), 0, 3, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0417 : BasePool := (.leaf ⟨((-1341,
    1290, -5562), (-5610, 765, 1530), (1062, 5670, 1059)), 0, 3, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0418 : BasePool := (.node gPool2p0_pool0_part_0416
    gPool2p0_pool0_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0419 : BasePool := (.node gPool2p0_pool0_part_0415
    gPool2p0_pool0_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0420 : BasePool := (.leaf ⟨((1683, 5490, -1194), (306,
    1155,
    5742), (5610, -1710, 45)), 0, 3, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0421 : BasePool := (.leaf ⟨((-4131,
    -3570, -2142), (-3570, 1485, 4410), (-2142, 4410, -3219)), 0, 3, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0422 : BasePool := (.node gPool2p0_pool0_part_0420
    gPool2p0_pool0_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0423 : BasePool := (.leaf ⟨((-3069, -4758, 1530), (-3558,
    819,
    -4590), (3510, -3330, -3315)), 0, 4, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0424 : BasePool := (.leaf ⟨((-3069, -4758, -1530), (-3558,
    819, 4590), (-3510, 3330, -3315)), 0, 4, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0425 : BasePool := (.node gPool2p0_pool0_part_0423
    gPool2p0_pool0_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0426 : BasePool := (.node gPool2p0_pool0_part_0422
    gPool2p0_pool0_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0427 : BasePool := (.node gPool2p0_pool0_part_0419
    gPool2p0_pool0_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0428 : BasePool := (.leaf ⟨((-5043, 2574, -1530), (-990,
    1395,
    5610), (2826, 5082, -765)), 0, 4, 4,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0429 : BasePool := (.leaf ⟨((5043, 2826, -990), (1530,
    -765,
    5610), (2574, -5082, -1395)), 0, 4, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0430 : BasePool := (.node gPool2p0_pool0_part_0428
    gPool2p0_pool0_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0431 : BasePool := (.leaf ⟨((-1827, -5514, -810), (-2490,
    45,
    5310), (-4986, 1998, -2355)), 0, 4, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0432 : BasePool := (.leaf ⟨((-3987, -3834, 1950), (2250,
    -4125, -3510), (3666, -1638, 4275)), 0, 4, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0433 : BasePool := (.node gPool2p0_pool0_part_0431
    gPool2p0_pool0_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0434 : BasePool := (.node gPool2p0_pool0_part_0430
    gPool2p0_pool0_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0435 : BasePool := (.leaf ⟨((5325, -2250, 990), (-2394,
    -5283,
    870), (558, -1194, -5715)), 0, 4,
    15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0436 : BasePool := (.leaf ⟨((-5085, -978, 2754), (-2910,
    2205,
    -4590), (-270, -5346, -2397)), 0, 6, 1,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0437 : BasePool := (.node gPool2p0_pool0_part_0435
    gPool2p0_pool0_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0438 : BasePool := (.leaf ⟨((-1965, -2142, -5094), (-5310,
    -765, 2370), (-1530, 5406, -1683)), 0, 6,
    2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0439 : BasePool := (.leaf ⟨((-45, -2754, -5178), (-1710,
    -4947, 2646), (-5610, 1530, -765)), 0, 6, 3,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0440 : BasePool := (.node gPool2p0_pool0_part_0438
    gPool2p0_pool0_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0441 : BasePool := (.node gPool2p0_pool0_part_0437
    gPool2p0_pool0_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0442 : BasePool := (.node gPool2p0_pool0_part_0434
    gPool2p0_pool0_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0443 : BasePool := (.node gPool2p0_pool0_part_0427
    gPool2p0_pool0_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0444 : BasePool := (.node gPool2p0_pool0_part_0412
    gPool2p0_pool0_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0445 : BasePool := (.leaf ⟨((-4275, 102, 4014), (3990, 765,
    4230),
    (-450, 5814, -627)), 0, 6, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0446 : BasePool := (.leaf ⟨((-1965, -5310, 1530), (5490,
    -2061, -102), (630,
    1398, 5661)), 0, 6, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0447 : BasePool := (.node gPool2p0_pool0_part_0445
    gPool2p0_pool0_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0448 : BasePool := (.leaf ⟨((-765, -5814, 102), (4230,
    -627,
    -4014), (3990,
    -450, 4275)), 0, 6, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0449 : BasePool := (.leaf ⟨((-1965, 2790, -4770), (-4410,
    2259, 3138), (3330, 4638,
    1341)), 0, 6, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0450 : BasePool := (.node gPool2p0_pool0_part_0448
    gPool2p0_pool0_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0451 : BasePool := (.node gPool2p0_pool0_part_0447
    gPool2p0_pool0_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0452 : BasePool := (.leaf ⟨((-1965, -5166, -1962), (-4770,
    2637, -2166),
    (2790, 870, -5085)), 0, 6, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0453 : BasePool := (.leaf ⟨((4225, -740, 4000), (3740,
    2975,
    -3400), (-1600,
    5000, 2615)), 1, 0, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0454 : BasePool := (.node gPool2p0_pool0_part_0452
    gPool2p0_pool0_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0455 : BasePool := (.leaf ⟨((4865, 320, -3260), (3040,
    -2615,
    4280), (-1220,
    -5240, -2335)), 2, 0, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0456 : BasePool := (.leaf ⟨((-2215, -4540, 2980), (-3820,
    -985, -4340), (3860,
    -3580, -2585)), 2, 0, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0457 : BasePool := (.node gPool2p0_pool0_part_0455
    gPool2p0_pool0_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0458 : BasePool := (.node gPool2p0_pool0_part_0454
    gPool2p0_pool0_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0459 : BasePool := (.node gPool2p0_pool0_part_0451
    gPool2p0_pool0_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0460 : BasePool := (.leaf ⟨((-5705, -40, 1360), (40, 5855,
    340), (-1360, 340, -5695)), 3, 0, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0461 : BasePool := (.leaf ⟨((723, 270, 5814), (1314, -5715,
    102),
    (5670, 1290, -765)), 0, 2, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0462 : BasePool := (.node gPool2p0_pool0_part_0460
    gPool2p0_pool0_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0463 : BasePool := (.leaf ⟨((5283, -2250, 1194), (-2394,
    -5325, 558),
    (870, -990, -5715)), 0, 2, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0464 : BasePool := (.leaf ⟨((-5661, 1530, -102), (-810,
    -3315,
    -4770), (-1302,
    -4590, 3411)), 0, 3, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0465 : BasePool := (.node gPool2p0_pool0_part_0463
    gPool2p0_pool0_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0466 : BasePool := (.node gPool2p0_pool0_part_0462
    gPool2p0_pool0_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0467 : BasePool := (.leaf ⟨((4557, -3150, -1926), (-126,
    2925,
    -5082), (3690, 3990, 2205)), 0, 3, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0468 : BasePool := (.leaf ⟨((4707, -2370, 2574), (1074,
    5085,
    2718),
    (-3330, -1710, 4515)), 0, 3, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0469 : BasePool := (.node gPool2p0_pool0_part_0467
    gPool2p0_pool0_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0470 : BasePool := (.leaf ⟨((-5757, -450, 1026), (1026,
    -4275,
    3882),
    (450, 3990, 4275)), 0, 3, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0471 : BasePool := (.leaf ⟨((5229, 1290, -2322), (1290,
    -5715,
    -270), (-2322,
    -270, -5379)), 0, 3, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0472 : BasePool := (.node gPool2p0_pool0_part_0470
    gPool2p0_pool0_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0473 : BasePool := (.node gPool2p0_pool0_part_0469
    gPool2p0_pool0_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0474 : BasePool := (.node gPool2p0_pool0_part_0466
    gPool2p0_pool0_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0475 : BasePool := (.node gPool2p0_pool0_part_0459
    gPool2p0_pool0_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0476 : BasePool := (.leaf ⟨((4275, -2490, 3150),
    (2922, 5085, 54), (-2754, 1530, 4947)), 0, 3, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0477 : BasePool := (.leaf ⟨((675, 5490, 1950), (18, -1965,
    5526), (5826, -630, -243)), 0, 3, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0478 : BasePool := (.node gPool2p0_pool0_part_0476
    gPool2p0_pool0_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0479 : BasePool := (.leaf ⟨((5715, 990, -870), (558, -5325,
    -2394), (-1194, 2250, -5283)), 0, 3, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0480 : BasePool := (.leaf ⟨((-5661, 630, 1398), (-1530,
    -1965,
    -5310), (-102, -5490, 2061)), 0, 3, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0481 : BasePool := (.node gPool2p0_pool0_part_0479
    gPool2p0_pool0_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0482 : BasePool := (.node gPool2p0_pool0_part_0478
    gPool2p0_pool0_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0483 : BasePool := (.leaf ⟨((-5373, 1314, 1950),
    (-1710, 1155, -5490), (-1614, -5598, -675)), 0, 4, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0484 : BasePool := (.leaf ⟨((-333, -1206, -5730),
    (-2250, 5325, -990), (5406, 2142, -765)), 0, 4, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0485 : BasePool := (.node gPool2p0_pool0_part_0483
    gPool2p0_pool0_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0486 : BasePool := (.leaf ⟨((-5085, -870, -2790),
    (-2166, -2637, 4770), (-1962, 5166, 1965)), 0, 4, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0487 : BasePool := (.leaf ⟨((1485, 5670, 210), (-1386,
    573, -5670), (-5502, 1386, 1485)), 0, 4, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0488 : BasePool := (.node gPool2p0_pool0_part_0486
    gPool2p0_pool0_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0489 : BasePool := (.node gPool2p0_pool0_part_0485
    gPool2p0_pool0_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0490 : BasePool := (.node gPool2p0_pool0_part_0482
    gPool2p0_pool0_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0491 : BasePool := (.leaf ⟨((1155, 4410,
    3690), (1926, -3843, 3990), (5418, 426, -2205)), 0, 4, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0492 : BasePool := (.leaf ⟨((-2397, -2754,
    -4590), (270, -5085, 2910), (-5346, 978, 2205)), 0, 4, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0493 : BasePool := (.node gPool2p0_pool0_part_0491
    gPool2p0_pool0_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0494 : BasePool := (.leaf ⟨((2349, -1782,
    5070), (4518, 3651, -810), (-2910, 4230, 2835)), 0, 4, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0495 : BasePool := (.leaf ⟨((2835, 3978, 3246),
    (-810, -3315, 4770), (5070, -2754, -1053)), 0, 6, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0496 : BasePool := (.node gPool2p0_pool0_part_0494
    gPool2p0_pool0_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0497 : BasePool := (.node gPool2p0_pool0_part_0493
    gPool2p0_pool0_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0498 : BasePool := (.leaf ⟨((-675,
    1734, -5562), (-4650, 3213, 1566), (3510, 4590, 1005)), 0, 6, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0499 : BasePool := (.leaf ⟨((-5085, 1710,
    2370), (-270, 4461, -3798), (-2910, -3402, -3789)), 0, 6, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0500 : BasePool := (.node gPool2p0_pool0_part_0498
    gPool2p0_pool0_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0501 : BasePool := (.leaf ⟨((-5325,
    2394, 558), (2250, 5283, -1194), (-990, -870, -5715)), 0, 6, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0502 : BasePool := (.leaf ⟨((3645, -2922,
    3546), (1290, 4995, 2790), (-4410, -954, 3747)), 0, 6, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0503 : BasePool := (.node gPool2p0_pool0_part_0501
    gPool2p0_pool0_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0504 : BasePool := (.node gPool2p0_pool0_part_0500
    gPool2p0_pool0_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0505 : BasePool := (.node gPool2p0_pool0_part_0497
    gPool2p0_pool0_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0506 : BasePool := (.node gPool2p0_pool0_part_0490
    gPool2p0_pool0_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0507 : BasePool := (.node gPool2p0_pool0_part_0475
    gPool2p0_pool0_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0508 : BasePool := (.node gPool2p0_pool0_part_0444
    gPool2p0_pool0_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0509 : BasePool := (.node gPool2p0_pool0_part_0381
    gPool2p0_pool0_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p0_pool0_part_0510 : BasePool := (.node gPool2p0_pool0_part_0254
    gPool2p0_pool0_part_0509)

/-- Generated certificate root. -/
noncomputable def pool0 : BasePool := gPool2p0_pool0_part_0510

theorem pool0_ok : poolValid 17 23 dirs17 dirs23 pool0 = true := by
  decide +kernel

end Sun273568.Quad.Geo2
