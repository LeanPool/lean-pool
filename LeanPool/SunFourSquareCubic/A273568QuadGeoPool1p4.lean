/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable1

/-! # Quad Geo Pool1p4 -/

@[expose] public section

namespace Sun273568.Quad.Geo1
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool4` for the quad geo pool1p4 case. -/
noncomputable abbrev gPool1p4_pool4_part_0000 : BasePool := (.leaf ⟨((-2995, -1288, -3584), (-3640,
    2309, 2212), (1120, 4060, -2395)), 2, 5, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0001 : BasePool := (.leaf ⟨((2405, 128, 4204), (1760,
    -4429,
    -872), (3820, 1960, -2245)), 2, 5, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0002 : BasePool := (.node gPool1p4_pool4_part_0000
    gPool1p4_pool4_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0003 : BasePool := (.leaf ⟨((-3355, -2560, 2380), (-1760,
    -1613, -4216), (3020, -3784, 187)), 2, 6, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0004 : BasePool := (.leaf ⟨((3805, -668, 2924), (2060,
    -2851,
    -3332), (2180, 3860, -1955)), 2, 6, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0005 : BasePool := (.node gPool1p4_pool4_part_0003
    gPool1p4_pool4_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0006 : BasePool := (.node gPool1p4_pool4_part_0002
    gPool1p4_pool4_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0007 : BasePool := (.leaf ⟨((1565, -3532, -2924),
    (-1220, -3299, 3332), (-4420, -340, -1955)), 2, 6, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0008 : BasePool := (.leaf ⟨((-1955, 340, -4420),
    (-3740, 2467, 1844), (2380, 4156, -733)), 2, 6, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0009 : BasePool := (.node gPool1p4_pool4_part_0007
    gPool1p4_pool4_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0010 : BasePool := (.leaf ⟨((-4315, -2180, 320),
    (1916, -3365, 2912), (-1088, 2720, 3859)), 3, 3, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0011 : BasePool := (.leaf ⟨((2531, -3980, -1108),
    (3908, 1885, 2156), (-1340, -2020, 4195)), 3, 3, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0012 : BasePool := (.node gPool1p4_pool4_part_0010
    gPool1p4_pool4_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0013 : BasePool := (.node gPool1p4_pool4_part_0009
    gPool1p4_pool4_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0014 : BasePool := (.node gPool1p4_pool4_part_0006
    gPool1p4_pool4_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0015 : BasePool := (.leaf ⟨((4805, -620, -40), (-404,
    -3355,
    3472), (-472, -3440, -3379)), 3, 3, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0016 : BasePool := (.leaf ⟨((2669,
    -2720, -2992), (992, -3035, 3644), (-3920, -2620, -1115)), 3, 3, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0017 : BasePool := (.node gPool1p4_pool4_part_0015
    gPool1p4_pool4_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0018 : BasePool := (.leaf ⟨((-3131, 200, -3692), (1192,
    -4525,
    -1256), (-3500, -1720, 2875)), 3, 3, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0019 : BasePool := (.leaf ⟨((-2915, 2420, -3020), (-2788,
    1309, 3740), (2684, 3988, 605)), 3, 4, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0020 : BasePool := (.node gPool1p4_pool4_part_0018
    gPool1p4_pool4_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0021 : BasePool := (.node gPool1p4_pool4_part_0017
    gPool1p4_pool4_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0022 : BasePool := (.leaf ⟨((-2555, -1960, -3620), (-4088,
    1709, 1960), (484, 4088, -2555)), 3, 4, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0023 : BasePool := (.leaf ⟨((3805, -2740, -1220), (-508,
    -2531, 4100), (-2956, -3092, -2275)), 3, 4, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0024 : BasePool := (.node gPool1p4_pool4_part_0022
    gPool1p4_pool4_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0025 : BasePool := (.leaf ⟨((2851, -868, 3820), (-620,
    -4765,
    -620), (3868, -124, -2915)), 3, 4, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0026 : BasePool := (.leaf ⟨((2995, 2240, -3080), (-1120,
    -3227, -3436), (-3640, 2836, -1477)), 3, 5, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0027 : BasePool := (.node gPool1p4_pool4_part_0025
    gPool1p4_pool4_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0028 : BasePool := (.node gPool1p4_pool4_part_0024
    gPool1p4_pool4_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0029 : BasePool := (.node gPool1p4_pool4_part_0021
    gPool1p4_pool4_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0030 : BasePool := (.node gPool1p4_pool4_part_0014
    gPool1p4_pool4_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0031 : BasePool := (.leaf ⟨((-2395, -3584, -2212), (1120,
    -2995, 3640), (-4060, 1288,
    2309)), 3, 5, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0032 : BasePool := (.leaf ⟨((4205, -2048, -1264), (2240,
    4261,
    548), (880, -1060, 4645)),
    3, 5, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0033 : BasePool := (.node gPool1p4_pool4_part_0031
    gPool1p4_pool4_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0034 : BasePool := (.leaf ⟨((-355, 4060, -2620), (2740,
    2333,
    3244), (3980, -1244,
    -2467)), 3, 5, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0035 : BasePool := (.leaf ⟨((4795, 296, 628), (-520, 4435,
    1880), (-460, -1928, 4421)), 3,
    5, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0036 : BasePool := (.node gPool1p4_pool4_part_0034
    gPool1p4_pool4_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0037 : BasePool := (.node gPool1p4_pool4_part_0033
    gPool1p4_pool4_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0038 : BasePool := (.leaf ⟨((3475, -3376, -32), (3280,
    3365,
    1180), (-800, -868,
    4699)), 3, 6, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0039 : BasePool := (.leaf ⟨((-1715, 2144, -3992), (320,
    4315,
    2180), (4520, 508, -1669)),
    3, 6, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0040 : BasePool := (.node gPool1p4_pool4_part_0038
    gPool1p4_pool4_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0041 : BasePool := (.leaf ⟨((3995, -980, -2560), (-340,
    -4667,
    1256), (-2720, -856,
    -3917)), 3, 6, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0042 : BasePool := (.leaf ⟨((-3995, 2144, 1708), (2720,
    3475,
    2000), (-340, 2608, -4069)),
    3, 6, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0043 : BasePool := (.node gPool1p4_pool4_part_0041
    gPool1p4_pool4_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0044 : BasePool := (.node gPool1p4_pool4_part_0040
    gPool1p4_pool4_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0045 : BasePool := (.node gPool1p4_pool4_part_0037
    gPool1p4_pool4_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0046 : BasePool := (.leaf ⟨((3685, 1580, 2720), (-2516,
    3995,
    1088),
    (-1888, -2240, 3859)), 4, 3, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0047 : BasePool := (.leaf ⟨((-2555, 680, -4060), (4024,
    -595,
    -2632), (-868,
    -4760, -251)), 4, 3, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0048 : BasePool := (.node gPool1p4_pool4_part_0046
    gPool1p4_pool4_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0049 : BasePool := (.leaf ⟨((773, 1060, -4664), (-1060,
    4645,
    880), (4664,
    880, 973)), 4, 3, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0050 : BasePool := (.leaf ⟨((4067, 1660, 2044), (-980,
    4445,
    -1660), (-2444, 980,
    4067)), 4, 3, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0051 : BasePool := (.node gPool1p4_pool4_part_0049
    gPool1p4_pool4_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0052 : BasePool := (.node gPool1p4_pool4_part_0048
    gPool1p4_pool4_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0053 : BasePool := (.leaf ⟨((3763, -1384, 2720), (-2984,
    -763,
    3740),
    (-640, -4580, -1445)), 4, 4, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0054 : BasePool := (.leaf ⟨((4627, 464, -1360), (1136,
    1627,
    4420), (880,
    -4540, 1445)), 4, 4, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0055 : BasePool := (.node gPool1p4_pool4_part_0053
    gPool1p4_pool4_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0056 : BasePool := (.leaf ⟨((-749, -2368, 4160), (4160,
    -2405,
    -620), (2368,
    3476, 2405)), 4, 4, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0057 : BasePool := (.leaf ⟨((-2021, -172, 4400), (-3500,
    -2875, -1720), (2672, -3896,
    1075)), 4, 4, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0058 : BasePool := (.node gPool1p4_pool4_part_0056
    gPool1p4_pool4_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0059 : BasePool := (.node gPool1p4_pool4_part_0055
    gPool1p4_pool4_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0060 : BasePool := (.node gPool1p4_pool4_part_0052
    gPool1p4_pool4_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0061 : BasePool := (.node gPool1p4_pool4_part_0045
    gPool1p4_pool4_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0062 : BasePool := (.node gPool1p4_pool4_part_0030
    gPool1p4_pool4_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0063 : BasePool := (.leaf ⟨((4645, 1376, 68),
    (-320, 845, 4760), (1340, -4568, 901)), 4, 5, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0064 : BasePool := (.leaf ⟨((2405, -2000, 3700), (3440,
    -1517, -3056), (2420, 4144, 667)), 4, 5, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0065 : BasePool := (.node gPool1p4_pool4_part_0063
    gPool1p4_pool4_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0066 : BasePool := (.leaf ⟨((-2395, 1120, 4060), (1120,
    -4333, 1856), (4060, 1856, 1883)), 4, 5, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0067 : BasePool := (.leaf ⟨((2405, -620, -4160), (1300,
    4667,
    56), (4000, -1144, 2483)), 4, 5, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0068 : BasePool := (.node gPool1p4_pool4_part_0066
    gPool1p4_pool4_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0069 : BasePool := (.node gPool1p4_pool4_part_0065
    gPool1p4_pool4_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0070 : BasePool := (.leaf ⟨((-3155, -1768, 3224),
    (-3640, 901, -3068), (520, -4420, -1915)), 4, 6, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0071 : BasePool := (.leaf ⟨((-2555, 3740, -1720), (-2980,
    -3077, -2264), (-2840, -136, 3923)), 4, 6, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0072 : BasePool := (.node gPool1p4_pool4_part_0070
    gPool1p4_pool4_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0073 : BasePool := (.leaf ⟨((-1925, 1412, -4216),
    (4100, 2341, -1088), (1720, -4000, -2125)), 4, 6, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0074 : BasePool := (.leaf ⟨((-2555, 4088, -484), (1960,
    1709, 4088), (3620, 1960, -2555)), 4, 6, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0075 : BasePool := (.node gPool1p4_pool4_part_0073
    gPool1p4_pool4_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0076 : BasePool := (.node gPool1p4_pool4_part_0072
    gPool1p4_pool4_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0077 : BasePool := (.node gPool1p4_pool4_part_0069
    gPool1p4_pool4_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0078 : BasePool := (.leaf ⟨((2875, -3832,
    -724), (2200, 851, 4232), (-3220, -2840, 2245)), 4, 6, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0079 : BasePool := (.leaf ⟨((1885, -4396, -772),
    (-4420, -1955, 340), (-620, 572, -4771)), 4, 6, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0080 : BasePool := (.node gPool1p4_pool4_part_0078
    gPool1p4_pool4_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0081 : BasePool := (.leaf ⟨((2125, -2944, -3208),
    (2720, 3685, -1580), (3400, -1108, 3269)), 4, 6, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0082 : BasePool := (.leaf ⟨((-2565, 2280, -3420), (2280,
    -2565, -3420), (-3420, -3420, 285)), 0, 0, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0083 : BasePool := (.node gPool1p4_pool4_part_0081
    gPool1p4_pool4_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0084 : BasePool := (.node gPool1p4_pool4_part_0080
    gPool1p4_pool4_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0085 : BasePool := (.leaf ⟨((4275, 2280, 0),
    (2280, -4275, 0), (0, 0, -4845)), 0, 0, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0086 : BasePool := (.leaf ⟨((285, -3420, -3420), (-3420,
    -2565,
    2280), (-3420, 2280, -2565)), 0, 0, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0087 : BasePool := (.node gPool1p4_pool4_part_0085
    gPool1p4_pool4_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0088 : BasePool := (.leaf ⟨((-3825, -2550, 1530), (-1530,
    3825, 2550), (-2550, 1530, -3825)), 0, 0, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0089 : BasePool := (.leaf ⟨((-255, 1530, -4590), (1530,
    -4335,
    -1530), (-4590, -1530, -255)), 0, 0, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0090 : BasePool := (.node gPool1p4_pool4_part_0088
    gPool1p4_pool4_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0091 : BasePool := (.node gPool1p4_pool4_part_0087
    gPool1p4_pool4_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0092 : BasePool := (.node gPool1p4_pool4_part_0084
    gPool1p4_pool4_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0093 : BasePool := (.node gPool1p4_pool4_part_0077
    gPool1p4_pool4_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0094 : BasePool := (.leaf ⟨((-3825,
    2550, -1530), (1530, 3825, 2550), (2550, 1530, -3825)), 0, 0, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0095 : BasePool := (.leaf ⟨((4275, 0,
    -2280), (0, -4845, 0), (-2280, 0, -4275)), 0, 0, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0096 : BasePool := (.node gPool1p4_pool4_part_0094
    gPool1p4_pool4_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0097 : BasePool := (.leaf ⟨((1615, 4522, 646),
    (-3230, 1615, -3230), (-3230, 646, 3553)), 1, 5, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0098 : BasePool := (.leaf ⟨((-2945, 3610, -1330), (-2090,
    -95, 4370), (3230, 3230, 1615)), 2, 0, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0099 : BasePool := (.node gPool1p4_pool4_part_0097
    gPool1p4_pool4_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0100 : BasePool := (.node gPool1p4_pool4_part_0096
    gPool1p4_pool4_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0101 : BasePool := (.leaf ⟨((95, 4370, -2090),
    (-3230, 1615, 3230), (3610, 1330, 2945)), 2, 0, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0102 : BasePool := (.leaf ⟨((3519, -2142, -2550), (1530,
    4335, -1530), (2958, 306, 3825)), 0, 4, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0103 : BasePool := (.node gPool1p4_pool4_part_0101
    gPool1p4_pool4_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0104 : BasePool := (.leaf ⟨((95, 950, 4750), (-950, -4655,
    950), (4750, -950, 95)), 2, 0, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0105 : BasePool := (.leaf ⟨((95, -950, 4750), (950, -4655,
    -950), (4750,
    950, 95)), 4, 0, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0106 : BasePool := (.node gPool1p4_pool4_part_0104
    gPool1p4_pool4_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0107 : BasePool := (.node gPool1p4_pool4_part_0103
    gPool1p4_pool4_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0108 : BasePool := (.node gPool1p4_pool4_part_0100
    gPool1p4_pool4_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0109 : BasePool := (.leaf ⟨((-1955, -3740, -2380), (-4420,
    1445,
    1360), (-340, 2720, -3995)), 2, 0, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0110 : BasePool := (.leaf ⟨((1197, 4104, 2280), (-2280,
    2565,
    -3420),
    (-4104, -228, 2565)), 0, 4, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0111 : BasePool := (.node gPool1p4_pool4_part_0109
    gPool1p4_pool4_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0112 : BasePool := (.leaf ⟨((1955, -4420, -340), (3740,
    1445,
    2720),
    (-2380, -1360, 3995)), 1, 0, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0113 : BasePool := (.leaf ⟨((2565, -3420, 2280), (3876,
    2907,
    0), (-1368,
    1824, 4275)), 0, 4, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0114 : BasePool := (.node gPool1p4_pool4_part_0112
    gPool1p4_pool4_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0115 : BasePool := (.node gPool1p4_pool4_part_0111
    gPool1p4_pool4_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0116 : BasePool := (.leaf ⟨((-3363, 684, 3420), (3420,
    -285,
    3420),
    (684, 4788, -285)), 0, 4, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0117 : BasePool := (.leaf ⟨((-285, -684, 4788), (-3420,
    -3363,
    -684), (3420,
    -3420, -285)), 0, 5, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0118 : BasePool := (.node gPool1p4_pool4_part_0116
    gPool1p4_pool4_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0119 : BasePool := (.leaf ⟨((2655, -3150, 2550), (4050,
    2175,
    -1530), (-150,
    2970, 3825)), 0, 0, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0120 : BasePool := (.leaf ⟨((-3105, -2070, 3090), (810,
    -4305,
    -2070), (3630, -810,
    3105)), 0, 0, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0121 : BasePool := (.node gPool1p4_pool4_part_0119
    gPool1p4_pool4_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0122 : BasePool := (.node gPool1p4_pool4_part_0118
    gPool1p4_pool4_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0123 : BasePool := (.node gPool1p4_pool4_part_0115
    gPool1p4_pool4_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0124 : BasePool := (.node gPool1p4_pool4_part_0108
    gPool1p4_pool4_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0125 : BasePool := (.node gPool1p4_pool4_part_0093
    gPool1p4_pool4_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0126 : BasePool := (.node gPool1p4_pool4_part_0062
    gPool1p4_pool4_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0127 : BasePool := (.leaf ⟨((4465, -1330,
    -1330), (1330, 4655, -190), (1330, -190, 4655)), 4, 0, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0128 : BasePool := (.leaf ⟨((2565, -4104, -228),
    (2280, 1197, 4104), (-3420, -2280, 2565)), 0, 6, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0129 : BasePool := (.node gPool1p4_pool4_part_0127
    gPool1p4_pool4_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0130 : BasePool := (.leaf ⟨((-3825, 1530, 2550),
    (2754, 255, 3978), (1122, 4590, -1071)), 0, 3, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0131 : BasePool := (.leaf ⟨((2145, -4230, -990), (2790,
    495, 3930), (-3330, -2310, 2655)), 0, 0, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0132 : BasePool := (.node gPool1p4_pool4_part_0130
    gPool1p4_pool4_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0133 : BasePool := (.node gPool1p4_pool4_part_0129
    gPool1p4_pool4_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0134 : BasePool := (.leaf ⟨((-1615, 4522, -646),
    (1330, 1121, 4522), (4370, 1330, -1615)), 3, 6, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0135 : BasePool := (.leaf ⟨((-95, 4370, 2090), (-950,
    2033, -4294), (-4750, -494, 817)), 4, 6, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0136 : BasePool := (.node gPool1p4_pool4_part_0134
    gPool1p4_pool4_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0137 : BasePool := (.leaf ⟨((1197, -4104, -2280), (2280,
    2565, -3420), (4104, -228, 2565)), 0, 1, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0138 : BasePool := (.leaf ⟨((-495, 4770, -690), (-4590,
    -255,
    1530), (1470, 810, 4545)), 0, 0, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0139 : BasePool := (.node gPool1p4_pool4_part_0137
    gPool1p4_pool4_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0140 : BasePool := (.node gPool1p4_pool4_part_0136
    gPool1p4_pool4_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0141 : BasePool := (.node gPool1p4_pool4_part_0133
    gPool1p4_pool4_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0142 : BasePool := (.leaf ⟨((495, -2310, -4230),
    (3930, 2655, -990), (2790, -3330, 2145)), 0, 0, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0143 : BasePool := (.leaf ⟨((-4655, 646, 1178), (-1330,
    -1615, -4370), (-190, -4522, 1729)), 2, 5, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0144 : BasePool := (.node gPool1p4_pool4_part_0142
    gPool1p4_pool4_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0145 : BasePool := (.leaf ⟨((-95, -3610, -3230),
    (-4750, 703, -646), (950, 3154, -3553)), 3, 5, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0146 : BasePool := (.leaf ⟨((2831, -2242, 3230), (3610,
    -95, -3230), (1558, 4294, 1615)), 1, 1, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0147 : BasePool := (.node gPool1p4_pool4_part_0145
    gPool1p4_pool4_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0148 : BasePool := (.node gPool1p4_pool4_part_0144
    gPool1p4_pool4_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0149 : BasePool := (.leaf ⟨((-4465, -266, 1862),
    (-1330, -2945, -3610), (1330, -3838, 2641)), 3, 5, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0150 : BasePool := (.leaf ⟨((-95, -4294, -2242),
    (-3230, -1615, 3230), (-3610, 1558, -2831)), 4, 5, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0151 : BasePool := (.node gPool1p4_pool4_part_0149
    gPool1p4_pool4_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0152 : BasePool := (.leaf ⟨((-221, 4828, 340),
    (1972, -221, 4420), (4420, 340, -1955)), 1, 4, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0153 : BasePool := (.leaf ⟨((4403, -1904, 680), (1360,
    3995, 2380), (-1496, -1972, 4165)), 3, 4, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0154 : BasePool := (.node gPool1p4_pool4_part_0152
    gPool1p4_pool4_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0155 : BasePool := (.node gPool1p4_pool4_part_0151
    gPool1p4_pool4_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0156 : BasePool := (.node gPool1p4_pool4_part_0148
    gPool1p4_pool4_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0157 : BasePool := (.node gPool1p4_pool4_part_0141
    gPool1p4_pool4_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0158 : BasePool := (.leaf ⟨((-2915, 2420, 3020), (-3820,
    -2405, -1760), (620, -3440, 3355)), 4, 0, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0159 : BasePool := (.leaf ⟨((-4545, 690, 1530), (1530,
    3519,
    2958), (-690, 3258, -3519)), 0, 6, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0160 : BasePool := (.node gPool1p4_pool4_part_0158
    gPool1p4_pool4_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0161 : BasePool := (.leaf ⟨((2907, -1824, -3420), (0, 4275,
    -2280), (3876, 1368, 2565)), 0, 1, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0162 : BasePool := (.leaf ⟨((-3825,
    -306, 2958), (1530, -4335, 1530), (2550, 2142, 3519)), 0, 6, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0163 : BasePool := (.node gPool1p4_pool4_part_0161
    gPool1p4_pool4_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0164 : BasePool := (.node gPool1p4_pool4_part_0160
    gPool1p4_pool4_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0165 : BasePool := (.leaf ⟨((1215, -2970, 3630), (2970,
    -2415,
    -2970), (3630, 2970, 1215)), 0, 0, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0166 : BasePool := (.leaf ⟨((-187, 884, 4760), (-2380,
    -4165,
    680), (4216, -2312, 595)), 1, 1, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0167 : BasePool := (.node gPool1p4_pool4_part_0165
    gPool1p4_pool4_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0168 : BasePool := (.leaf ⟨((-901, -4760, 68), (-3400, 595,
    -3400), (3332, -680, -3451)), 3, 3, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0169 : BasePool := (.leaf ⟨((1075,
    4720, 200), (4400, -1075, 1720), (1720, -200, -4525)), 2, 0, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0170 : BasePool := (.node gPool1p4_pool4_part_0168
    gPool1p4_pool4_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0171 : BasePool := (.node gPool1p4_pool4_part_0167
    gPool1p4_pool4_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0172 : BasePool := (.node gPool1p4_pool4_part_0164
    gPool1p4_pool4_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0173 : BasePool := (.leaf ⟨((-205, -80, -4840), (-3280,
    3565,
    80), (3560, 3280, -205)), 3, 0, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0174 : BasePool := (.leaf ⟨((-595, 3400, 3400), (-1400,
    3155,
    -3400), (-4600, -1400, 595)), 4, 0, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0175 : BasePool := (.node gPool1p4_pool4_part_0173
    gPool1p4_pool4_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0176 : BasePool := (.leaf ⟨((805, 4580, -1360), (-4220, 35,
    -2380), (-2240, 1580, 3995)), 4, 0, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0177 : BasePool := (.leaf ⟨((35,
    3820, 2980), (-3220, 2245, -2840), (-3620, -1960, 2555)), 4, 0, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0178 : BasePool := (.node gPool1p4_pool4_part_0176
    gPool1p4_pool4_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0179 : BasePool := (.node gPool1p4_pool4_part_0175
    gPool1p4_pool4_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0180 : BasePool := (.leaf ⟨((-805, 4480, 1660), (4720, 485,
    980), (740, 1780, -4445)), 4, 0, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0181 : BasePool := (.leaf ⟨((4305,
    -1170, -1890), (-198, -4305, 2214), (-2214, -1890, -3873)), 0, 3, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0182 : BasePool := (.node gPool1p4_pool4_part_0180
    gPool1p4_pool4_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0183 : BasePool := (.leaf ⟨((-4575, -450, -1530), (-954,
    4497,
    1530), (1278, 1746, -4335)), 0, 4, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0184 : BasePool := (.leaf ⟨((-927, 4686, 810), (-2970,
    -1215,
    3630), (3714, 198, 3105)), 0, 4, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0185 : BasePool := (.node gPool1p4_pool4_part_0183
    gPool1p4_pool4_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0186 : BasePool := (.node gPool1p4_pool4_part_0182
    gPool1p4_pool4_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0187 : BasePool := (.node gPool1p4_pool4_part_0179
    gPool1p4_pool4_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0188 : BasePool := (.node gPool1p4_pool4_part_0172
    gPool1p4_pool4_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0189 : BasePool := (.node gPool1p4_pool4_part_0157
    gPool1p4_pool4_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0190 : BasePool := (.leaf ⟨((3825, -1902, 2286), (-1530,
    1935,
    4170), (-2550, -4014, 927)),
    0, 6, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0191 : BasePool := (.leaf ⟨((-1955, 3740, -2380), (4420,
    1445,
    -1360), (-340, -2720, -3995)), 4, 0,
    0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0192 : BasePool := (.node gPool1p4_pool4_part_0190
    gPool1p4_pool4_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0193 : BasePool := (.leaf ⟨((-1377, -4386, -1530), (714,
    1377,
    -4590), (4590, -1530, 255)), 0, 1,
    0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0194 : BasePool := (.leaf ⟨((-2385, 1530, 3930), (-630,
    4335,
    -2070), (-4170, -1530, -1935)), 0, 0, 2,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0195 : BasePool := (.node gPool1p4_pool4_part_0193
    gPool1p4_pool4_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0196 : BasePool := (.node gPool1p4_pool4_part_0192
    gPool1p4_pool4_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0197 : BasePool := (.leaf ⟨((-3825, 1530, -2550), (-2970,
    -2175, 3150), (-150, 4050, 2655)),
    0, 0, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0198 : BasePool := (.leaf ⟨((3825, -2970, -150), (1530,
    2175,
    -4050), (2550, 3150, 2655)), 0, 0,
    18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0199 : BasePool := (.node gPool1p4_pool4_part_0197
    gPool1p4_pool4_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0200 : BasePool := (.leaf ⟨((255, -3510, -3330), (1530,
    -3105,
    3390), (-4590, -1230, 945)), 0, 0,
    18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0201 : BasePool := (.leaf ⟨((-4165, 2312, -884), (680,
    -595,
    -4760), (-2380, -4216, 187)), 2, 5, 0,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0202 : BasePool := (.node gPool1p4_pool4_part_0200
    gPool1p4_pool4_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0203 : BasePool := (.node gPool1p4_pool4_part_0199
    gPool1p4_pool4_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0204 : BasePool := (.node gPool1p4_pool4_part_0196
    gPool1p4_pool4_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0205 : BasePool := (.leaf ⟨((-1445, 3740, 2720), (-3740,
    731,
    -2992), (-2720, -2992,
    2669)), 4, 5, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0206 : BasePool := (.leaf ⟨((-4445, -980, 1660), (1780,
    -485,
    4480), (-740, 4720, 805)), 1,
    0, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0207 : BasePool := (.node gPool1p4_pool4_part_0205
    gPool1p4_pool4_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0208 : BasePool := (.leaf ⟨((4315, -320, -2180), (-880,
    -4645,
    -1060), (-2020, 1340, -4195)),
    1, 0, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0209 : BasePool := (.leaf ⟨((4195, -2380, -460), (-2420,
    -4165, -520), (-140, 680, -4795)), 4, 0,
    2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0210 : BasePool := (.node gPool1p4_pool4_part_0208
    gPool1p4_pool4_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0211 : BasePool := (.node gPool1p4_pool4_part_0207
    gPool1p4_pool4_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0212 : BasePool := (.leaf ⟨((-5, -220, -4840), (-220,
    -4835,
    220), (-4840, 220, -5)), 4,
    0, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0213 : BasePool := (.leaf ⟨((955, -3880, -2740), (-4280,
    -1915, 1220), (-2060, 2180, -3805)), 4, 0,
    10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0214 : BasePool := (.node gPool1p4_pool4_part_0212
    gPool1p4_pool4_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0215 : BasePool := (.leaf ⟨((1285, -1180, 4520), (4580,
    -605,
    -1460), (920, 4660, 955)), 4, 0,
    11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0216 : BasePool := (.leaf ⟨((4497, 1746, 450), (1530,
    -4335,
    1530), (954, -1278, -4575)), 0, 1, 16,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0217 : BasePool := (.node gPool1p4_pool4_part_0215
    gPool1p4_pool4_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0218 : BasePool := (.node gPool1p4_pool4_part_0214
    gPool1p4_pool4_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0219 : BasePool := (.node gPool1p4_pool4_part_0211
    gPool1p4_pool4_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0220 : BasePool := (.node gPool1p4_pool4_part_0204
    gPool1p4_pool4_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0221 : BasePool := (.leaf ⟨((-879, 4590, -1278), (3510,
    -255,
    -3330), (-3222,
    -1530, -3279)), 0, 3, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0222 : BasePool := (.leaf ⟨((3969, 810, 2658), (-1470,
    4545,
    810), (-2358, -1470,
    3969)), 0, 3, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0223 : BasePool := (.node gPool1p4_pool4_part_0221
    gPool1p4_pool4_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0224 : BasePool := (.leaf ⟨((-1377, -2790, -3714), (-4386,
    -495, 1998), (-1530,
    3930, -2385)), 0, 3, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0225 : BasePool := (.leaf ⟨((1935, 4170, -1530), (4014,
    -927,
    2550), (1902, -2286,
    -3825)), 0, 4, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0226 : BasePool := (.node gPool1p4_pool4_part_0224
    gPool1p4_pool4_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0227 : BasePool := (.node gPool1p4_pool4_part_0223
    gPool1p4_pool4_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0228 : BasePool := (.leaf ⟨((-1377, -714, -4590), (4590,
    -945,
    -1230),
    (-714, -4698, 945)), 0, 4, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0229 : BasePool := (.leaf ⟨((-1215, -1122, 4554), (2970,
    -3825, -150), (3630,
    2754, 1647)), 0, 5, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0230 : BasePool := (.node gPool1p4_pool4_part_0228
    gPool1p4_pool4_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0231 : BasePool := (.leaf ⟨((-495, -1470, 4590), (4230,
    2079,
    1122), (-2310,
    4122, 1071)), 0, 5, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0232 : BasePool := (.leaf ⟨((2385, -1998, -3714), (3930,
    -495,
    2790), (-1530, -4386,
    1377)), 0, 5, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0233 : BasePool := (.node gPool1p4_pool4_part_0231
    gPool1p4_pool4_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0234 : BasePool := (.node gPool1p4_pool4_part_0230
    gPool1p4_pool4_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0235 : BasePool := (.node gPool1p4_pool4_part_0227
    gPool1p4_pool4_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0236 : BasePool := (.leaf ⟨((-3105, 3714, -198), (810, 927,
    4686),
    (3630, 2970, -1215)), 0, 5, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0237 : BasePool := (.leaf ⟨((3105, 3090, -2070), (-1530,
    3519,
    2958), (3390,
    -1242, 3231)), 0, 6, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0238 : BasePool := (.node gPool1p4_pool4_part_0236
    gPool1p4_pool4_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0239 : BasePool := (.leaf ⟨((-4305, 1170, 1890), (2070,
    609,
    4338), (810,
    4662, -1041)), 0, 6, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0240 : BasePool := (.leaf ⟨((-2971, 2672, -2740), (3280,
    3565,
    -80), (1972, -1904,
    -3995)), 1, 1, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0241 : BasePool := (.node gPool1p4_pool4_part_0239
    gPool1p4_pool4_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0242 : BasePool := (.node gPool1p4_pool4_part_0238
    gPool1p4_pool4_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0243 : BasePool := (.leaf ⟨((3101, -868, 3620), (-3500,
    925,
    3220), (-1268,
    -4676, -35)), 1, 4, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0244 : BasePool := (.leaf ⟨((-4643, 724, 1180), (-476,
    3043,
    -3740), (-1300, -3700,
    -2845)), 1, 4, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0245 : BasePool := (.node gPool1p4_pool4_part_0243
    gPool1p4_pool4_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0246 : BasePool := (.leaf ⟨((667, 4144, -2420), (3056,
    1517,
    3440), (3700, -2000,
    -2405)), 1, 4, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0247 : BasePool := (.leaf ⟨((2845, -2180, -3260), (3700,
    157,
    3124), (-1300, -4324,
    1757)), 1, 6, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0248 : BasePool := (.node gPool1p4_pool4_part_0246
    gPool1p4_pool4_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0249 : BasePool := (.node gPool1p4_pool4_part_0245
    gPool1p4_pool4_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0250 : BasePool := (.node gPool1p4_pool4_part_0242
    gPool1p4_pool4_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0251 : BasePool := (.node gPool1p4_pool4_part_0235
    gPool1p4_pool4_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0252 : BasePool := (.node gPool1p4_pool4_part_0220
    gPool1p4_pool4_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0253 : BasePool := (.node gPool1p4_pool4_part_0189
    gPool1p4_pool4_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0254 : BasePool := (.node gPool1p4_pool4_part_0126
    gPool1p4_pool4_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0255 : BasePool := (.leaf ⟨((955,
    -4520, 1460), (-3176, -1715, -3232), (3532, -320, -3301)), 2, 3, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0256 : BasePool := (.leaf ⟨((-1075,
    -1720, -4400), (3896, -2875, 172), (-2672, -3500, 2021)), 2, 3, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0257 : BasePool := (.node gPool1p4_pool4_part_0255
    gPool1p4_pool4_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0258 : BasePool := (.leaf ⟨((901,
    1340, -4568), (-68, -4645, -1376), (-4760, 320, -845)), 3, 3, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0259 : BasePool := (.leaf ⟨((3397, -1396,
    3160), (-2996, -3397, 1720), (1720, -3160, -3245)), 3, 4, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0260 : BasePool := (.node gPool1p4_pool4_part_0258
    gPool1p4_pool4_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0261 : BasePool := (.node gPool1p4_pool4_part_0257
    gPool1p4_pool4_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0262 : BasePool := (.leaf ⟨((-595, -2840, -3880), (-2312,
    -3259, 2740), (-4216, 2188, -955)), 3, 4, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0263 : BasePool := (.leaf ⟨((-1285, -3656, -2908), (-920,
    3155, -3560), (4580, -392, -1531)), 3, 5, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0264 : BasePool := (.node gPool1p4_pool4_part_0262
    gPool1p4_pool4_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0265 : BasePool := (.leaf ⟨((5, 2728, 4004), (4840, 179,
    -128), (-220, 4000, -2725)), 3, 5, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0266 : BasePool := (.leaf ⟨((-955, -1460, 4520), (2060,
    4027,
    1736), (-4280, 2264, -173)), 3, 5, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0267 : BasePool := (.node gPool1p4_pool4_part_0265
    gPool1p4_pool4_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0268 : BasePool := (.node gPool1p4_pool4_part_0264
    gPool1p4_pool4_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0269 : BasePool := (.node gPool1p4_pool4_part_0261
    gPool1p4_pool4_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0270 : BasePool := (.leaf ⟨((-2075, 2132, -3824), (-2900,
    2501, 2968), (3280, 3560, 205)), 3, 5,
    10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0271 : BasePool := (.leaf ⟨((205, 3560, 3280), (2840,
    -2747,
    2804), (3920, 1804, -2203)), 3, 5, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0272 : BasePool := (.node gPool1p4_pool4_part_0270
    gPool1p4_pool4_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0273 : BasePool := (.leaf ⟨((-3485, 476, -3332), (980,
    -4445,
    -1660), (-3220, -1868, 3101)), 3, 5, 16,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0274 : BasePool := (.leaf ⟨((635, -2408, -4156), (4280,
    -1619,
    1592), (-2180, -3880, 1915)), 3, 6, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0275 : BasePool := (.node gPool1p4_pool4_part_0273
    gPool1p4_pool4_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0276 : BasePool := (.node gPool1p4_pool4_part_0272
    gPool1p4_pool4_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0277 : BasePool := (.leaf ⟨((485, -980, 4720), (-4652,
    -1339,
    200), (1264, -4552, -1075)), 4, 4, 6,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0278 : BasePool := (.leaf ⟨((-4573, 1564, 340), (-436,
    -227,
    -4820), (-1540, -4580, 355)), 4, 4, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0279 : BasePool := (.node gPool1p4_pool4_part_0277
    gPool1p4_pool4_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0280 : BasePool := (.leaf ⟨((-1955, -1780, -4060), (4420,
    -1123, -1636), (-340, -4364, 2077)), 4, 6, 18,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0281 : BasePool := (.leaf ⟨((1615, 3230, 3230), (646,
    -3553,
    3230), (4522, -646, -1615)), 4, 4, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0282 : BasePool := (.node gPool1p4_pool4_part_0280
    gPool1p4_pool4_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0283 : BasePool := (.node gPool1p4_pool4_part_0279
    gPool1p4_pool4_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0284 : BasePool := (.node gPool1p4_pool4_part_0276
    gPool1p4_pool4_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0285 : BasePool := (.node gPool1p4_pool4_part_0269
    gPool1p4_pool4_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0286 : BasePool := (.leaf ⟨((-4335, -1530, -1530), (-1530,
    -255, 4590), (-1530, 4590,
    -255)), 0, 0, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0287 : BasePool := (.leaf ⟨((-2565, -2280, -3420), (-2280,
    -2565, 3420), (-3420, 3420,
    285)), 0, 0, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0288 : BasePool := (.node gPool1p4_pool4_part_0286
    gPool1p4_pool4_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0289 : BasePool := (.leaf ⟨((4845, 0, 0), (0, 741, -4788),
    (0,
    4788, 741)), 0, 6,
    18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0290 : BasePool := (.leaf ⟨((4335, 2142, -306), (-1530,
    3519,
    2958), (1530, -2550, 3825)), 0, 6, 0,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0291 : BasePool := (.node gPool1p4_pool4_part_0289
    gPool1p4_pool4_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0292 : BasePool := (.node gPool1p4_pool4_part_0288
    gPool1p4_pool4_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0293 : BasePool := (.leaf ⟨((1445, 1360, -4420), (2720,
    -3995,
    -340), (-3740, -2380,
    -1955)), 3, 0, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0294 : BasePool := (.leaf ⟨((4655, -190, -1330), (-190,
    4655,
    -1330), (1330, 1330, 4465)),
    1, 0, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0295 : BasePool := (.node gPool1p4_pool4_part_0293
    gPool1p4_pool4_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0296 : BasePool := (.leaf ⟨((95, -4750, 950), (-4750, 95,
    950), (-950, -950, -4655)), 1, 0,
    11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0297 : BasePool := (.leaf ⟨((-2945, -1330, 3610), (3230,
    1615,
    3230), (-2090, 4370, -95)), 3, 0, 12,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0298 : BasePool := (.node gPool1p4_pool4_part_0296
    gPool1p4_pool4_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0299 : BasePool := (.node gPool1p4_pool4_part_0295
    gPool1p4_pool4_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0300 : BasePool := (.node gPool1p4_pool4_part_0292
    gPool1p4_pool4_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0301 : BasePool := (.leaf ⟨((2145, 2790, 3330), (-4230,
    495,
    2310), (990, -3930,
    2655)), 0, 0, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0302 : BasePool := (.leaf ⟨((-1955, -3332, 2924), (2380,
    -3485, -2380), (3740, 476, 3043)),
    2, 5, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0303 : BasePool := (.node gPool1p4_pool4_part_0301
    gPool1p4_pool4_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0304 : BasePool := (.leaf ⟨((-945, -1230, 4590), (3390,
    3105,
    1530), (-3330, 3510, 255)), 0,
    0, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0305 : BasePool := (.leaf ⟨((-2415, -2970, -2970), (2970,
    1215, -3630), (2970, -3630, 1215)), 0, 0, 5,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0306 : BasePool := (.node gPool1p4_pool4_part_0304
    gPool1p4_pool4_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0307 : BasePool := (.node gPool1p4_pool4_part_0303
    gPool1p4_pool4_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0308 : BasePool := (.leaf ⟨((2945, 3686, -1102), (3230,
    -1615,
    3230), (2090, -2698, -3439)),
    1, 5, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0309 : BasePool := (.leaf ⟨((-703, -3610, 3154), (-4750,
    95,
    -950), (646, -3230, -3553)), 2, 3, 12,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0310 : BasePool := (.node gPool1p4_pool4_part_0308
    gPool1p4_pool4_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0311 : BasePool := (.leaf ⟨((4435, 1880, 520), (920, -3155,
    3560), (1720, -3160, -3245)), 3, 0, 5,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0312 : BasePool := (.leaf ⟨((1215, -3630, -2970), (-3630,
    1215, -2970), (2970, 2970, -2415)), 0, 0, 12,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0313 : BasePool := (.node gPool1p4_pool4_part_0311
    gPool1p4_pool4_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0314 : BasePool := (.node gPool1p4_pool4_part_0310
    gPool1p4_pool4_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0315 : BasePool := (.node gPool1p4_pool4_part_0307
    gPool1p4_pool4_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0316 : BasePool := (.node gPool1p4_pool4_part_0300
    gPool1p4_pool4_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0317 : BasePool := (.node gPool1p4_pool4_part_0285
    gPool1p4_pool4_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0318 : BasePool := (.leaf ⟨((1955, -340, 4420), (4420,
    -221,
    -1972),
    (340, 4828, 221)), 2, 6, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0319 : BasePool := (.leaf ⟨((-4835, 220, -220), (220, -5,
    -4840), (-220, -4840,
    -5)), 2, 0, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0320 : BasePool := (.node gPool1p4_pool4_part_0318
    gPool1p4_pool4_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0321 : BasePool := (.leaf ⟨((-3475, -2000, -2720), (-3280,
    1075, 3400), (-800, 4280,
    -2125)), 4, 0, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0322 : BasePool := (.leaf ⟨((-205, 880, -4760), (3920,
    -2765,
    -680), (-2840, -3880,
    -595)), 4, 0, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0323 : BasePool := (.node gPool1p4_pool4_part_0321
    gPool1p4_pool4_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0324 : BasePool := (.node gPool1p4_pool4_part_0320
    gPool1p4_pool4_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0325 : BasePool := (.leaf ⟨((2385, -3006, -2958), (3930,
    2817,
    306), (1530,
    -2550, 3825)), 0, 5, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0326 : BasePool := (.leaf ⟨((2385, -1134, -4062), (-4170,
    63,
    -2466), (630, 4710,
    -945)), 0, 5, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0327 : BasePool := (.node gPool1p4_pool4_part_0325
    gPool1p4_pool4_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0328 : BasePool := (.leaf ⟨((3995, 1360, 2380), (-1360,
    -2669,
    3808), (2380,
    -3808, -1819)), 4, 5, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0329 : BasePool := (.leaf ⟨((-4205, 880, 2240), (-880,
    3635,
    -3080), (-2240, -3080,
    -2995)), 2, 0, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0330 : BasePool := (.node gPool1p4_pool4_part_0328
    gPool1p4_pool4_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0331 : BasePool := (.node gPool1p4_pool4_part_0327
    gPool1p4_pool4_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0332 : BasePool := (.node gPool1p4_pool4_part_0324
    gPool1p4_pool4_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0333 : BasePool := (.leaf ⟨((3245, 3560, 520), (3160,
    -3155,
    1880),
    (1720, -920, -4435)), 2, 0, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0334 : BasePool := (.leaf ⟨((3995, 1360, -2380), (2240,
    805,
    4220), (1580,
    -4580, 35)), 3, 0, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0335 : BasePool := (.node gPool1p4_pool4_part_0333
    gPool1p4_pool4_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0336 : BasePool := (.leaf ⟨((-485, 80, 4820), (2720, -3995,
    340), (3980, 2740,
    355)), 4, 0, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0337 : BasePool := (.leaf ⟨((4113, 2550, -234), (2466,
    -3825,
    1662), (690, -1530, -4545)),
    0, 3, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0338 : BasePool := (.node gPool1p4_pool4_part_0336
    gPool1p4_pool4_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0339 : BasePool := (.node gPool1p4_pool4_part_0335
    gPool1p4_pool4_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0340 : BasePool := (.leaf ⟨((609, 1170, -4662), (2070,
    -4305,
    -810), (-4338, -1890,
    -1041)), 0, 3, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0341 : BasePool := (.leaf ⟨((945, -3738, -2934), (-3330,
    -2655, 2310), (-3390, 1566,
    -3087)), 0, 5, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0342 : BasePool := (.node gPool1p4_pool4_part_0340
    gPool1p4_pool4_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0343 : BasePool := (.leaf ⟨((4335, -2142, 306), (630, 1905,
    4410), (-2070, -3906,
    1983)), 0, 6, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0344 : BasePool := (.leaf ⟨((-3685, 1580, 2720), (-1108,
    3269,
    -3400), (-2944, -3208,
    -2125)), 1, 4, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0345 : BasePool := (.node gPool1p4_pool4_part_0343
    gPool1p4_pool4_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0346 : BasePool := (.node gPool1p4_pool4_part_0342
    gPool1p4_pool4_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0347 : BasePool := (.node gPool1p4_pool4_part_0339
    gPool1p4_pool4_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0348 : BasePool := (.node gPool1p4_pool4_part_0332
    gPool1p4_pool4_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0349 : BasePool := (.leaf ⟨((-2915, -2684, 2788), (-3020,
    -605, -3740), (2420, -3988, -1309)), 1, 5, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0350 : BasePool := (.leaf ⟨((-3155, 2296, 2872), (-1880,
    2245,
    -3860), (-3160, -3628, -571)), 1, 6, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0351 : BasePool := (.node gPool1p4_pool4_part_0349
    gPool1p4_pool4_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0352 : BasePool := (.leaf ⟨((-485, -2720, 3980), (3904,
    2125, 1928), (-2828, 3400, 1979)), 2, 3, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0353 : BasePool := (.leaf ⟨((-2395, -4060, 1120), (-4060,
    1883,
    -1856), (1120, -1856, -4333)), 2, 5, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0354 : BasePool := (.node gPool1p4_pool4_part_0352
    gPool1p4_pool4_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0355 : BasePool := (.node gPool1p4_pool4_part_0351
    gPool1p4_pool4_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0356 : BasePool := (.leaf ⟨((4525, -1256, -1192),
    (1720, 2875, 3500), (-200, -3692, 3131)), 2, 6, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0357 : BasePool := (.leaf ⟨((2467, 1844, -3740), (4156,
    -733, 2380), (340, -4420, -1955)), 3, 4, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0358 : BasePool := (.node gPool1p4_pool4_part_0356
    gPool1p4_pool4_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0359 : BasePool := (.leaf ⟨((2915, 124, -3868), (-620,
    -4765, -620), (-3820, 868, -2851)), 3, 5, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0360 : BasePool := (.leaf ⟨((-2915, -3820, 620), (-964,
    -35,
    -4748), (3748, -2980, -739)), 4, 3, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0361 : BasePool := (.node gPool1p4_pool4_part_0359
    gPool1p4_pool4_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0362 : BasePool := (.node gPool1p4_pool4_part_0358
    gPool1p4_pool4_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0363 : BasePool := (.node gPool1p4_pool4_part_0355
    gPool1p4_pool4_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0364 : BasePool := (.leaf ⟨((205, 2840,
    3920), (3560, -2747, 1804), (3280, 2804, -2203)), 4, 5, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0365 : BasePool := (.leaf ⟨((1075, -2224,
    -4168), (-3280, 2725, -2300), (3400, 3332, -901)), 4, 6, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0366 : BasePool := (.node gPool1p4_pool4_part_0364
    gPool1p4_pool4_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0367 : BasePool := (.leaf ⟨((-255,
    -1530, -4590), (-1530, -4335, 1530), (-4590, 1530, -255)), 0, 0, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0368 : BasePool := (.leaf ⟨((-2565, 2280,
    3420), (2280, -2565, 3420), (3420, 3420, 285)), 0, 0, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0369 : BasePool := (.node gPool1p4_pool4_part_0367
    gPool1p4_pool4_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0370 : BasePool := (.node gPool1p4_pool4_part_0366
    gPool1p4_pool4_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0371 : BasePool := (.leaf ⟨((285,
    3420, 3420), (3420, -2565, 2280), (3420, 2280, -2565)), 0, 0, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0372 : BasePool := (.leaf ⟨((3485, -2380,
    -2380), (2380, 4165, -680), (2380, -680, 4165)), 1, 0, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0373 : BasePool := (.node gPool1p4_pool4_part_0371
    gPool1p4_pool4_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0374 : BasePool := (.leaf ⟨((4845, 0, 0),
    (0, 4389, -2052), (0, 2052, 4389)), 0, 6, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0375 : BasePool := (.leaf ⟨((741, 0, 4788), (0, 4845, 0),
    (-4788, 0, 741)), 0, 2, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0376 : BasePool := (.node gPool1p4_pool4_part_0374
    gPool1p4_pool4_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0377 : BasePool := (.node gPool1p4_pool4_part_0373
    gPool1p4_pool4_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0378 : BasePool := (.node gPool1p4_pool4_part_0370
    gPool1p4_pool4_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0379 : BasePool := (.node gPool1p4_pool4_part_0363
    gPool1p4_pool4_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0380 : BasePool := (.node gPool1p4_pool4_part_0348
    gPool1p4_pool4_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0381 : BasePool := (.node gPool1p4_pool4_part_0317
    gPool1p4_pool4_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0382 : BasePool := (.leaf ⟨((2907,
    -3420, 1824), (3876, 2565, -1368), (0, 2280, 4275)), 0, 3, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0383 : BasePool := (.leaf ⟨((-1377, 4590,
    714), (-1530, 255, -4590), (-4386, -1530, 1377)), 0, 2, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0384 : BasePool := (.node gPool1p4_pool4_part_0382
    gPool1p4_pool4_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0385 : BasePool := (.leaf ⟨((-4335, 1530,
    -1530), (306, 3825, 2958), (2142, 2550, -3519)), 0, 2, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0386 : BasePool := (.leaf ⟨((2565, 4104, -228),
    (-2280, 1197, -4104), (-3420, 2280, 2565)), 0, 5, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0387 : BasePool := (.node gPool1p4_pool4_part_0385
    gPool1p4_pool4_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0388 : BasePool := (.node gPool1p4_pool4_part_0384
    gPool1p4_pool4_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0389 : BasePool := (.leaf ⟨((1615,
    -4370, 1330), (-3230, -95, 3610), (-3230, -2090, -2945)), 1, 0, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0390 : BasePool := (.leaf ⟨((4335, -1530,
    1530), (2142, 3519, -2550), (-306, 2958, 3825)), 0, 4, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0391 : BasePool := (.node gPool1p4_pool4_part_0389
    gPool1p4_pool4_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0392 : BasePool := (.leaf ⟨((-1377, 4386,
    1530), (-714, 1377, -4590), (-4590, -1530, 255)), 0, 4, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0393 : BasePool := (.leaf ⟨((-4275, 2280, 0),
    (1368, 2565, -3876), (-1824, -3420, -2907)), 0, 2, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0394 : BasePool := (.node gPool1p4_pool4_part_0392
    gPool1p4_pool4_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0395 : BasePool := (.node gPool1p4_pool4_part_0391
    gPool1p4_pool4_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0396 : BasePool := (.node gPool1p4_pool4_part_0388
    gPool1p4_pool4_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0397 : BasePool := (.leaf ⟨((2655, 4050, 150), (3150,
    -2175,
    2970), (2550, -1530, -3825)), 0, 0, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0398 : BasePool := (.leaf ⟨((2907, 1824, 3420), (0, 4275,
    -2280), (-3876, 1368, 2565)), 0, 4, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0399 : BasePool := (.node gPool1p4_pool4_part_0397
    gPool1p4_pool4_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0400 : BasePool := (.leaf ⟨((255, 3330, 3510), (-4590,
    -945,
    1230), (1530, -3390, 3105)), 0, 0, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0401 : BasePool := (.leaf ⟨((3825,
    -1530, -2550), (1530, 4575, -450), (2550, -450, 4095)), 0, 0, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0402 : BasePool := (.node gPool1p4_pool4_part_0400
    gPool1p4_pool4_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0403 : BasePool := (.node gPool1p4_pool4_part_0399
    gPool1p4_pool4_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0404 : BasePool := (.leaf ⟨((95, 4750, -950), (-2090, -817,
    -4294), (-4370, 494, 2033)), 4, 6, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0405 : BasePool := (.leaf ⟨((3995,
    -2380, -1360), (-2380, -1819, -3808), (1360, 3808, -2669)), 1, 6, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0406 : BasePool := (.node gPool1p4_pool4_part_0404
    gPool1p4_pool4_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0407 : BasePool := (.leaf ⟨((-2669, -2992, 2720), (2992,
    731,
    3740), (-2720, 3740, 1445)), 4, 1, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0408 : BasePool := (.leaf ⟨((1819,
    -3808, -2380), (-3808, -2669, 1360), (-2380, 1360, -3995)), 4, 1, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0409 : BasePool := (.node gPool1p4_pool4_part_0407
    gPool1p4_pool4_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0410 : BasePool := (.node gPool1p4_pool4_part_0406
    gPool1p4_pool4_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0411 : BasePool := (.node gPool1p4_pool4_part_0403
    gPool1p4_pool4_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0412 : BasePool := (.node gPool1p4_pool4_part_0396
    gPool1p4_pool4_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0413 : BasePool := (.leaf ⟨((-495, -690, -4770), (1470,
    4545,
    -810), (4590, -1530, -255)), 0, 0, 8,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0414 : BasePool := (.leaf ⟨((4305, -1170, 1890), (1890,
    4095,
    -1770), (-1170, 2310, 4095)), 0, 0, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0415 : BasePool := (.node gPool1p4_pool4_part_0413
    gPool1p4_pool4_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0416 : BasePool := (.leaf ⟨((-703, 4750, 646), (3610, 95,
    3230), (3154, 950, -3553)), 4, 2, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0417 : BasePool := (.leaf ⟨((817, 2090, -4294), (-4750,
    -95,
    -950), (-494, 4370, 2033)), 4, 2, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0418 : BasePool := (.node gPool1p4_pool4_part_0416
    gPool1p4_pool4_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0419 : BasePool := (.node gPool1p4_pool4_part_0415
    gPool1p4_pool4_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0420 : BasePool := (.leaf ⟨((-4165, 2380, 680), (1972,
    3995,
    -1904), (-1496, -1360, -4403)), 3, 2, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0421 : BasePool := (.leaf ⟨((1445, 1360, 4420), (-4624,
    493,
    1360), (-68, -4624, 1445)), 4, 1, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0422 : BasePool := (.node gPool1p4_pool4_part_0420
    gPool1p4_pool4_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0423 : BasePool := (.leaf ⟨((-2175, -1530, -4050), (-2970,
    3825, 150), (3150, 2550, -2655)), 0, 0, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0424 : BasePool := (.leaf ⟨((-1615, 1330, 4370), (-4522,
    -1121, -1330), (646, -4522, 1615)), 3, 1, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0425 : BasePool := (.node gPool1p4_pool4_part_0423
    gPool1p4_pool4_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0426 : BasePool := (.node gPool1p4_pool4_part_0422
    gPool1p4_pool4_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0427 : BasePool := (.node gPool1p4_pool4_part_0419
    gPool1p4_pool4_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0428 : BasePool := (.leaf ⟨((-3043, 3740, 476), (-2924,
    -1955,
    -3332), (-2380, -2380, 3485)), 1, 2,
    0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0429 : BasePool := (.leaf ⟨((-2363, 340, -4216), (-2516,
    -3995, 1088), (-3400, 2720, 2125)), 2, 3, 0,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0430 : BasePool := (.node gPool1p4_pool4_part_0428
    gPool1p4_pool4_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0431 : BasePool := (.leaf ⟨((3995, 340, -2720), (-340,
    -4709,
    -1088), (-2720, 1088, -3859)), 4, 6,
    0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0432 : BasePool := (.leaf ⟨((-2125, -2720, -3400), (4352,
    -1445, -1564), (-136, -3740, 3077)), 3, 2, 0,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0433 : BasePool := (.node gPool1p4_pool4_part_0431
    gPool1p4_pool4_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0434 : BasePool := (.node gPool1p4_pool4_part_0430
    gPool1p4_pool4_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0435 : BasePool := (.leaf ⟨((-3485, 3332, -476), (2380,
    1955,
    -3740), (-2380, -2924, -3043)),
    3, 6, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0436 : BasePool := (.leaf ⟨((-2175, -2970, -3150), (1530,
    -3825, 2550), (-4050, 150, 2655)), 0, 0,
    7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0437 : BasePool := (.node gPool1p4_pool4_part_0435
    gPool1p4_pool4_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0438 : BasePool := (.leaf ⟨((495, 4770, 690), (-4590, 255,
    1530), (1470, -810, 4545)), 0, 0, 8,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0439 : BasePool := (.leaf ⟨((817, -4294, -2090), (-494,
    2033,
    -4370), (4750, 950, -95)), 3, 1, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0440 : BasePool := (.node gPool1p4_pool4_part_0438
    gPool1p4_pool4_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0441 : BasePool := (.node gPool1p4_pool4_part_0437
    gPool1p4_pool4_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0442 : BasePool := (.node gPool1p4_pool4_part_0434
    gPool1p4_pool4_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0443 : BasePool := (.node gPool1p4_pool4_part_0427
    gPool1p4_pool4_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0444 : BasePool := (.node gPool1p4_pool4_part_0412
    gPool1p4_pool4_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0445 : BasePool := (.leaf ⟨((1121, 1330, 4522), (4522,
    -1615,
    -646), (1330,
    4370, -1615)), 4, 3, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0446 : BasePool := (.leaf ⟨((-2915, -2420, -3020), (3820,
    -2405, -1760), (-620,
    -3440, 3355)), 1, 0, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0447 : BasePool := (.node gPool1p4_pool4_part_0445
    gPool1p4_pool4_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0448 : BasePool := (.leaf ⟨((3485, 2380, -2380), (-980,
    3995,
    2560), (3220,
    -1360, 3355)), 3, 0, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0449 : BasePool := (.leaf ⟨((-3825, 1530, -2550), (1902,
    -1935, -4014), (-2286,
    -4170, 927)), 0, 2, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0450 : BasePool := (.node gPool1p4_pool4_part_0448
    gPool1p4_pool4_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0451 : BasePool := (.node gPool1p4_pool4_part_0447
    gPool1p4_pool4_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0452 : BasePool := (.leaf ⟨((-2655, 3150, -2550), (2310,
    3681,
    2142), (3330, -42, -3519)), 0, 6, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0453 : BasePool := (.leaf ⟨((-945, 1230, -4590), (-3390,
    3105,
    1530),
    (3330, 3510, 255)), 0, 0, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0454 : BasePool := (.node gPool1p4_pool4_part_0452
    gPool1p4_pool4_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0455 : BasePool := (.leaf ⟨((-1615, 3230, 3230), (1558,
    -2831,
    3610),
    (4294, 2242, -95)), 1, 1, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0456 : BasePool := (.leaf ⟨((-595, -3400, -3400), (1400,
    3155,
    -3400), (4600,
    -1400, 595)), 1, 0, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0457 : BasePool := (.node gPool1p4_pool4_part_0455
    gPool1p4_pool4_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0458 : BasePool := (.node gPool1p4_pool4_part_0454
    gPool1p4_pool4_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0459 : BasePool := (.node gPool1p4_pool4_part_0451
    gPool1p4_pool4_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0460 : BasePool := (.leaf ⟨((-4835, 220, 220), (220, -5,
    4840), (220, 4840, -5)), 1, 0, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0461 : BasePool := (.leaf ⟨((1715, -4480, -680), (320, 845,
    -4760), (4520,
    1640, 595)), 2, 0, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0462 : BasePool := (.node gPool1p4_pool4_part_0460
    gPool1p4_pool4_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0463 : BasePool := (.leaf ⟨((-3995, 2740, 80), (-340, -355,
    -4820), (-2720,
    -3980, 485)), 2, 0, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0464 : BasePool := (.leaf ⟨((1715, 4480, 680), (-320, 845,
    -4760), (-4520, 1640,
    595)), 3, 0, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0465 : BasePool := (.node gPool1p4_pool4_part_0463
    gPool1p4_pool4_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0466 : BasePool := (.node gPool1p4_pool4_part_0462
    gPool1p4_pool4_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0467 : BasePool := (.leaf ⟨((4165, -2380, -680), (2420,
    4195,
    140), (520,
    -460, 4795)), 3, 0, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0468 : BasePool := (.leaf ⟨((-4645, -1220, -640), (-220,
    -1565, 4580), (-1360, 4420,
    1445)), 3, 0, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0469 : BasePool := (.node gPool1p4_pool4_part_0467
    gPool1p4_pool4_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0470 : BasePool := (.leaf ⟨((2875, -1720, -3500), (-2200,
    2875, -3220), (3220,
    3500, 925)), 3, 0, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0471 : BasePool := (.leaf ⟨((-2875, 2200, 3220), (1720,
    -2875,
    3500), (3500, 3220,
    925)), 4, 0, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0472 : BasePool := (.node gPool1p4_pool4_part_0470
    gPool1p4_pool4_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0473 : BasePool := (.node gPool1p4_pool4_part_0469
    gPool1p4_pool4_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0474 : BasePool := (.node gPool1p4_pool4_part_0466
    gPool1p4_pool4_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0475 : BasePool := (.node gPool1p4_pool4_part_0459
    gPool1p4_pool4_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0476 : BasePool := (.leaf ⟨((1955, 4420, 340), (-4420,
    1915,
    520), (340, -520, 4805)), 4, 0, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0477 : BasePool := (.leaf ⟨((4497, -954, -1530), (-450,
    -4575,
    1530),
    (-1746, -1278, -4335)), 0, 1, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0478 : BasePool := (.node gPool1p4_pool4_part_0476
    gPool1p4_pool4_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0479 : BasePool := (.leaf ⟨((-1551, -18, -4590), (4518,
    849,
    -1530), (810, -4770, -255)), 0, 1, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0480 : BasePool := (.leaf ⟨((-927, -4686, -810), (2970,
    -1215,
    3630),
    (-3714, 198, 3105)), 0, 1, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0481 : BasePool := (.node gPool1p4_pool4_part_0479
    gPool1p4_pool4_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0482 : BasePool := (.node gPool1p4_pool4_part_0478
    gPool1p4_pool4_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0483 : BasePool := (.leaf ⟨((-1377, -4386, 1530), (-1530,
    1935, 4170), (-4386, 702, -1935)), 0, 1, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0484 : BasePool := (.leaf ⟨((1473, -4050, 2214), (-486,
    2175,
    4302), (-4590, -1530, 255)), 0, 2, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0485 : BasePool := (.node gPool1p4_pool4_part_0483
    gPool1p4_pool4_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0486 : BasePool := (.leaf ⟨((3633, 3150, 594), (1206,
    -2175,
    4158), (2970, -2970, -2415)), 0, 2, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0487 : BasePool := (.leaf ⟨((207, 3090, -3726), (2826,
    -3105,
    -2418),
    (-3930, -2070, -1935)), 0, 3, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0488 : BasePool := (.node gPool1p4_pool4_part_0486
    gPool1p4_pool4_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0489 : BasePool := (.node gPool1p4_pool4_part_0485
    gPool1p4_pool4_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0490 : BasePool := (.node gPool1p4_pool4_part_0482
    gPool1p4_pool4_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0491 : BasePool := (.leaf ⟨((4239, 810, -2202),
    (1230, 3105, 3510), (1998, -3630, 2511)), 0, 3, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0492 : BasePool := (.leaf ⟨((-3279, 3330, -1278), (-1530,
    255, 4590), (3222, 3510, 879)), 0, 3, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0493 : BasePool := (.node gPool1p4_pool4_part_0491
    gPool1p4_pool4_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0494 : BasePool := (.leaf ⟨((-3105, 3390, 1530), (3546,
    2097, 2550), (1122, 2754, -3825)), 0, 4, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0495 : BasePool := (.leaf ⟨((3825, 306, -2958), (-150,
    4833,
    306), (2970, -150, 3825)), 0, 6, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0496 : BasePool := (.node gPool1p4_pool4_part_0494
    gPool1p4_pool4_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0497 : BasePool := (.node gPool1p4_pool4_part_0493
    gPool1p4_pool4_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0498 : BasePool := (.leaf ⟨((-1905, 3906, 2142), (-4410,
    -1983, -306), (630, -2070, 4335)), 0, 6, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0499 : BasePool := (.leaf ⟨((-495, 4818, 126), (4230, 495,
    -2310), (-2310, -126, -4257)), 0, 6, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0500 : BasePool := (.node gPool1p4_pool4_part_0498
    gPool1p4_pool4_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0501 : BasePool := (.leaf ⟨((3105, -1794, -3258), (3510,
    2817, 1794), (1230, -3510, 3105)), 0, 6, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0502 : BasePool := (.leaf ⟨((4095, -2310, -1170), (-450,
    1521,
    -4578), (2550, 3978, 1071)), 0, 6, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0503 : BasePool := (.node gPool1p4_pool4_part_0501
    gPool1p4_pool4_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0504 : BasePool := (.node gPool1p4_pool4_part_0500
    gPool1p4_pool4_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0505 : BasePool := (.node gPool1p4_pool4_part_0497
    gPool1p4_pool4_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0506 : BasePool := (.node gPool1p4_pool4_part_0490
    gPool1p4_pool4_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0507 : BasePool := (.node gPool1p4_pool4_part_0475
    gPool1p4_pool4_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0508 : BasePool := (.node gPool1p4_pool4_part_0444
    gPool1p4_pool4_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0509 : BasePool := (.node gPool1p4_pool4_part_0381
    gPool1p4_pool4_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p4_pool4_part_0510 : BasePool := (.node gPool1p4_pool4_part_0254
    gPool1p4_pool4_part_0509)

/-- Generated certificate root. -/
noncomputable def pool4 : BasePool := gPool1p4_pool4_part_0510

theorem pool4_ok : poolValid 17 19 dirs17 dirs19 pool4 = true := by
  decide +kernel

end Sun273568.Quad.Geo1
