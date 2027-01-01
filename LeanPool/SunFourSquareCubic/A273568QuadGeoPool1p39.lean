/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable1

/-! # Quad Geo Pool1p39 -/

@[expose] public section

namespace Sun273568.Quad.Geo1
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool39` for the quad geo pool1p39 case. -/
noncomputable abbrev gPool1p39_pool39_part_0000 : BasePool := (.leaf ⟨((-4259, -2300, -212), (2188,
    -3875, -1916), (740, -1780, 4445)), 1, 2, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0001 : BasePool := (.leaf ⟨((-4667, 1300, -56), (-620,
    -2405,
    -4160), (-1144, -4000, 2483)), 1, 2, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0002 : BasePool := (.node gPool1p39_pool39_part_0000
    gPool1p39_pool39_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0003 : BasePool := (.leaf ⟨((-4027, 1460, 2264), (-2060,
    955, -4280), (-1736, -4520, -173)), 1, 2, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0004 : BasePool := (.leaf ⟨((3365, -3280, -1180), (3376,
    3475,
    -32), (868, -800, 4699)), 1, 2, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0005 : BasePool := (.node gPool1p39_pool39_part_0003
    gPool1p39_pool39_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0006 : BasePool := (.node gPool1p39_pool39_part_0002
    gPool1p39_pool39_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0007 : BasePool := (.leaf ⟨((2467, -3980, -1244), (-2620,
    -355, -4060), (3244, 2740, -2333)), 1, 2, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0008 : BasePool := (.leaf ⟨((1157, -520, 4676), (3560,
    3245,
    -520), (-3076, 3560, 1157)), 1, 2, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0009 : BasePool := (.node gPool1p39_pool39_part_0007
    gPool1p39_pool39_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0010 : BasePool := (.leaf ⟨((-4435, -1720, 920), (1816,
    -4475,
    388), (712, 700, 4741)), 1, 2, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0011 : BasePool := (.leaf ⟨((1925, -1720, 4100), (4216,
    2125, -1088),
    (-1412, 4000, 2341)), 1, 3, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0012 : BasePool := (.node gPool1p39_pool39_part_0010
    gPool1p39_pool39_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0013 : BasePool := (.node gPool1p39_pool39_part_0009
    gPool1p39_pool39_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0014 : BasePool := (.node gPool1p39_pool39_part_0006
    gPool1p39_pool39_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0015 : BasePool := (.leaf ⟨((-2075, 3280, -2900),
    (-976, -3475, -3232), (-4268, -800, 2149)), 1, 3, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0016 : BasePool := (.leaf ⟨((-1445, -2720, -3740),
    (-3104, 3475, -1328), (3428, 2000, -2779)), 1, 3, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0017 : BasePool := (.node gPool1p39_pool39_part_0015
    gPool1p39_pool39_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0018 : BasePool := (.leaf ⟨((-157, 2180,
    -4324), (-3700, -2845, -1300), (-3124, 3260, 1757)), 1, 3, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0019 : BasePool := (.leaf ⟨((-2363, 2284,
    -3560), (-2516, -4037, -920), (-3400, 1400, 3155)), 1, 4, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0020 : BasePool := (.node gPool1p39_pool39_part_0018
    gPool1p39_pool39_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0021 : BasePool := (.node gPool1p39_pool39_part_0017
    gPool1p39_pool39_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0022 : BasePool := (.leaf ⟨((-4573, -1036, 1220), (-1564,
    3677, -2740), (-340, -2980, -3805)), 1, 4, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0023 : BasePool := (.leaf ⟨((1925, -4312, -1084), (-1400,
    -1709, 4312), (-4220, -1400, -1925)), 1, 6, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0024 : BasePool := (.node gPool1p39_pool39_part_0022
    gPool1p39_pool39_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0025 : BasePool := (.leaf ⟨((355, -3980, 2740), (2620,
    2467,
    3244), (-4060, 1244, 2333)), 1, 6, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0026 : BasePool := (.leaf ⟨((2149, 2380, 3632), (1868,
    -4165, 1624), (3920, 680, -2765)), 2, 2, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0027 : BasePool := (.node gPool1p39_pool39_part_0025
    gPool1p39_pool39_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0028 : BasePool := (.node gPool1p39_pool39_part_0024
    gPool1p39_pool39_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0029 : BasePool := (.node gPool1p39_pool39_part_0021
    gPool1p39_pool39_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0030 : BasePool := (.node gPool1p39_pool39_part_0014
    gPool1p39_pool39_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0031 : BasePool := (.leaf ⟨((-4091, 1180, 2312), (2012,
    -1285, 4216), (1640, 4520, 595)), 2,
    2, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0032 : BasePool := (.leaf ⟨((173, 4520, -1736), (-4280,
    955,
    2060), (2264, 1460, 4027)), 2, 2, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0033 : BasePool := (.node gPool1p39_pool39_part_0031
    gPool1p39_pool39_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0034 : BasePool := (.leaf ⟨((-4525, -1720, -200), (-1256,
    2875, 3692), (-1192, 3500, -3131)), 2, 2, 11,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0035 : BasePool := (.leaf ⟨((-4069, 2000, 1708), (-2608,
    -3475, -2144), (340, -2720, 3995)), 2, 2, 11,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0036 : BasePool := (.node gPool1p39_pool39_part_0034
    gPool1p39_pool39_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0037 : BasePool := (.node gPool1p39_pool39_part_0033
    gPool1p39_pool39_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0038 : BasePool := (.leaf ⟨((-3917, -1880, 2144), (2840,
    -2245, 3220), (-256, 3860, 2917)),
    2, 2, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0039 : BasePool := (.leaf ⟨((3749, 80, -3068), (2032,
    3565,
    2576), (2300, -3280, 2725)), 2, 2, 15,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0040 : BasePool := (.node gPool1p39_pool39_part_0038
    gPool1p39_pool39_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0041 : BasePool := (.leaf ⟨((4667, -340, -1256), (980,
    3995,
    2560), (856, -2720, 3917)), 2, 3, 3,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0042 : BasePool := (.leaf ⟨((3475, -2720, 2000), (-2144,
    -3995, -1708), (2608, 340, -4069)), 2, 3, 3,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0043 : BasePool := (.node gPool1p39_pool39_part_0041
    gPool1p39_pool39_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0044 : BasePool := (.node gPool1p39_pool39_part_0040
    gPool1p39_pool39_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0045 : BasePool := (.node gPool1p39_pool39_part_0037
    gPool1p39_pool39_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0046 : BasePool := (.leaf ⟨((2075, -1780, 4000), (884,
    -4165, -2312), (4288, 1720,
    -1459)), 2, 3, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0047 : BasePool := (.leaf ⟨((4195, -2420, 140), (1796,
    2915,
    -3428), (1628, 3020, 3421)),
    2, 3, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0048 : BasePool := (.node gPool1p39_pool39_part_0046
    gPool1p39_pool39_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0049 : BasePool := (.leaf ⟨((493, 1360, -4624), (-4720,
    -805, -740), (-976, 4580, 1243)),
    2, 3, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0050 : BasePool := (.leaf ⟨((-1955, 1780, -4060), (-1564,
    3875, 2452), (4148, 2300, -989)), 2, 3,
    17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0051 : BasePool := (.node gPool1p39_pool39_part_0049
    gPool1p39_pool39_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0052 : BasePool := (.node gPool1p39_pool39_part_0048
    gPool1p39_pool39_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0053 : BasePool := (.leaf ⟨((805, 1360, 4580), (2032,
    -4301,
    920), (4324, 1768, -1285)),
    2, 4, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0054 : BasePool := (.leaf ⟨((2075, -4000, 1780), (-352,
    1811, 4480), (-4364, -2048, 485)), 2, 4, 5,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0055 : BasePool := (.node gPool1p39_pool39_part_0053
    gPool1p39_pool39_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0056 : BasePool := (.leaf ⟨((2221, 472, 4280), (-1400,
    -4475, 1220), (4072, -1796, -1915)), 2, 4, 5,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0057 : BasePool := (.leaf ⟨((-4435, -520, -1880), (-1768,
    -901, 4420), (-824, 4732, 635)), 2, 4, 5,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0058 : BasePool := (.node gPool1p39_pool39_part_0056
    gPool1p39_pool39_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0059 : BasePool := (.node gPool1p39_pool39_part_0055
    gPool1p39_pool39_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0060 : BasePool := (.node gPool1p39_pool39_part_0052
    gPool1p39_pool39_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0061 : BasePool := (.node gPool1p39_pool39_part_0045
    gPool1p39_pool39_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0062 : BasePool := (.node gPool1p39_pool39_part_0030
    gPool1p39_pool39_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0063 : BasePool := (.leaf ⟨((3101, -868, -3620), (-3500,
    925,
    -3220), (1268, 4676, -35)), 2, 4, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0064 : BasePool := (.leaf ⟨((-4421, -872, -1780), (200,
    -4525, 1720),
    (-1972, 1496, 4165)), 2, 4, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0065 : BasePool := (.node gPool1p39_pool39_part_0063
    gPool1p39_pool39_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0066 : BasePool := (.leaf ⟨((-4499, -1568, -880), (-1760,
    3355, 3020),
    (-368, 3124, -3685)), 2, 4, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0067 : BasePool := (.leaf ⟨((-1307, 3376, -3220), (4624,
    493, -1360), (-620,
    -3440, -3355)), 2, 4, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0068 : BasePool := (.node gPool1p39_pool39_part_0066
    gPool1p39_pool39_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0069 : BasePool := (.node gPool1p39_pool39_part_0065
    gPool1p39_pool39_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0070 : BasePool := (.leaf ⟨((221, -4828, 340), (-3820,
    35,
    2980),
    (-2972, -404, -3805)), 2, 4, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0071 : BasePool := (.leaf ⟨((-3155, -3224, -1768), (520,
    1915, -4420),
    (3640, -3068, -901)), 2, 6, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0072 : BasePool := (.node gPool1p39_pool39_part_0070
    gPool1p39_pool39_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0073 : BasePool := (.leaf ⟨((-2875, -1768, -3476),
    (-2200,
    4301,
    -368), (3220, 1360, -3355)), 2, 6, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0074 : BasePool := (.leaf ⟨((4645, 220, -1360), (-220,
    -4603, -1496),
    (-1360, 1496, -4403)), 2, 6, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0075 : BasePool := (.node gPool1p39_pool39_part_0073
    gPool1p39_pool39_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0076 : BasePool := (.node gPool1p39_pool39_part_0072
    gPool1p39_pool39_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0077 : BasePool := (.node gPool1p39_pool39_part_0069
    gPool1p39_pool39_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0078 : BasePool := (.leaf ⟨((485, -2956, 3808),
    (3980, 2405, 1360), (-2720, 2992, 2669)), 2, 6, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0079 : BasePool := (.leaf ⟨((-3875, 2188, 1916), (-2300,
    -4259, 212), (1780, -740, 4445)), 2, 6, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0080 : BasePool := (.node gPool1p39_pool39_part_0078
    gPool1p39_pool39_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0081 : BasePool := (.leaf ⟨((2405, 1760, 3820), (-4000,
    -403, 2704), (1300, -4496, 1253)), 2, 6, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0082 : BasePool := (.leaf ⟨((-605, 4804, -172), (-1580,
    -35,
    4580), (4540, 628, 1571)), 2, 6, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0083 : BasePool := (.node gPool1p39_pool39_part_0081
    gPool1p39_pool39_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0084 : BasePool := (.node gPool1p39_pool39_part_0080
    gPool1p39_pool39_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0085 : BasePool := (.leaf ⟨((595, 4024, -2632), (-680,
    -2555, -4060), (-4760, 868, 251)), 2, 6, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0086 : BasePool := (.leaf ⟨((1819, -3808, 2380), (-4480,
    -1715,
    680), (308, -2456, -4165)), 3, 1, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0087 : BasePool := (.node gPool1p39_pool39_part_0085
    gPool1p39_pool39_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0088 : BasePool := (.leaf ⟨((-3685, -1580, 2720), (1108,
    3269,
    3400), (-2944, 3208, -2125)), 3, 1, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0089 : BasePool := (.leaf ⟨((-2797, 3904, -640), (3904,
    2597, -1220),
    (-640, -1220, -4645)), 3, 1, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0090 : BasePool := (.node gPool1p39_pool39_part_0088
    gPool1p39_pool39_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0091 : BasePool := (.node gPool1p39_pool39_part_0087
    gPool1p39_pool39_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0092 : BasePool := (.node gPool1p39_pool39_part_0084
    gPool1p39_pool39_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0093 : BasePool := (.node gPool1p39_pool39_part_0077
    gPool1p39_pool39_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0094 : BasePool := (.leaf ⟨((-805, 1660,
    -4480), (-3332, -3451, -680), (-3424, 2968, 1715)), 3, 1, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0095 : BasePool := (.leaf ⟨((4301, 1768,
    -1360), (2200, -2875, 3220), (368, -3476, -3355)), 3, 1, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0096 : BasePool := (.node gPool1p39_pool39_part_0094
    gPool1p39_pool39_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0097 : BasePool := (.leaf ⟨((-4195,
    2380, -460), (-1564, -1955, 4148), (1852, 3740, 2461)), 3, 2, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0098 : BasePool := (.leaf ⟨((-4603, 220,
    1496), (-220, 4645, -1360), (-1496, -1360, -4403)), 3, 2, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0099 : BasePool := (.node gPool1p39_pool39_part_0097
    gPool1p39_pool39_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0100 : BasePool := (.node gPool1p39_pool39_part_0096
    gPool1p39_pool39_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0101 : BasePool := (.leaf ⟨((-4165, 2380, 680), (1036,
    2885,
    -3752), (-2248, -3080, -2989)), 3, 2, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0102 : BasePool := (.leaf ⟨((-251, -4060, 2632), (-868,
    -2555, -4024), (4760, -680, -595)), 3, 2, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0103 : BasePool := (.node gPool1p39_pool39_part_0101
    gPool1p39_pool39_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0104 : BasePool := (.leaf ⟨((-179, -4000, 2728), (128,
    2725,
    4004), (-4840, 220, 5)), 3, 2, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0105 : BasePool := (.leaf ⟨((2333,
    -2180, 3644), (140, 4195, 2420), (-4244, -1060, 2083)), 3, 2, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0106 : BasePool := (.node gPool1p39_pool39_part_0104
    gPool1p39_pool39_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0107 : BasePool := (.node gPool1p39_pool39_part_0103
    gPool1p39_pool39_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0108 : BasePool := (.node gPool1p39_pool39_part_0100
    gPool1p39_pool39_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0109 : BasePool := (.leaf ⟨((-3269, 1580, 3208), (-1108,
    3685, -2944), (-3400, -2720, -2125)), 3, 2, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0110 : BasePool := (.leaf ⟨((1819, -4480, -308), (-3808,
    -1715, 2456), (-2380, -680, -4165)), 3, 2, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0111 : BasePool := (.node gPool1p39_pool39_part_0109
    gPool1p39_pool39_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0112 : BasePool := (.leaf ⟨((-2245, 1960, -3820), (-872,
    -4429, -1760), (-4204, -128, 2405)), 3, 4, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0113 : BasePool := (.leaf ⟨((4835, 220, -220), (-308,
    3869,
    -2900), (44, 2908, 3875)), 3, 4, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0114 : BasePool := (.node gPool1p39_pool39_part_0112
    gPool1p39_pool39_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0115 : BasePool := (.node gPool1p39_pool39_part_0111
    gPool1p39_pool39_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0116 : BasePool := (.leaf ⟨((3245, -3560, -520), (3272,
    2629, 2420), (-1496, -1972, 4165)), 3, 4, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0117 : BasePool := (.leaf ⟨((187, -4216, 2380), (3784,
    1613,
    2560), (-3020, 1760, 3355)), 3, 4, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0118 : BasePool := (.node gPool1p39_pool39_part_0116
    gPool1p39_pool39_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0119 : BasePool := (.leaf ⟨((-3859, -1088, 2720), (320,
    4315, 2180), (-2912, 1916, -3365)), 3, 4, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0120 : BasePool := (.leaf ⟨((-4445, 476, -1868), (980,
    -3485, -3220), (-1660, -3332, 3101)), 3, 6, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0121 : BasePool := (.node gPool1p39_pool39_part_0119
    gPool1p39_pool39_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0122 : BasePool := (.node gPool1p39_pool39_part_0118
    gPool1p39_pool39_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0123 : BasePool := (.node gPool1p39_pool39_part_0115
    gPool1p39_pool39_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0124 : BasePool := (.node gPool1p39_pool39_part_0108
    gPool1p39_pool39_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0125 : BasePool := (.node gPool1p39_pool39_part_0093
    gPool1p39_pool39_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0126 : BasePool := (.node gPool1p39_pool39_part_0062
    gPool1p39_pool39_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0127 : BasePool := (.leaf ⟨((-4645, -1220, -640), (1220,
    -2597, -3904), (640,
    -3904, 2797)), 3, 6, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0128 : BasePool := (.leaf ⟨((4709, -1088, 340), (1120,
    4685,
    -520), (-212, 584,
    4805)), 4, 1, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0129 : BasePool := (.node gPool1p39_pool39_part_0127
    gPool1p39_pool39_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0130 : BasePool := (.leaf ⟨((1309, -2788, 3740), (2420,
    -2915, -3020), (3988, 2684,
    605)), 4, 1, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0131 : BasePool := (.leaf ⟨((4763, -116, 880), (-884,
    -187,
    4760), (-80, -4840, -205)), 4,
    1, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0132 : BasePool := (.node gPool1p39_pool39_part_0130
    gPool1p39_pool39_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0133 : BasePool := (.node gPool1p39_pool39_part_0129
    gPool1p39_pool39_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0134 : BasePool := (.leaf ⟨((-1363, 1816, -4280), (4216,
    2363, -340), (1960, -3820,
    -2245)), 4, 1, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0135 : BasePool := (.leaf ⟨((-493, 3376, -3440), (4624,
    1307, 620), (1360, -3220, -3355)),
    4, 1, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0136 : BasePool := (.node gPool1p39_pool39_part_0134
    gPool1p39_pool39_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0137 : BasePool := (.leaf ⟨((-1627, 4420, -1136), (4540,
    1445, -880), (-464, -1360,
    -4627)), 4, 2, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0138 : BasePool := (.leaf ⟨((3043, -2380, 2924), (-2180,
    1955, 3860), (-3076, -3740, 157)),
    4, 2, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0139 : BasePool := (.node gPool1p39_pool39_part_0137
    gPool1p39_pool39_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0140 : BasePool := (.node gPool1p39_pool39_part_0136
    gPool1p39_pool39_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0141 : BasePool := (.node gPool1p39_pool39_part_0133
    gPool1p39_pool39_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0142 : BasePool := (.leaf ⟨((4499, -1760, -368), (-1568,
    -3355, -3124),
    (880, 3020, -3685)), 4, 2, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0143 : BasePool := (.leaf ⟨((827, -4760, 364), (1400,
    595,
    4600), (-4564,
    -680, 1477)), 4, 3, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0144 : BasePool := (.node gPool1p39_pool39_part_0142
    gPool1p39_pool39_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0145 : BasePool := (.leaf ⟨((485, -980, 4720), (2516,
    -3995,
    -1088), (4112,
    2560, 109)), 4, 3, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0146 : BasePool := (.leaf ⟨((-1699, 1540, -4268), (-4532,
    -355, 1676), (220, 4580,
    1565)), 4, 3, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0147 : BasePool := (.node gPool1p39_pool39_part_0145
    gPool1p39_pool39_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0148 : BasePool := (.node gPool1p39_pool39_part_0144
    gPool1p39_pool39_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0149 : BasePool := (.leaf ⟨((-1883, 4220, -1456), (1660,
    -805, -4480),
    (-4144, -2240, -1133)), 4, 3, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0150 : BasePool := (.leaf ⟨((3997, -2620, -796), (-2060,
    -3805, 2180),
    (-1804, -1460, -4253)), 4, 3, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0151 : BasePool := (.node gPool1p39_pool39_part_0149
    gPool1p39_pool39_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0152 : BasePool := (.leaf ⟨((-3685, -2720, -1580), (1888,
    -3859,
    2240), (-2516, 1088, 3995)), 4, 4, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0153 : BasePool := (.leaf ⟨((-2963, 3584, -1360), (-1984,
    37, 4420),
    (3280, 3260, 1445)), 4, 4, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0154 : BasePool := (.node gPool1p39_pool39_part_0152
    gPool1p39_pool39_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0155 : BasePool := (.node gPool1p39_pool39_part_0151
    gPool1p39_pool39_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0156 : BasePool := (.node gPool1p39_pool39_part_0148
    gPool1p39_pool39_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0157 : BasePool := (.node gPool1p39_pool39_part_0141
    gPool1p39_pool39_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0158 : BasePool := (.leaf ⟨((1955, -3740,
    2380), (1012, 2909, 3740), (-4316, -1012, 1955)), 4, 4, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0159 : BasePool := (.leaf ⟨((163, 1316, -4660),
    (-1684, 4387, 1180), (4540, 1580, 605)), 4, 4, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0160 : BasePool := (.node gPool1p39_pool39_part_0158
    gPool1p39_pool39_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0161 : BasePool := (.leaf ⟨((-3491, 3188, -1060),
    (3260, 2845, -2180), (-812, -2284, -4195)), 4, 4, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0162 : BasePool := (.leaf ⟨((-2405, 3476, -2368),
    (-620, 2405, 4160), (4160, 2368, -749)), 4, 6, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0163 : BasePool := (.node gPool1p39_pool39_part_0161
    gPool1p39_pool39_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0164 : BasePool := (.node gPool1p39_pool39_part_0160
    gPool1p39_pool39_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0165 : BasePool := (.leaf ⟨((-4195,
    -2420, -140), (-1060, 2083, -4244), (2180, -3644, -2333)), 4, 6, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0166 : BasePool := (.leaf ⟨((595, -4760,
    -680), (4216, 187, 2380), (-2312, -884, 4165)), 1, 4, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0167 : BasePool := (.node gPool1p39_pool39_part_0165
    gPool1p39_pool39_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0168 : BasePool := (.leaf ⟨((-2555, 3740,
    1720), (-4060, -1955, -1780), (-680, -2380, 4165)), 3, 0, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0169 : BasePool := (.leaf ⟨((-4525, 1720, -200),
    (200, 1075, 4720), (1720, 4400, -1075)), 4, 0, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0170 : BasePool := (.node gPool1p39_pool39_part_0168
    gPool1p39_pool39_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0171 : BasePool := (.node gPool1p39_pool39_part_0167
    gPool1p39_pool39_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0172 : BasePool := (.node gPool1p39_pool39_part_0164
    gPool1p39_pool39_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0173 : BasePool := (.leaf ⟨((2385, 630, 4170), (-4062,
    -945,
    2466), (1134, -4710, 63)), 0, 3, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0174 : BasePool := (.leaf ⟨((417,
    4806, -450), (4590, -255, 1530), (1494, -558, -4575)), 0, 1, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0175 : BasePool := (.node gPool1p39_pool39_part_0173
    gPool1p39_pool39_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0176 : BasePool := (.leaf ⟨((81,
    150, 4842), (4050, 2655, -150), (-2658, 4050, -81)), 0, 3, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0177 : BasePool := (.leaf ⟨((1215, -2970,
    3630), (1122, 3825, 2754), (-4554, 150, 1647)), 0, 3, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0178 : BasePool := (.node gPool1p39_pool39_part_0176
    gPool1p39_pool39_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0179 : BasePool := (.node gPool1p39_pool39_part_0175
    gPool1p39_pool39_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0180 : BasePool := (.leaf ⟨((1713,
    4266, 1530), (4050, -2175, 1530), (2034, 738, -4335)), 0, 4, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0181 : BasePool := (.leaf ⟨((-1215, 4686,
    -198), (2970, 927, 3714), (3630, 810, -3105)), 0, 6, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0182 : BasePool := (.node gPool1p39_pool39_part_0180
    gPool1p39_pool39_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0183 : BasePool := (.leaf ⟨((-571, -3160,
    -3628), (2872, -3155, 2296), (-3860, -1880, 2245)), 1, 2, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0184 : BasePool := (.leaf ⟨((1253, 4496,
    -1300), (-2704, -403, -4000), (-3820, 1760, 2405)), 1, 4, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0185 : BasePool := (.node gPool1p39_pool39_part_0183
    gPool1p39_pool39_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0186 : BasePool := (.node gPool1p39_pool39_part_0182
    gPool1p39_pool39_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0187 : BasePool := (.node gPool1p39_pool39_part_0179
    gPool1p39_pool39_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0188 : BasePool := (.node gPool1p39_pool39_part_0172
    gPool1p39_pool39_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0189 : BasePool := (.node gPool1p39_pool39_part_0157
    gPool1p39_pool39_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0190 : BasePool := (.leaf ⟨((-4315, 320, -2180), (-2144,
    -1715, 3992), (-508, 4520, 1669)), 2, 3,
    13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0191 : BasePool := (.leaf ⟨((1811, -4000, -2048), (352,
    -2075, 4364), (-4480, -1780, -485)), 2, 3, 15,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0192 : BasePool := (.node gPool1p39_pool39_part_0190
    gPool1p39_pool39_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0193 : BasePool := (.leaf ⟨((955, 3880, -2740), (-4216,
    -595, -2312), (-2188, 2840, 3259)), 2, 3,
    16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0194 : BasePool := (.leaf ⟨((3355, -3440, 620), (-3472,
    -3379, 40), (404, -472, -4805)), 2, 4, 14,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0195 : BasePool := (.node gPool1p39_pool39_part_0193
    gPool1p39_pool39_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0196 : BasePool := (.node gPool1p39_pool39_part_0192
    gPool1p39_pool39_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0197 : BasePool := (.leaf ⟨((485, 4652, 1264), (980,
    -1339,
    4552), (4720, -200, -1075)), 2,
    6, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0198 : BasePool := (.leaf ⟨((-3875, 772, 2804), (2900,
    1379,
    3628), (-220, 4580, -1565)), 2, 6, 16,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0199 : BasePool := (.node gPool1p39_pool39_part_0197
    gPool1p39_pool39_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0200 : BasePool := (.leaf ⟨((109, -4720, -1088), (-4112,
    485, -2516), (2560, 980, -3995)), 3, 2, 1,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0201 : BasePool := (.leaf ⟨((-3917, -2560, -1256), (2720,
    -3995, -340), (-856, -980, 4667)), 3, 2, 14,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0202 : BasePool := (.node gPool1p39_pool39_part_0200
    gPool1p39_pool39_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0203 : BasePool := (.node gPool1p39_pool39_part_0199
    gPool1p39_pool39_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0204 : BasePool := (.node gPool1p39_pool39_part_0196
    gPool1p39_pool39_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0205 : BasePool := (.leaf ⟨((-901, -2180, 4232), (3332,
    -3365, -1024), (3400, 2720,
    2125)), 3, 2, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0206 : BasePool := (.leaf ⟨((-3365, 2720, -2180), (-2912,
    -3859, -320), (-1916, 1088,
    4315)), 3, 4, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0207 : BasePool := (.node gPool1p39_pool39_part_0205
    gPool1p39_pool39_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0208 : BasePool := (.leaf ⟨((4645, 1376, -68), (-320,
    845,
    -4760), (-1340, 4568,
    901)), 3, 6, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0209 : BasePool := (.leaf ⟨((-1243, -4580, 976), (-740,
    -805, -4720), (4624, -1360, -493)),
    4, 2, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0210 : BasePool := (.node gPool1p39_pool39_part_0208
    gPool1p39_pool39_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0211 : BasePool := (.node gPool1p39_pool39_part_0207
    gPool1p39_pool39_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0212 : BasePool := (.leaf ⟨((-1979, 3980, 1928), (2828,
    -485, 3904), (3400, 2720,
    -2125)), 4, 2, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0213 : BasePool := (.leaf ⟨((3101, -1868, 3220), (1660,
    4445, 980), (-3332, 476, 3485)),
    4, 4, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0214 : BasePool := (.node gPool1p39_pool39_part_0212
    gPool1p39_pool39_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0215 : BasePool := (.leaf ⟨((2845, -2180, 3260), (-1180,
    3365, 3280), (-3740, -2720,
    1445)), 2, 0, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0216 : BasePool := (.leaf ⟨((1615, -646, -4522), (3230,
    3553, 646), (3230, -3230, 1615)), 4,
    6, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0217 : BasePool := (.node gPool1p39_pool39_part_0215
    gPool1p39_pool39_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0218 : BasePool := (.node gPool1p39_pool39_part_0214
    gPool1p39_pool39_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0219 : BasePool := (.node gPool1p39_pool39_part_0211
    gPool1p39_pool39_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0220 : BasePool := (.node gPool1p39_pool39_part_0204
    gPool1p39_pool39_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0221 : BasePool := (.leaf ⟨((1121, -1330, 4522), (-4522,
    -1615, 646),
    (1330, -4370, -1615)), 2, 3, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0222 : BasePool := (.leaf ⟨((-2527, 1330, -3914), (3610,
    2945, -1330), (2014,
    -3610, -2527)), 4, 3, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0223 : BasePool := (.node gPool1p39_pool39_part_0221
    gPool1p39_pool39_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0224 : BasePool := (.leaf ⟨((-2641, 3610, 1862), (3838,
    2945, -266), (-1330,
    1330, -4465)), 3, 2, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0225 : BasePool := (.leaf ⟨((2385, 4062, 1134), (630,
    945,
    -4710), (-4170, 2466,
    -63)), 0, 6, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0226 : BasePool := (.node gPool1p39_pool39_part_0224
    gPool1p39_pool39_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0227 : BasePool := (.node gPool1p39_pool39_part_0223
    gPool1p39_pool39_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0228 : BasePool := (.leaf ⟨((4709, 1088, 340), (-1120,
    4685,
    520), (-212,
    -584, 4805)), 2, 4, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0229 : BasePool := (.leaf ⟨((805, -740, -4720), (-2588,
    -4091, 200), (-4016, 2488,
    -1075)), 2, 4, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0230 : BasePool := (.node gPool1p39_pool39_part_0228
    gPool1p39_pool39_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0231 : BasePool := (.leaf ⟨((-4259, 2300, -212), (-2188,
    -3875, 1916), (740,
    1780, 4445)), 3, 2, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0232 : BasePool := (.leaf ⟨((1757, 1300, -4324), (3260,
    2845, 2180), (3124, -3700,
    157)), 3, 2, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0233 : BasePool := (.node gPool1p39_pool39_part_0231
    gPool1p39_pool39_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0234 : BasePool := (.node gPool1p39_pool39_part_0230
    gPool1p39_pool39_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0235 : BasePool := (.node gPool1p39_pool39_part_0227
    gPool1p39_pool39_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0236 : BasePool := (.leaf ⟨((-1115, -1564, -4448), (4580,
    -1445,
    -640), (-1120, -4352, 1811)), 3, 6, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0237 : BasePool := (.leaf ⟨((-1915, -3880, 2180), (-1592,
    -1619,
    -4280), (4156, -2408, -635)), 1, 4, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0238 : BasePool := (.node gPool1p39_pool39_part_0236
    gPool1p39_pool39_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0239 : BasePool := (.leaf ⟨((2203, -3920, -1804), (3280,
    205,
    3560), (-2804, -2840, 2747)), 2, 3, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0240 : BasePool := (.leaf ⟨((605, -4540, -1580), (-172,
    1571, -4580),
    (4804, 628, 35)), 2, 4, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0241 : BasePool := (.node gPool1p39_pool39_part_0239
    gPool1p39_pool39_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0242 : BasePool := (.node gPool1p39_pool39_part_0238
    gPool1p39_pool39_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0243 : BasePool := (.leaf ⟨((-3155, 3160, 1880), (-3560,
    -3245,
    -520), (920, -1720, 4435)), 2, 0, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0244 : BasePool := (.leaf ⟨((-2971, 2740, 2672), (1972,
    3995, -1904),
    (-3280, -80, -3565)), 3, 2, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0245 : BasePool := (.node gPool1p39_pool39_part_0243
    gPool1p39_pool39_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0246 : BasePool := (.leaf ⟨((-3077, -3740, -136), (-1564,
    1445,
    -4352), (3400, -2720, -2125)), 2, 2, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0247 : BasePool := (.leaf ⟨((1955, -340, 4420), (-1564,
    -4573, 340),
    (4148, -1564, -1955)), 2, 4, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0248 : BasePool := (.node gPool1p39_pool39_part_0246
    gPool1p39_pool39_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0249 : BasePool := (.node gPool1p39_pool39_part_0245
    gPool1p39_pool39_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0250 : BasePool := (.node gPool1p39_pool39_part_0242
    gPool1p39_pool39_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0251 : BasePool := (.node gPool1p39_pool39_part_0235
    gPool1p39_pool39_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0252 : BasePool := (.node gPool1p39_pool39_part_0220
    gPool1p39_pool39_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0253 : BasePool := (.node gPool1p39_pool39_part_0189
    gPool1p39_pool39_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0254 : BasePool := (.node gPool1p39_pool39_part_0126
    gPool1p39_pool39_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0255 : BasePool := (.leaf ⟨((-2915, 3820, -620), (2420,
    2405, 3440), (3020, 1760, -3355)), 1, 0, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0256 : BasePool := (.leaf ⟨((-5, 3740, -3080), (3740,
    -1955,
    -2380), (-3080, -2380, -2885)), 3, 0, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0257 : BasePool := (.node gPool1p39_pool39_part_0255
    gPool1p39_pool39_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0258 : BasePool := (.leaf ⟨((35, -3220, 3620), (-3820,
    -2245, -1960), (2980, -2840, -2555)), 1, 0, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0259 : BasePool := (.leaf ⟨((1473, 2214, -4050), (-4590,
    255, -1530), (-486, 4302, 2175)), 0, 1, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0260 : BasePool := (.node gPool1p39_pool39_part_0258
    gPool1p39_pool39_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0261 : BasePool := (.node gPool1p39_pool39_part_0257
    gPool1p39_pool39_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0262 : BasePool := (.leaf ⟨((3375, 3150, -1470), (714,
    1377,
    4590), (3402, -3414, 495)), 0, 1, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0263 : BasePool := (.leaf ⟨((-1647, -2754, -3630), (150,
    3825, -2970), (4554, -1122, -1215)), 0, 4, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0264 : BasePool := (.node gPool1p39_pool39_part_0262
    gPool1p39_pool39_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0265 : BasePool := (.leaf ⟨((2149, -800, -4268), (3232,
    3475, 976), (2900, -3280, 2075)), 1, 2, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0266 : BasePool := (.leaf ⟨((-2083, -1060, 4244), (-2420,
    4195, -140), (-3644, -2180, -2333)), 1, 3, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0267 : BasePool := (.node gPool1p39_pool39_part_0265
    gPool1p39_pool39_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0268 : BasePool := (.node gPool1p39_pool39_part_0264
    gPool1p39_pool39_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0269 : BasePool := (.node gPool1p39_pool39_part_0261
    gPool1p39_pool39_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0270 : BasePool := (.leaf ⟨((805, 4720, -740), (4016,
    -1075,
    -2488), (-2588, -200, -4091)), 1, 3,
    14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0271 : BasePool := (.leaf ⟨((-3259, 2312, -2740), (2840,
    -595, -3880), (-2188, -4216, -955)), 1, 4, 2,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0272 : BasePool := (.node gPool1p39_pool39_part_0270
    gPool1p39_pool39_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0273 : BasePool := (.leaf ⟨((845, 1640, -4480), (3112,
    3259,
    1780), (3616, -3188, -485)), 1, 4, 5,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0274 : BasePool := (.leaf ⟨((4333, -2144, 320), (-2144,
    -4133, 1340), (-320, -1340, -4645)), 2, 4, 11,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0275 : BasePool := (.node gPool1p39_pool39_part_0273
    gPool1p39_pool39_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0276 : BasePool := (.node gPool1p39_pool39_part_0272
    gPool1p39_pool39_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0277 : BasePool := (.leaf ⟨((-1915, -1220, 4280), (4412,
    91,
    2000), (-584, 4688, 1075)), 3,
    1, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0278 : BasePool := (.leaf ⟨((4627, -1360, -464), (-880,
    -1445, -4540), (1136, 4420, -1627)), 3, 2, 3,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0279 : BasePool := (.node gPool1p39_pool39_part_0277
    gPool1p39_pool39_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0280 : BasePool := (.leaf ⟨((2693, 3640, 1724), (-2600,
    3155, -2600), (-3076, 520, 3707)), 3, 2, 9,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0281 : BasePool := (.leaf ⟨((-3997, 2620, -796), (-2060,
    -3805, -2180), (-1804, -1460, 4253)), 3, 2, 14,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0282 : BasePool := (.node gPool1p39_pool39_part_0280
    gPool1p39_pool39_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0283 : BasePool := (.node gPool1p39_pool39_part_0279
    gPool1p39_pool39_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0284 : BasePool := (.node gPool1p39_pool39_part_0276
    gPool1p39_pool39_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0285 : BasePool := (.node gPool1p39_pool39_part_0269
    gPool1p39_pool39_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0286 : BasePool := (.leaf ⟨((-1427, -2464, -3920), (2464,
    -3877, 1540),
    (-3920, -1540, 2395)), 3, 4, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0287 : BasePool := (.leaf ⟨((2385, -3930, 1530), (1998,
    -495, -4386),
    (3714, 2790, 1377)), 0, 2, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0288 : BasePool := (.node gPool1p39_pool39_part_0286
    gPool1p39_pool39_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0289 : BasePool := (.leaf ⟨((1157, 3560, -3076), (520,
    -3245, -3560),
    (-4676, 520, -1157)), 1, 3, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0290 : BasePool := (.leaf ⟨((4189, 1580, 1852), (-1948,
    -35,
    4436), (1460,
    -4580, 605)), 3, 2, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0291 : BasePool := (.node gPool1p39_pool39_part_0289
    gPool1p39_pool39_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0292 : BasePool := (.node gPool1p39_pool39_part_0288
    gPool1p39_pool39_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0293 : BasePool := (.leaf ⟨((-4667, 56, 1300), (-1144,
    -2483, -4000),
    (620, -4160, 2405)), 3, 4, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0294 : BasePool := (.leaf ⟨((-4239, -1230, -1998), (-810,
    -3105, 3630),
    (-2202, 3510, 2511)), 0, 3, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0295 : BasePool := (.node gPool1p39_pool39_part_0293
    gPool1p39_pool39_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0296 : BasePool := (.leaf ⟨((3475, 3232, -976), (-800,
    2149,
    4268),
    (3280, -2900, 2075)), 2, 6, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0297 : BasePool := (.leaf ⟨((-95, -3230, -3610), (4294,
    1615, -1558), (2242,
    -3230, 2831)), 2, 2, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0298 : BasePool := (.node gPool1p39_pool39_part_0296
    gPool1p39_pool39_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0299 : BasePool := (.node gPool1p39_pool39_part_0295
    gPool1p39_pool39_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0300 : BasePool := (.node gPool1p39_pool39_part_0292
    gPool1p39_pool39_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0301 : BasePool := (.leaf ⟨((2097, -3846, -2070), (990,
    2655,
    -3930), (4254, 1278, 1935)), 0, 4, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0302 : BasePool := (.leaf ⟨((1229, 3728, -2840), (-2320,
    3035, 2980),
    (4072, 604, 2555)), 2, 4, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0303 : BasePool := (.node gPool1p39_pool39_part_0301
    gPool1p39_pool39_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0304 : BasePool := (.leaf ⟨((-805, 4016, -2588), (4720,
    1075, 200),
    (740, -2488, -4091)), 2, 6, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0305 : BasePool := (.leaf ⟨((-221, -4828, 340), (-1972,
    -221, -4420), (4420,
    -340, -1955)), 3, 1, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0306 : BasePool := (.node gPool1p39_pool39_part_0304
    gPool1p39_pool39_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0307 : BasePool := (.node gPool1p39_pool39_part_0303
    gPool1p39_pool39_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0308 : BasePool := (.leaf ⟨((-703, 3154, -3610), (-646,
    3553, 3230),
    (4750, 950, -95)), 3, 4, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0309 : BasePool := (.leaf ⟨((1473, -4590, 486), (-2214,
    -255, 4302), (-4050,
    -1530, -2175)), 0, 3, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0310 : BasePool := (.node gPool1p39_pool39_part_0308
    gPool1p39_pool39_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0311 : BasePool := (.leaf ⟨((-1377, -4590, -714), (3414,
    -495, -3402),
    (3150, -1470, 3375)), 0, 3, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0312 : BasePool := (.leaf ⟨((2385, -3006, 2958), (3930,
    2817, -306), (-1530,
    2550, 3825)), 0, 6, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0313 : BasePool := (.node gPool1p39_pool39_part_0311
    gPool1p39_pool39_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0314 : BasePool := (.node gPool1p39_pool39_part_0310
    gPool1p39_pool39_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0315 : BasePool := (.node gPool1p39_pool39_part_0307
    gPool1p39_pool39_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0316 : BasePool := (.node gPool1p39_pool39_part_0300
    gPool1p39_pool39_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0317 : BasePool := (.node gPool1p39_pool39_part_0285
    gPool1p39_pool39_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0318 : BasePool := (.leaf ⟨((-3105, -2826,
    2418), (-3090, 207, -3726), (2070, -3930, -1935)), 0, 6, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0319 : BasePool := (.leaf ⟨((-355, -340, 4820),
    (4828, -221, 340), (196, 4828, 355)), 1, 1, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0320 : BasePool := (.node gPool1p39_pool39_part_0318
    gPool1p39_pool39_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0321 : BasePool := (.leaf ⟨((3077, 136, 3740), (3736,
    173, -3080), (-220, 4840, 5)), 3, 1, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0322 : BasePool := (.leaf ⟨((-1075, -200, -4720), (-4552,
    1339,
    980), (1264, 4652, -485)), 3, 1, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0323 : BasePool := (.node gPool1p39_pool39_part_0321
    gPool1p39_pool39_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0324 : BasePool := (.node gPool1p39_pool39_part_0320
    gPool1p39_pool39_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0325 : BasePool := (.leaf ⟨((1115, 2620, 3920), (1852,
    3461, -2840), (-4336, 2152, -205)), 3, 1, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0326 : BasePool := (.leaf ⟨((1565, 4420, -1220), (2924,
    -1955,
    -3332), (-3532, 340, -3299)), 4, 3, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0327 : BasePool := (.node gPool1p39_pool39_part_0325
    gPool1p39_pool39_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0328 : BasePool := (.leaf ⟨((-3035, 2720, -2620), (3776,
    2125,
    -2168), (-68, -3400, -3451)), 4, 3, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0329 : BasePool := (.leaf ⟨((173, 4840, 136), (-3080, 5,
    3740),
    (3736, -220, 3077)), 4, 3, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0330 : BasePool := (.node gPool1p39_pool39_part_0328
    gPool1p39_pool39_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0331 : BasePool := (.node gPool1p39_pool39_part_0327
    gPool1p39_pool39_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0332 : BasePool := (.node gPool1p39_pool39_part_0324
    gPool1p39_pool39_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0333 : BasePool := (.leaf ⟨((485, -4820, -80), (4564,
    485, -1552), (1552, 80, 4589)), 4, 3, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0334 : BasePool := (.leaf ⟨((1379, 3628, -2900), (4580,
    -1565,
    220), (-772, -2804, -3875)), 4, 4, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0335 : BasePool := (.node gPool1p39_pool39_part_0333
    gPool1p39_pool39_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0336 : BasePool := (.leaf ⟨((3293, 3076, 1780), (-3476,
    3293,
    740), (-740, -1780, 4445)), 4, 4, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0337 : BasePool := (.leaf ⟨((3355, -3220, 1360), (2380,
    3485, 2380),
    (-2560, -980, 3995)), 3, 0, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0338 : BasePool := (.node gPool1p39_pool39_part_0336
    gPool1p39_pool39_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0339 : BasePool := (.node gPool1p39_pool39_part_0335
    gPool1p39_pool39_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0340 : BasePool := (.leaf ⟨((-595, 3400, 3400), (-4600,
    595,
    -1400), (-1400, -3400, 3155)), 4, 0, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0341 : BasePool := (.leaf ⟨((493, 976, -4720), (-4624,
    -1243, -740),
    (-1360, 4580, 805)), 2, 4, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0342 : BasePool := (.node gPool1p39_pool39_part_0340
    gPool1p39_pool39_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0343 : BasePool := (.leaf ⟨((805, -3332, -3424), (1660,
    3451, -2968),
    (4480, -680, 1715)), 2, 6, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0344 : BasePool := (.leaf ⟨((-1811, 4352, 1120), (-640,
    -1445, 4580), (4448,
    1564, 1115)), 3, 1, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0345 : BasePool := (.node gPool1p39_pool39_part_0343
    gPool1p39_pool39_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0346 : BasePool := (.node gPool1p39_pool39_part_0342
    gPool1p39_pool39_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0347 : BasePool := (.node gPool1p39_pool39_part_0339
    gPool1p39_pool39_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0348 : BasePool := (.node gPool1p39_pool39_part_0332
    gPool1p39_pool39_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0349 : BasePool := (.leaf ⟨((2363, 4216, 340),
    (-1816, 1363, -4280), (-3820, 1960, 2245)), 4, 4, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0350 : BasePool := (.leaf ⟨((-3519, 1242, 3090),
    (2958, 3231, 2070), (-1530, 3390, -3105)), 0, 4, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0351 : BasePool := (.node gPool1p39_pool39_part_0349
    gPool1p39_pool39_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0352 : BasePool := (.leaf ⟨((-3035, 2620,
    2720), (2980, 3805, -340), (-2320, 1460, -3995)), 2, 0, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0353 : BasePool := (.leaf ⟨((2529, 3930, 1278),
    (4050, -2655, 150), (822, 990, -4671)), 0, 3, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0354 : BasePool := (.node gPool1p39_pool39_part_0352
    gPool1p39_pool39_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0355 : BasePool := (.node gPool1p39_pool39_part_0351
    gPool1p39_pool39_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0356 : BasePool := (.leaf ⟨((-4531, -1592,
    -640), (1400, -4475, 1220), (-992, 956, 4645)), 3, 4, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0357 : BasePool := (.leaf ⟨((-4147, -80, -2504),
    (1360, 3995, -2380), (2104, -2740, -3397)), 4, 3, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0358 : BasePool := (.node gPool1p39_pool39_part_0356
    gPool1p39_pool39_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0359 : BasePool := (.leaf ⟨((-2765, 3920, 680),
    (3632, 2149, 2380), (1624, 1868, -4165)), 4, 4, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0360 : BasePool := (.leaf ⟨((-4315, 2020, 880), (-1052,
    -3589, 3080), (1936, 2552, 3635)), 4, 4, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0361 : BasePool := (.node gPool1p39_pool39_part_0359
    gPool1p39_pool39_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0362 : BasePool := (.node gPool1p39_pool39_part_0358
    gPool1p39_pool39_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0363 : BasePool := (.node gPool1p39_pool39_part_0355
    gPool1p39_pool39_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0364 : BasePool := (.leaf ⟨((805,
    -3424, 3332), (4480, 1715, 680), (-1660, 2968, 3451)), 4, 6, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0365 : BasePool := (.leaf ⟨((4835, -44,
    -308), (220, 3875, 2900), (220, -2908, 3869)), 4, 6, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0366 : BasePool := (.node gPool1p39_pool39_part_0364
    gPool1p39_pool39_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0367 : BasePool := (.leaf ⟨((1309, 4660,
    212), (-2788, 605, 3916), (3740, -1180, 2845)), 2, 2, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0368 : BasePool := (.leaf ⟨((2893, 920, -3776),
    (-3880, 955, -2740), (224, 4660, 1307)), 3, 2, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0369 : BasePool := (.node gPool1p39_pool39_part_0367
    gPool1p39_pool39_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0370 : BasePool := (.node gPool1p39_pool39_part_0366
    gPool1p39_pool39_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0371 : BasePool := (.leaf ⟨((-763, -4580,
    1384), (3740, -1445, -2720), (2984, 640, 3763)), 4, 3, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0372 : BasePool := (.leaf ⟨((-1955, 4420, 340),
    (-2180, -635, -4280), (-3860, -1880, 2245)), 1, 0, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0373 : BasePool := (.node gPool1p39_pool39_part_0371
    gPool1p39_pool39_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0374 : BasePool := (.leaf ⟨((3969, 2142,
    1770), (2742, -3519, -1890), (450, 2550, -4095)), 0, 1, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0375 : BasePool := (.leaf ⟨((-763, -4600, -1316),
    (-4760, 595, 680), (-484, 1400, -4613)), 2, 3, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0376 : BasePool := (.node gPool1p39_pool39_part_0374
    gPool1p39_pool39_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0377 : BasePool := (.node gPool1p39_pool39_part_0373
    gPool1p39_pool39_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0378 : BasePool := (.node gPool1p39_pool39_part_0370
    gPool1p39_pool39_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0379 : BasePool := (.node gPool1p39_pool39_part_0363
    gPool1p39_pool39_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0380 : BasePool := (.node gPool1p39_pool39_part_0348
    gPool1p39_pool39_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0381 : BasePool := (.node gPool1p39_pool39_part_0317
    gPool1p39_pool39_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0382 : BasePool := (.leaf ⟨((-1075, -200, 4720), (-2488,
    -4091, -740), (4016, -2588, 805)), 4, 4,
    13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0383 : BasePool := (.leaf ⟨((3859, 1088, 2720), (-320,
    -4315, 2180), (2912, -1916, -3365)), 4, 4, 12,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0384 : BasePool := (.node gPool1p39_pool39_part_0382
    gPool1p39_pool39_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0385 : BasePool := (.leaf ⟨((4205, -2048, 1264), (2240,
    4261, -548), (-880, 1060, 4645)), 4, 6, 9,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0386 : BasePool := (.leaf ⟨((-4165, -1972, -1496), (2380,
    -3995, -1360), (-680, -1904, 4403)), 2, 5, 0,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0387 : BasePool := (.node gPool1p39_pool39_part_0385
    gPool1p39_pool39_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0388 : BasePool := (.node gPool1p39_pool39_part_0384
    gPool1p39_pool39_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0389 : BasePool := (.leaf ⟨((2945, 3610, 1330), (-3838,
    2641, 1330), (266, -1862, 4465)), 4,
    1, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0390 : BasePool := (.leaf ⟨((1915, -520, -4420), (520,
    4805,
    -340), (4420, -340, 1955)), 4, 0, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0391 : BasePool := (.node gPool1p39_pool39_part_0389
    gPool1p39_pool39_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0392 : BasePool := (.leaf ⟨((-1445, -3740, 2720), (-4540,
    605, -1580), (880, -3020, -3685)), 2, 0, 16,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0393 : BasePool := (.leaf ⟨((1715, -320, -4520), (4480,
    845,
    1640), (680, -4760, 595)), 4, 0, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0394 : BasePool := (.node gPool1p39_pool39_part_0392
    gPool1p39_pool39_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0395 : BasePool := (.node gPool1p39_pool39_part_0391
    gPool1p39_pool39_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0396 : BasePool := (.node gPool1p39_pool39_part_0388
    gPool1p39_pool39_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0397 : BasePool := (.leaf ⟨((-1445, -3260, 3280), (3740,
    -2845, -1180), (2720, 2180, 3365)),
    1, 0, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0398 : BasePool := (.leaf ⟨((-485, -4820, 80), (-3980,
    355,
    -2740), (2720, -340, -3995)), 2, 0,
    11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0399 : BasePool := (.node gPool1p39_pool39_part_0397
    gPool1p39_pool39_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0400 : BasePool := (.leaf ⟨((-4767, 594, 630), (-810,
    -4305,
    -2070), (306, -2142, 4335)), 0, 1,
    7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0401 : BasePool := (.leaf ⟨((-2079, -4122, 1470), (-1122,
    -1071, -4590), (4230, -2310, -495)), 0, 1, 7,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0402 : BasePool := (.node gPool1p39_pool39_part_0400
    gPool1p39_pool39_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0403 : BasePool := (.node gPool1p39_pool39_part_0399
    gPool1p39_pool39_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0404 : BasePool := (.leaf ⟨((1647, -1890, -4146), (1146,
    -4095, 2322), (-4410, -1770,
    -945)), 0, 3, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0405 : BasePool := (.leaf ⟨((3201, -3150, -1818), (630,
    -1905, 4410), (-3582, -3150,
    -849)), 0, 3, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0406 : BasePool := (.node gPool1p39_pool39_part_0404
    gPool1p39_pool39_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0407 : BasePool := (.leaf ⟨((355, -340, -4820), (-2740,
    -3995, 80), (-3980, 2720,
    -485)), 3, 0, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0408 : BasePool := (.leaf ⟨((1445, 1360, -4420), (4160,
    -2405, 620), (-2020, -3980, -1885)),
    3, 0, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0409 : BasePool := (.node gPool1p39_pool39_part_0407
    gPool1p39_pool39_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0410 : BasePool := (.node gPool1p39_pool39_part_0406
    gPool1p39_pool39_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0411 : BasePool := (.node gPool1p39_pool39_part_0403
    gPool1p39_pool39_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0412 : BasePool := (.node gPool1p39_pool39_part_0396
    gPool1p39_pool39_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0413 : BasePool := (.leaf ⟨((1071, 4590, 1122), (-4710,
    945,
    630),
    (378, -1230, 4671)), 0, 3, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0414 : BasePool := (.leaf ⟨((3105, 3258, 1794), (1230,
    -3105, 3510), (3510,
    -1794, -2817)), 0, 5, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0415 : BasePool := (.node gPool1p39_pool39_part_0413
    gPool1p39_pool39_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0416 : BasePool := (.leaf ⟨((255, 2754, -3978), (3510,
    -2847, -1746),
    (-3330, -2790, -2145)), 0, 5, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0417 : BasePool := (.leaf ⟨((945, 1230, -4590), (-4698,
    945,
    -714), (714,
    4590, 1377)), 0, 2, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0418 : BasePool := (.node gPool1p39_pool39_part_0416
    gPool1p39_pool39_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0419 : BasePool := (.node gPool1p39_pool39_part_0415
    gPool1p39_pool39_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0420 : BasePool := (.leaf ⟨((1215, 3630, -2970), (198,
    -3105, -3714),
    (-4686, 810, -927)), 0, 3, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0421 : BasePool := (.leaf ⟨((-4257, 126, -2310), (-2310,
    -495, 4230), (-126,
    4818, 495)), 0, 4, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0422 : BasePool := (.node gPool1p39_pool39_part_0420
    gPool1p39_pool39_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0423 : BasePool := (.leaf ⟨((-4259, -212, -2300), (740,
    4445, -1780), (2188,
    -1916, -3875)), 1, 1, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0424 : BasePool := (.leaf ⟨((4525, -200, 1720), (-872,
    -4421, 1780), (1496, -1972,
    -4165)), 1, 1, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0425 : BasePool := (.node gPool1p39_pool39_part_0423
    gPool1p39_pool39_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0426 : BasePool := (.node gPool1p39_pool39_part_0422
    gPool1p39_pool39_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0427 : BasePool := (.node gPool1p39_pool39_part_0419
    gPool1p39_pool39_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0428 : BasePool := (.leaf ⟨((3365, -1180, -3280), (-868,
    -4699,
    800), (-3376, 32, -3475)), 1, 1, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0429 : BasePool := (.leaf ⟨((-2467, 1244, 3980), (3244,
    -2333, 2740),
    (2620, 4060, 355)), 1, 1, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0430 : BasePool := (.node gPool1p39_pool39_part_0428
    gPool1p39_pool39_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0431 : BasePool := (.leaf ⟨((3661, -2240, 2248), (-2848,
    -805, 3836),
    (-1400, -4220, -1925)), 1, 2, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0432 : BasePool := (.leaf ⟨((355, -4580, 1540), (1676,
    1565,
    4268), (-4532,
    220, 1699)), 1, 2, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0433 : BasePool := (.node gPool1p39_pool39_part_0431
    gPool1p39_pool39_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0434 : BasePool := (.node gPool1p39_pool39_part_0430
    gPool1p39_pool39_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0435 : BasePool := (.leaf ⟨((4741, -920, 388), (712,
    4435,
    1816),
    (-700, -1720, 4475)), 1, 2, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0436 : BasePool := (.leaf ⟨((4645, 880, 1060), (-1264,
    4205,
    2048), (-548,
    -2240, 4261)), 1, 2, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0437 : BasePool := (.node gPool1p39_pool39_part_0435
    gPool1p39_pool39_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0438 : BasePool := (.leaf ⟨((605, 1580, -4540), (-4804,
    35,
    -628), (-172,
    4580, 1571)), 1, 3, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0439 : BasePool := (.leaf ⟨((2363, 3560, -2284), (3400,
    -3155, -1400), (-2516, -920,
    -4037)), 1, 3, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0440 : BasePool := (.node gPool1p39_pool39_part_0438
    gPool1p39_pool39_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0441 : BasePool := (.node gPool1p39_pool39_part_0437
    gPool1p39_pool39_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0442 : BasePool := (.node gPool1p39_pool39_part_0434
    gPool1p39_pool39_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0443 : BasePool := (.node gPool1p39_pool39_part_0427
    gPool1p39_pool39_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0444 : BasePool := (.node gPool1p39_pool39_part_0412
    gPool1p39_pool39_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0445 : BasePool := (.leaf ⟨((1925, 4100, -1720),
    (-1412, 2341, 4000), (4216, -1088, 2125)), 1, 4, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0446 : BasePool := (.leaf ⟨((-2075, -2900, 3280),
    (-4268, 2149, -800), (-976, -3232, -3475)), 1, 4, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0447 : BasePool := (.node gPool1p39_pool39_part_0445
    gPool1p39_pool39_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0448 : BasePool := (.leaf ⟨((-157, -4324,
    2180), (-3124, 1757, 3260), (-3700, -1300, -2845)), 1, 4, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0449 : BasePool := (.leaf ⟨((3259, 2188,
    -2840), (2740, 955, 3880), (2312, -4216, -595)), 1, 4, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0450 : BasePool := (.node gPool1p39_pool39_part_0448
    gPool1p39_pool39_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0451 : BasePool := (.node gPool1p39_pool39_part_0447
    gPool1p39_pool39_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0452 : BasePool := (.leaf ⟨((-3877, -2464, -1540), (2464,
    -1427, -3920), (1540, -3920, 2395)), 1, 4, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0453 : BasePool := (.leaf ⟨((4091, 2012, 1640), (1180,
    1285,
    -4520), (-2312, 4216, 595)), 1, 4, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0454 : BasePool := (.node gPool1p39_pool39_part_0452
    gPool1p39_pool39_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0455 : BasePool := (.leaf ⟨((1445, 3740, 2720), (-3428,
    2779, -2000), (-3104, -1328, 3475)), 1, 4, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0456 : BasePool := (.leaf ⟨((1925, -1084, -4312), (-4220,
    -1925, -1400), (-1400, 4312, -1709)), 1, 5, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0457 : BasePool := (.node gPool1p39_pool39_part_0455
    gPool1p39_pool39_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0458 : BasePool := (.node gPool1p39_pool39_part_0454
    gPool1p39_pool39_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0459 : BasePool := (.node gPool1p39_pool39_part_0451
    gPool1p39_pool39_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0460 : BasePool := (.leaf ⟨((3475, -1328, -3104), (-2000,
    2779, -3428), (2720, 3740, 1445)), 1, 5,
    15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0461 : BasePool := (.leaf ⟨((-4165, 884, 2312), (2420,
    2405,
    3440), (-520, 4112, -2509)), 1, 5, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0462 : BasePool := (.node gPool1p39_pool39_part_0460
    gPool1p39_pool39_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0463 : BasePool := (.leaf ⟨((-4603, 1496, 220), (1496,
    4403,
    1360), (220, 1360, -4645)), 2, 1, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0464 : BasePool := (.leaf ⟨((251, -2632, 4060), (-4760,
    595,
    680), (-868, -4024, -2555)), 2, 1, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0465 : BasePool := (.node gPool1p39_pool39_part_0463
    gPool1p39_pool39_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0466 : BasePool := (.node gPool1p39_pool39_part_0462
    gPool1p39_pool39_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0467 : BasePool := (.leaf ⟨((2333, 3644, -2180), (4244,
    -2083, 1060), (-140, -2420, -4195)), 2, 1, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0468 : BasePool := (.leaf ⟨((-179, 2728, -4000), (4840,
    -5,
    -220), (-128, -4004, -2725)), 2, 1, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0469 : BasePool := (.node gPool1p39_pool39_part_0467
    gPool1p39_pool39_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0470 : BasePool := (.leaf ⟨((-3269, 3208, 1580), (3400,
    2125, 2720), (1108, 2944, -3685)), 2, 1, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0471 : BasePool := (.leaf ⟨((-4667, 1144, 620), (56,
    2483,
    -4160), (-1300, -4000, -2405)), 2, 1, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0472 : BasePool := (.node gPool1p39_pool39_part_0470
    gPool1p39_pool39_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0473 : BasePool := (.node gPool1p39_pool39_part_0469
    gPool1p39_pool39_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0474 : BasePool := (.node gPool1p39_pool39_part_0466
    gPool1p39_pool39_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0475 : BasePool := (.node gPool1p39_pool39_part_0459
    gPool1p39_pool39_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0476 : BasePool := (.leaf ⟨((1819, -308, -4480), (2380,
    4165, 680), (3808, -2456, 1715)), 2,
    1, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0477 : BasePool := (.leaf ⟨((2797, 640, -3904), (640,
    4645,
    1220), (3904, -1220, 2597)), 2, 2, 7,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0478 : BasePool := (.node gPool1p39_pool39_part_0476
    gPool1p39_pool39_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0479 : BasePool := (.leaf ⟨((-805, -4480, 1660), (-3424,
    1715, 2968), (-3332, -680, -3451)), 2, 2,
    9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0480 : BasePool := (.leaf ⟨((4301, -1360, 1768), (368,
    -3355, -3476), (2200, 3220, -2875)), 2, 2, 12,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0481 : BasePool := (.node gPool1p39_pool39_part_0479
    gPool1p39_pool39_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0482 : BasePool := (.node gPool1p39_pool39_part_0478
    gPool1p39_pool39_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0483 : BasePool := (.leaf ⟨((2245, 3820, -1960), (-4204,
    2405, -128), (872, 1760, 4429)), 2,
    3, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0484 : BasePool := (.leaf ⟨((4531, -1400, 992), (1592,
    4475,
    -956), (-640, 1220, 4645)), 2, 3, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0485 : BasePool := (.node gPool1p39_pool39_part_0483
    gPool1p39_pool39_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0486 : BasePool := (.leaf ⟨((-635, -4280, 2180), (4664,
    -1075, -752), (1148, 2000, 4261)), 2, 3, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0487 : BasePool := (.leaf ⟨((3859, -2720, 1088), (-2912,
    -3365, 1916), (-320, -2180, -4315)), 2, 3, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0488 : BasePool := (.node gPool1p39_pool39_part_0486
    gPool1p39_pool39_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0489 : BasePool := (.node gPool1p39_pool39_part_0485
    gPool1p39_pool39_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0490 : BasePool := (.node gPool1p39_pool39_part_0482
    gPool1p39_pool39_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0491 : BasePool := (.leaf ⟨((187, 2380, -4216), (3020,
    -3355, -1760), (-3784, -2560,
    -1613)), 2, 3, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0492 : BasePool := (.leaf ⟨((4805, -520, 340), (-40,
    2387,
    4216), (-620, -4184, 2363)),
    2, 5, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0493 : BasePool := (.node gPool1p39_pool39_part_0491
    gPool1p39_pool39_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0494 : BasePool := (.leaf ⟨((-2275, 1484, 4012), (-4220,
    -35, -2380), (-700, -4612, 1309)),
    2, 5, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0495 : BasePool := (.leaf ⟨((-2915, 2788, 2684), (2420,
    -1309, 3988), (3020, 3740, -605)), 2, 5, 2,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0496 : BasePool := (.node gPool1p39_pool39_part_0494
    gPool1p39_pool39_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0497 : BasePool := (.node gPool1p39_pool39_part_0493
    gPool1p39_pool39_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0498 : BasePool := (.leaf ⟨((4525, -1496, 872), (1720,
    4165,
    -1780), (-200, 1972, 4421)), 2,
    5, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0499 : BasePool := (.leaf ⟨((3685, -2516, -1888), (-1580,
    -3995, 2240), (-2720, -1088, -3859)), 2, 5,
    2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0500 : BasePool := (.node gPool1p39_pool39_part_0498
    gPool1p39_pool39_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0501 : BasePool := (.leaf ⟨((4445, 1868, -476), (-1660,
    3101, -3332), (-980, 3220, 3485)), 2, 5,
    4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0502 : BasePool := (.leaf ⟨((-2995, 56, 3808), (-3080,
    -2885, -2380), (2240, -3892, 1819)), 2, 5, 4,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0503 : BasePool := (.node gPool1p39_pool39_part_0501
    gPool1p39_pool39_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0504 : BasePool := (.node gPool1p39_pool39_part_0500
    gPool1p39_pool39_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0505 : BasePool := (.node gPool1p39_pool39_part_0497
    gPool1p39_pool39_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0506 : BasePool := (.node gPool1p39_pool39_part_0490
    gPool1p39_pool39_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0507 : BasePool := (.node gPool1p39_pool39_part_0475
    gPool1p39_pool39_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0508 : BasePool := (.node gPool1p39_pool39_part_0444
    gPool1p39_pool39_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0509 : BasePool := (.node gPool1p39_pool39_part_0381
    gPool1p39_pool39_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p39_pool39_part_0510 : BasePool := (.node gPool1p39_pool39_part_0254
    gPool1p39_pool39_part_0509)

/-- Generated certificate root. -/
noncomputable def pool39 : BasePool := gPool1p39_pool39_part_0510

theorem pool39_ok : poolValid 17 19 dirs17 dirs19 pool39 = true := by
  decide +kernel

end Sun273568.Quad.Geo1
