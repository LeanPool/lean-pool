/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable1

/-! # Quad Geo Pool1p52 -/

@[expose] public section

namespace Sun273568.Quad.Geo1
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool52` for the quad geo pool1p52 case. -/
noncomputable abbrev gPool1p52_pool52_part_0000 : BasePool := (.leaf ⟨((1741, 3280, -3112), (-112,
    3365, 3484), (4520, -1180, 1285)), 2, 2, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0001 : BasePool := (.leaf ⟨((4589, -1552, -80), (80, 485,
    -4820),
    (1552, 4564, 485)), 2, 4, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0002 : BasePool := (.node gPool1p52_pool52_part_0000
    gPool1p52_pool52_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0003 : BasePool := (.leaf ⟨((-563, -4784, -520), (-4784,
    613, -460),
    (520, 460, -4795)), 2, 1, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0004 : BasePool := (.leaf ⟨((-3995, -80, -2740), (1904,
    -3565, -2672), (-1972,
    -3280, 2971)), 2, 3, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0005 : BasePool := (.node gPool1p52_pool52_part_0003
    gPool1p52_pool52_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0006 : BasePool := (.node gPool1p52_pool52_part_0002
    gPool1p52_pool52_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0007 : BasePool := (.leaf ⟨((4301, 920, 2032), (1768,
    1285,
    -4324),
    (-1360, 4580, 805)), 2, 3, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0008 : BasePool := (.leaf ⟨((-595, -3400, 3400), (-1640,
    -3077, -3364),
    (4520, -1564, -773)), 2, 6, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0009 : BasePool := (.node gPool1p52_pool52_part_0007
    gPool1p52_pool52_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0010 : BasePool := (.leaf ⟨((901, -3400, -3332), (-4168,
    1075,
    -2224), (2300, 3280, -2725)), 3, 2, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0011 : BasePool := (.leaf ⟨((2125, -4216, -1088), (4280,
    2245,
    -340), (800, -812, 4709)), 3, 5, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0012 : BasePool := (.node gPool1p52_pool52_part_0010
    gPool1p52_pool52_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0013 : BasePool := (.node gPool1p52_pool52_part_0009
    gPool1p52_pool52_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0014 : BasePool := (.node gPool1p52_pool52_part_0006
    gPool1p52_pool52_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0015 : BasePool := (.leaf ⟨((-35, -4012, 2716),
    (4220, 1309, 1988), (-2380, 2380, 3485)), 3, 6, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0016 : BasePool := (.leaf ⟨((-3035, -2980, -2320), (3748,
    -2011, -2320), (464, -3248, 3565)), 4, 1, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0017 : BasePool := (.node gPool1p52_pool52_part_0015
    gPool1p52_pool52_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0018 : BasePool := (.leaf ⟨((1285, -4216, 2012),
    (4520, 595, -1640), (1180, 2312, 4091)), 4, 5, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0019 : BasePool := (.leaf ⟨((-3995, -2740, 80), (-2380,
    3397, -2504), (1360, -2104, -4147)), 4, 5, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0020 : BasePool := (.node gPool1p52_pool52_part_0018
    gPool1p52_pool52_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0021 : BasePool := (.node gPool1p52_pool52_part_0017
    gPool1p52_pool52_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0022 : BasePool := (.leaf ⟨((1445, 880,
    4540), (1360, -4627, 464), (4420, 1136, -1627)), 4, 5, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0023 : BasePool := (.leaf ⟨((-4195, -1628, -1796),
    (140, 3421, -3428), (2420, -3020, -2915)), 4, 6, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0024 : BasePool := (.node gPool1p52_pool52_part_0022
    gPool1p52_pool52_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0025 : BasePool := (.leaf ⟨((1925, -1720,
    -4100), (4216, 2125, 1088), (1412, -4000, 2341)), 2, 2, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0026 : BasePool := (.leaf ⟨((1445, 4160, 2020),
    (-2720, -947, 3896), (3740, -2296, 2053)), 2, 6, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0027 : BasePool := (.node gPool1p52_pool52_part_0025
    gPool1p52_pool52_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0028 : BasePool := (.node gPool1p52_pool52_part_0024
    gPool1p52_pool52_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0029 : BasePool := (.node gPool1p52_pool52_part_0021
    gPool1p52_pool52_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0030 : BasePool := (.node gPool1p52_pool52_part_0014
    gPool1p52_pool52_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0031 : BasePool := (.leaf ⟨((-1459, -2312, 4000), (-1720,
    4165, 1780), (-4288, -884, -2075)), 4, 1, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0032 : BasePool := (.leaf ⟨((-667, 4756, 640), (4244,
    283,
    2320), (2240, 880, -4205)), 4, 4, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0033 : BasePool := (.node gPool1p52_pool52_part_0031
    gPool1p52_pool52_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0034 : BasePool := (.leaf ⟨((1565, -1676, -4268), (-4580,
    -355, -1540), (220, 4532, -1699)), 4, 5, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0035 : BasePool := (.leaf ⟨((4795, 460, -520), (628,
    -4421,
    1880), (-296, -1928, -4435)), 2, 1, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0036 : BasePool := (.node gPool1p52_pool52_part_0034
    gPool1p52_pool52_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0037 : BasePool := (.node gPool1p52_pool52_part_0033
    gPool1p52_pool52_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0038 : BasePool := (.leaf ⟨((2333, 1244, 4060), (-3244,
    -2467, 2620), (2740, -3980, -355)), 2, 1, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0039 : BasePool := (.leaf ⟨((-955, -1460, 4520), (3532,
    -3301, -320), (3176, 3232, 1715)), 3, 4, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0040 : BasePool := (.node gPool1p52_pool52_part_0038
    gPool1p52_pool52_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0041 : BasePool := (.leaf ⟨((-1571, -4540, -628), (172,
    605,
    -4804), (4580, -1580, -35)), 4, 2, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0042 : BasePool := (.leaf ⟨((2845,
    -3260, 2180), (-1300, 1757, 4324), (-3700, -3124, 157)), 2, 6, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0043 : BasePool := (.node gPool1p52_pool52_part_0041
    gPool1p52_pool52_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0044 : BasePool := (.node gPool1p52_pool52_part_0040
    gPool1p52_pool52_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0045 : BasePool := (.node gPool1p52_pool52_part_0037
    gPool1p52_pool52_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0046 : BasePool := (.leaf ⟨((3519, 2142, -2550), (2742,
    -3969, 450), (-1890, -1770, -4095)), 0, 1, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0047 : BasePool := (.leaf ⟨((-667, -4756, -640), (-4244,
    283, 2320), (-2240, 880, -4205)), 1, 1, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0048 : BasePool := (.node gPool1p52_pool52_part_0046
    gPool1p52_pool52_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0049 : BasePool := (.leaf ⟨((-563, 520, -4784), (520,
    4795,
    460), (4784, -460, -613)), 1, 2, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0050 : BasePool := (.leaf ⟨((2053,
    2020, -3896), (-3740, -1445, -2720), (-2296, 4160, 947)), 1, 2, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0051 : BasePool := (.node gPool1p52_pool52_part_0049
    gPool1p52_pool52_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0052 : BasePool := (.node gPool1p52_pool52_part_0048
    gPool1p52_pool52_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0053 : BasePool := (.leaf ⟨((-2483, 4000, 1144), (-4160,
    -2405, -620), (56, -1300, 4667)), 1, 3, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0054 : BasePool := (.leaf ⟨((-4315, -2020, -880), (-1564,
    1445, 4352), (-1552, 4160, -1939)), 1, 3, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0055 : BasePool := (.node gPool1p52_pool52_part_0053
    gPool1p52_pool52_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0056 : BasePool := (.leaf ⟨((3589, 2020, -2552), (1052,
    -4315, -1936), (-3080, 880, -3635)), 1, 3, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0057 : BasePool := (.leaf ⟨((-1123, 4364, -1780), (1636,
    2077, 4060), (4420, 340, -1955)), 1, 4, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0058 : BasePool := (.node gPool1p52_pool52_part_0056
    gPool1p52_pool52_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0059 : BasePool := (.node gPool1p52_pool52_part_0055
    gPool1p52_pool52_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0060 : BasePool := (.node gPool1p52_pool52_part_0052
    gPool1p52_pool52_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0061 : BasePool := (.node gPool1p52_pool52_part_0045
    gPool1p52_pool52_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0062 : BasePool := (.node gPool1p52_pool52_part_0030
    gPool1p52_pool52_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0063 : BasePool := (.leaf ⟨((-947, -3896, 2720), (-2296,
    -2053, -3740), (4160,
    -2020, -1445)), 2, 1, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0064 : BasePool := (.leaf ⟨((-2555, 4060, 680), (-868,
    251,
    -4760), (-4024, -2632,
    595)), 2, 1, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0065 : BasePool := (.node gPool1p52_pool52_part_0063
    gPool1p52_pool52_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0066 : BasePool := (.leaf ⟨((-1445, -2720, 3740), (-4576,
    275, -1568), (668, -4000,
    -2651)), 2, 2, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0067 : BasePool := (.leaf ⟨((2725, 4000, -220), (3808,
    -2669, -1360), (-1244, 592,
    -4645)), 2, 4, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0068 : BasePool := (.node gPool1p52_pool52_part_0066
    gPool1p52_pool52_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0069 : BasePool := (.node gPool1p52_pool52_part_0065
    gPool1p52_pool52_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0070 : BasePool := (.leaf ⟨((283, -4244, -2320), (-4756,
    -667, 640),
    (-880, 2240, -4205)), 2, 4, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0071 : BasePool := (.leaf ⟨((1253, -4496, -1300), (2704,
    -403, 4000), (-3820,
    -1760, 2405)), 3, 1, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0072 : BasePool := (.node gPool1p52_pool52_part_0070
    gPool1p52_pool52_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0073 : BasePool := (.leaf ⟨((-1883, 1856, -4060), (1856,
    4333, 1120), (4060,
    -1120, -2395)), 4, 1, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0074 : BasePool := (.leaf ⟨((-1309, 2788, -3740), (-4660,
    -605, 1180), (212, 3916,
    2845)), 4, 1, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0075 : BasePool := (.node gPool1p52_pool52_part_0073
    gPool1p52_pool52_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0076 : BasePool := (.node gPool1p52_pool52_part_0072
    gPool1p52_pool52_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0077 : BasePool := (.node gPool1p52_pool52_part_0069
    gPool1p52_pool52_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0078 : BasePool := (.leaf ⟨((-4643, -1300, 476), (1180,
    -2845,
    3740), (-724, 3700, 3043)), 4, 2, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0079 : BasePool := (.leaf ⟨((1309, -3740, -2788), (-2380,
    1955, -3740),
    (4012, 2380, -1309)), 2, 2, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0080 : BasePool := (.node gPool1p52_pool52_part_0078
    gPool1p52_pool52_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0081 : BasePool := (.leaf ⟨((3451, -2168, 2620), (-3400,
    -2125,
    2720), (-68, -3776, -3035)), 1, 4, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0082 : BasePool := (.leaf ⟨((1285, 4520, 1180), (4216,
    -595,
    -2312),
    (-2012, 1640, -4091)), 3, 2, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0083 : BasePool := (.node gPool1p52_pool52_part_0081
    gPool1p52_pool52_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0084 : BasePool := (.node gPool1p52_pool52_part_0080
    gPool1p52_pool52_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0085 : BasePool := (.leaf ⟨((2125, -1720, -4000), (136,
    4475, -1852), (4352, 700, 2011)), 4, 2, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0086 : BasePool := (.leaf ⟨((595, 4600, -1400), (4760,
    -763,
    -484), (-680, -1316, -4613)), 1, 5, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0087 : BasePool := (.node gPool1p52_pool52_part_0085
    gPool1p52_pool52_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0088 : BasePool := (.leaf ⟨((-1445, 1564, -4352), (2020,
    4315, 880), (4160, -1552, -1939)), 1, 6, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0089 : BasePool := (.leaf ⟨((2245, -1880, 3860), (2296,
    -3155,
    -2872), (3628, 3160, -571)), 2, 2, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0090 : BasePool := (.node gPool1p52_pool52_part_0088
    gPool1p52_pool52_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0091 : BasePool := (.node gPool1p52_pool52_part_0087
    gPool1p52_pool52_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0092 : BasePool := (.node gPool1p52_pool52_part_0084
    gPool1p52_pool52_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0093 : BasePool := (.node gPool1p52_pool52_part_0077
    gPool1p52_pool52_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0094 : BasePool := (.leaf ⟨((-1123,
    -4364, -1780), (-1636, 2077, -4060), (4420, -340, -1955)), 3, 1, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0095 : BasePool := (.leaf ⟨((1309, 1988,
    4220), (-2380, -3485, 2380), (4012, -2716, 35)), 4, 4, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0096 : BasePool := (.node gPool1p52_pool52_part_0094
    gPool1p52_pool52_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0097 : BasePool := (.leaf ⟨((-4091, 2588,
    200), (740, 805, 4720), (2488, 4016, -1075)), 4, 4, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0098 : BasePool := (.leaf ⟨((349, -980, 4732),
    (-3332, -3485, -476), (3500, -3220, -925)), 1, 2, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0099 : BasePool := (.node gPool1p52_pool52_part_0097
    gPool1p52_pool52_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0100 : BasePool := (.node gPool1p52_pool52_part_0096
    gPool1p52_pool52_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0101 : BasePool := (.leaf ⟨((-2309,
    3640, 2212), (1288, 2995, -3584), (-4060, -1120, -2395)), 1, 3, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0102 : BasePool := (.leaf ⟨((-2483, -56,
    -4160), (-1144, 4667, 620), (4000, 1300, -2405)), 1, 4, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0103 : BasePool := (.node gPool1p52_pool52_part_0101
    gPool1p52_pool52_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0104 : BasePool := (.leaf ⟨((-2125, -136,
    4352), (4280, -955, 2060), (800, 4748, 539)), 1, 5, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0105 : BasePool := (.leaf ⟨((-355, -340, 4820),
    (-1540, -4573, -436), (4580, -1564, 227)), 1, 6, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0106 : BasePool := (.node gPool1p52_pool52_part_0104
    gPool1p52_pool52_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0107 : BasePool := (.node gPool1p52_pool52_part_0103
    gPool1p52_pool52_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0108 : BasePool := (.node gPool1p52_pool52_part_0100
    gPool1p52_pool52_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0109 : BasePool := (.leaf ⟨((1075, -200, -4720), (2488,
    -4091, 740), (-4016, -2588, -805)), 2, 1, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0110 : BasePool := (.leaf ⟨((-1459, -4000, -2312), (4288,
    -2075, 884), (-1720, -1780, 4165)), 2, 2, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0111 : BasePool := (.node gPool1p52_pool52_part_0109
    gPool1p52_pool52_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0112 : BasePool := (.leaf ⟨((-1115, 1120, 4580), (256,
    -4685, 1208), (4708, 520, 1019)), 2, 2, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0113 : BasePool := (.leaf ⟨((1459, -2312, -4000), (1720,
    4165, -1780), (4288, -884, 2075)), 2, 4, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0114 : BasePool := (.node gPool1p52_pool52_part_0112
    gPool1p52_pool52_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0115 : BasePool := (.node gPool1p52_pool52_part_0111
    gPool1p52_pool52_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0116 : BasePool := (.leaf ⟨((-1123, 4364, 1780), (1636,
    2077, -4060), (-4420, -340, -1955)), 2, 4, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0117 : BasePool := (.leaf ⟨((-2963, 1984, -3280), (-3584,
    37, 3260), (1360, 4420, 1445)), 2, 4, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0118 : BasePool := (.node gPool1p52_pool52_part_0116
    gPool1p52_pool52_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0119 : BasePool := (.leaf ⟨((3365, -2720, 2180), (1024,
    -2125, -4232), (3332, 3400, -901)), 3, 3, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0120 : BasePool := (.leaf ⟨((989, -2300, 4148), (2452,
    3875,
    1564), (-4060, 1780, 1955)), 3, 3, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0121 : BasePool := (.node gPool1p52_pool52_part_0119
    gPool1p52_pool52_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0122 : BasePool := (.node gPool1p52_pool52_part_0118
    gPool1p52_pool52_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0123 : BasePool := (.node gPool1p52_pool52_part_0115
    gPool1p52_pool52_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0124 : BasePool := (.node gPool1p52_pool52_part_0108
    gPool1p52_pool52_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0125 : BasePool := (.node gPool1p52_pool52_part_0093
    gPool1p52_pool52_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0126 : BasePool := (.node gPool1p52_pool52_part_0062
    gPool1p52_pool52_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0127 : BasePool := (.leaf ⟨((-2461, 2020, -3652), (-3148,
    1885, 3164), (2740,
    3980, 355)), 3, 3, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0128 : BasePool := (.leaf ⟨((2725, -220, 4000), (-1244,
    -4645, 592), (3808, -1360,
    -2669)), 3, 3, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0129 : BasePool := (.node gPool1p52_pool52_part_0127
    gPool1p52_pool52_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0130 : BasePool := (.leaf ⟨((-1741, -4520, -112), (3112,
    -1285, 3484), (-3280,
    1180, 3365)), 3, 3, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0131 : BasePool := (.leaf ⟨((-2555, -4060, -680), (3620,
    -2597, 1904), (-1960, 496,
    4403)), 3, 5, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0132 : BasePool := (.node gPool1p52_pool52_part_0130
    gPool1p52_pool52_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0133 : BasePool := (.node gPool1p52_pool52_part_0129
    gPool1p52_pool52_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0134 : BasePool := (.leaf ⟨((-1715, 2456, 3808), (-680,
    -4165, 2380),
    (4480, 308, 1819)), 3, 5, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0135 : BasePool := (.leaf ⟨((-2395, 1540, -3920), (3332,
    3451, -680), (2576,
    -3032, -2765)), 4, 1, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0136 : BasePool := (.node gPool1p52_pool52_part_0134
    gPool1p52_pool52_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0137 : BasePool := (.leaf ⟨((-2011, 1852, 4000), (-700,
    -4475, 1720), (4352,
    136, 2125)), 4, 1, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0138 : BasePool := (.leaf ⟨((733, -2380, -4156), (4420,
    1955, -340), (1844, -3740,
    2467)), 4, 2, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0139 : BasePool := (.node gPool1p52_pool52_part_0137
    gPool1p52_pool52_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0140 : BasePool := (.node gPool1p52_pool52_part_0136
    gPool1p52_pool52_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0141 : BasePool := (.node gPool1p52_pool52_part_0133
    gPool1p52_pool52_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0142 : BasePool := (.leaf ⟨((1253, 3820, 2704), (-1300,
    -2405,
    4000), (4496, -1760, 403)), 4, 2, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0143 : BasePool := (.leaf ⟨((-355, -4532, -1676), (1540,
    -1699, 4268),
    (-4580, -220, 1565)), 4, 5, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0144 : BasePool := (.node gPool1p52_pool52_part_0142
    gPool1p52_pool52_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0145 : BasePool := (.leaf ⟨((3995, -1904, 1972), (-80,
    -3565, -3280),
    (2740, 2672, -2971)), 4, 6, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0146 : BasePool := (.leaf ⟨((-3355, -1360, -3220), (368,
    4301, -2200), (3476,
    -1768, -2875)), 1, 4, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0147 : BasePool := (.node gPool1p52_pool52_part_0145
    gPool1p52_pool52_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0148 : BasePool := (.node gPool1p52_pool52_part_0144
    gPool1p52_pool52_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0149 : BasePool := (.leaf ⟨((3565, -3280, -80), (-2672,
    -2971,
    2740), (-1904, -1972, -3995)), 3, 1, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0150 : BasePool := (.leaf ⟨((2405, -2000, -3700), (-1360,
    -4403,
    1496), (-3980, 296, -2747)), 3, 5, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0151 : BasePool := (.node gPool1p52_pool52_part_0149
    gPool1p52_pool52_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0152 : BasePool := (.leaf ⟨((-3155, 1880, -3160), (-3400,
    -3077, 1564), (-1400, 3236, 3323)), 4, 5, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0153 : BasePool := (.leaf ⟨((-3475, -3280, 800), (3376,
    -3365,
    868), (-32, 1180, 4699)), 1, 2, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0154 : BasePool := (.node gPool1p52_pool52_part_0152
    gPool1p52_pool52_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0155 : BasePool := (.node gPool1p52_pool52_part_0151
    gPool1p52_pool52_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0156 : BasePool := (.node gPool1p52_pool52_part_0148
    gPool1p52_pool52_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0157 : BasePool := (.node gPool1p52_pool52_part_0141
    gPool1p52_pool52_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0158 : BasePool := (.leaf ⟨((-1307, 2740,
    -3776), (-4660, -955, 920), (-224, 3880, 2893)), 1, 2, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0159 : BasePool := (.leaf ⟨((733, 2380, 4156),
    (-4420, 1955, -340), (-1844, -3740, 2467)), 1, 3, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0160 : BasePool := (.node gPool1p52_pool52_part_0158
    gPool1p52_pool52_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0161 : BasePool := (.leaf ⟨((-3155, -392,
    -3656), (3560, -1531, -2908), (-920, -4580, 1285)), 1, 5, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0162 : BasePool := (.leaf ⟨((-3355, 404,
    -3472), (620, 4805, -40), (3440, -472, -3379)), 1, 6, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0163 : BasePool := (.node gPool1p52_pool52_part_0161
    gPool1p52_pool52_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0164 : BasePool := (.node gPool1p52_pool52_part_0160
    gPool1p52_pool52_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0165 : BasePool := (.leaf ⟨((595,
    680, -4760), (56, 4795, 692), (4808, -140, 581)), 3, 3, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0166 : BasePool := (.leaf ⟨((2765, -2576, 3032),
    (3920, 2395, -1540), (-680, 3332, 3451)), 3, 5, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0167 : BasePool := (.node gPool1p52_pool52_part_0165
    gPool1p52_pool52_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0168 : BasePool := (.leaf ⟨((-4027, -1736,
    -2060), (2264, -173, -4280), (1460, -4520, 955)), 4, 1, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0169 : BasePool := (.leaf ⟨((-3323, 1400, 3236),
    (3160, 3155, 1880), (-1564, 3400, -3077)), 4, 2, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0170 : BasePool := (.node gPool1p52_pool52_part_0168
    gPool1p52_pool52_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0171 : BasePool := (.node gPool1p52_pool52_part_0167
    gPool1p52_pool52_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0172 : BasePool := (.node gPool1p52_pool52_part_0164
    gPool1p52_pool52_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0173 : BasePool := (.leaf ⟨((955, 1460, 4520), (-3532,
    3301,
    -320), (-3176, -3232, 1715)), 4, 4, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0174 : BasePool := (.leaf ⟨((35,
    1484, -4612), (-4220, 2275, 700), (2380, 4012, 1309)), 1, 6, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0175 : BasePool := (.node gPool1p52_pool52_part_0173
    gPool1p52_pool52_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0176 : BasePool := (.leaf ⟨((-355,
    -3164, 3652), (-3980, -1885, -2020), (2740, -3148, -2461)), 4, 6, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0177 : BasePool := (.leaf ⟨((205,
    -880, 4760), (80, -4763, -884), (4840, 116, -187)), 4, 5, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0178 : BasePool := (.node gPool1p52_pool52_part_0176
    gPool1p52_pool52_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0179 : BasePool := (.node gPool1p52_pool52_part_0175
    gPool1p52_pool52_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0180 : BasePool := (.leaf ⟨((-3155, 3400, -1400), (3560,
    2363, -2284), (-920, -2516, -4037)), 1, 6, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0181 : BasePool := (.leaf ⟨((-2995, -1120, -3640),
    (-2240,
    -3227, 2836), (-3080, 3436, 1477)), 1, 6, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0182 : BasePool := (.node gPool1p52_pool52_part_0180
    gPool1p52_pool52_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0183 : BasePool := (.leaf ⟨((-355, 3164, -3652), (3980,
    -1885, -2020), (-2740, -3148, -2461)), 1, 6, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0184 : BasePool := (.leaf ⟨((-1955, 2380, 3740), (2180,
    -3043, 3076), (3860, 2924, 157)), 2, 5, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0185 : BasePool := (.node gPool1p52_pool52_part_0183
    gPool1p52_pool52_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0186 : BasePool := (.node gPool1p52_pool52_part_0182
    gPool1p52_pool52_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0187 : BasePool := (.node gPool1p52_pool52_part_0179
    gPool1p52_pool52_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0188 : BasePool := (.node gPool1p52_pool52_part_0172
    gPool1p52_pool52_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0189 : BasePool := (.node gPool1p52_pool52_part_0157
    gPool1p52_pool52_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0190 : BasePool := (.leaf ⟨((-1915, 584, -4412), (-4280,
    1075, 2000), (1220,
    4688, 91)), 2, 6, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0191 : BasePool := (.leaf ⟨((635, -4312, 2116), (-1880,
    1741, 4112), (-4420, -1360,
    -1445)), 2, 6, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0192 : BasePool := (.node gPool1p52_pool52_part_0190
    gPool1p52_pool52_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0193 : BasePool := (.leaf ⟨((101, -2732, 4000), (340,
    3995,
    2720), (-4832, 224,
    275)), 4, 1, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0194 : BasePool := (.leaf ⟨((1243, 740, -4624), (-4580,
    -805, -1360), (-976, 4720, 493)), 4,
    3, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0195 : BasePool := (.node gPool1p52_pool52_part_0193
    gPool1p52_pool52_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0196 : BasePool := (.node gPool1p52_pool52_part_0192
    gPool1p52_pool52_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0197 : BasePool := (.leaf ⟨((-221, 1972, 4420), (4100,
    -2275, 1220), (2572, 3796,
    -1565)), 1, 1, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0198 : BasePool := (.leaf ⟨((-595, -3400, 3400), (-4520,
    -773, -1564), (1640, -3364,
    -3077)), 2, 5, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0199 : BasePool := (.node gPool1p52_pool52_part_0197
    gPool1p52_pool52_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0200 : BasePool := (.leaf ⟨((-1915, -4072, -1796),
    (-4280,
    2221, -472), (1220,
    1400, -4475)), 2, 5, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0201 : BasePool := (.leaf ⟨((1885, -772, -4396), (-620,
    -4771, 572), (-4420, 340,
    -1955)), 4, 5, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0202 : BasePool := (.node gPool1p52_pool52_part_0200
    gPool1p52_pool52_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0203 : BasePool := (.node gPool1p52_pool52_part_0199
    gPool1p52_pool52_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0204 : BasePool := (.node gPool1p52_pool52_part_0196
    gPool1p52_pool52_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0205 : BasePool := (.leaf ⟨((2333, -4060, -1244), (2740,
    355,
    3980), (-3244, -2620, 2467)), 2, 3, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0206 : BasePool := (.leaf ⟨((-2851, -620, 3868), (868,
    -4765, -124),
    (3820, 620, 2915)), 4, 3, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0207 : BasePool := (.node gPool1p52_pool52_part_0205
    gPool1p52_pool52_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0208 : BasePool := (.leaf ⟨((2245, 4280, -340), (-1960,
    1363, 4216),
    (3820, -1816, 2363)), 4, 6, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0209 : BasePool := (.leaf ⟨((-1983, -3906, 2070), (4410,
    -1905, 630), (306,
    2142, 4335)), 0, 4, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0210 : BasePool := (.node gPool1p52_pool52_part_0208
    gPool1p52_pool52_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0211 : BasePool := (.node gPool1p52_pool52_part_0207
    gPool1p52_pool52_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0212 : BasePool := (.leaf ⟨((925, 3220, -3500), (476,
    3485,
    3332),
    (4732, -980, 349)), 1, 3, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0213 : BasePool := (.leaf ⟨((-901, -1432, -4540), (-4760,
    205, 880), (-68,
    4624, -1445)), 1, 4, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0214 : BasePool := (.node gPool1p52_pool52_part_0212
    gPool1p52_pool52_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0215 : BasePool := (.leaf ⟨((2467, 340, -4156), (-3740,
    -1955, -2380),
    (-1844, 4420, -733)), 2, 3, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0216 : BasePool := (.leaf ⟨((5, 3080, -3740), (1144,
    -3635,
    -2992), (-4708,
    -880, -731)), 2, 3, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0217 : BasePool := (.node gPool1p52_pool52_part_0215
    gPool1p52_pool52_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0218 : BasePool := (.node gPool1p52_pool52_part_0214
    gPool1p52_pool52_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0219 : BasePool := (.node gPool1p52_pool52_part_0211
    gPool1p52_pool52_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0220 : BasePool := (.node gPool1p52_pool52_part_0204
    gPool1p52_pool52_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0221 : BasePool := (.leaf ⟨((-221, -1972, -4420),
    (-4100, -2275, 1220), (-2572, 3796, -1565)), 4, 4, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0222 : BasePool := (.leaf ⟨((-595, -2840, 3880),
    (-2312, -3259, -2740), (4216, -2188, -955)), 4, 4, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0223 : BasePool := (.node gPool1p52_pool52_part_0221
    gPool1p52_pool52_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0224 : BasePool := (.leaf ⟨((-2275, 2956,
    -3092), (1220, 3805, 2740), (4100, 508, -2531)), 4, 5, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0225 : BasePool := (.leaf ⟨((-355, 1540, -4580),
    (340, -4573, -1564), (-4820, -436, 227)), 4, 5, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0226 : BasePool := (.node gPool1p52_pool52_part_0224
    gPool1p52_pool52_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0227 : BasePool := (.node gPool1p52_pool52_part_0223
    gPool1p52_pool52_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0228 : BasePool := (.leaf ⟨((-2555, -868,
    -4024), (4060, 251, -2632), (680, -4760, 595)), 4, 5, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0229 : BasePool := (.leaf ⟨((-955, 3532, -3176),
    (1460, 3301, 3232), (4520, -320, -1715)), 4, 6, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0230 : BasePool := (.node gPool1p52_pool52_part_0228
    gPool1p52_pool52_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0231 : BasePool := (.leaf ⟨((901, -3332, 3400),
    (-2300, 2725, 3280), (-4168, -2224, -1075)), 1, 1, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0232 : BasePool := (.leaf ⟨((3077, -2980, 2264),
    (3740, 2555, -1720), (-136, 2840, 3923)), 1, 3, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0233 : BasePool := (.node gPool1p52_pool52_part_0231
    gPool1p52_pool52_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0234 : BasePool := (.node gPool1p52_pool52_part_0230
    gPool1p52_pool52_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0235 : BasePool := (.node gPool1p52_pool52_part_0227
    gPool1p52_pool52_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0236 : BasePool := (.leaf ⟨((2275, 2548, -3436), (700,
    -4061, -2548), (-4220, 700, -2275)), 2, 5, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0237 : BasePool := (.leaf ⟨((3155, 520, 3640), (3224,
    1915,
    -3068), (-1768, 4420, 901)), 4, 2, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0238 : BasePool := (.node gPool1p52_pool52_part_0236
    gPool1p52_pool52_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0239 : BasePool := (.leaf ⟨((-221, -340, -4828), (-4828,
    355, 196), (340, 4820, -355)), 4, 2, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0240 : BasePool := (.leaf ⟨((2309,
    4060, 1288), (2212, -2395, 3584), (3640, -1120, -2995)), 4, 3, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0241 : BasePool := (.node gPool1p52_pool52_part_0239
    gPool1p52_pool52_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0242 : BasePool := (.node gPool1p52_pool52_part_0238
    gPool1p52_pool52_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0243 : BasePool := (.leaf ⟨((-4165, -2420, 520), (-884,
    2405, 4112), (-2312, 3440, -2509)), 4, 3, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0244 : BasePool := (.leaf ⟨((3245, 3560, -520), (-3272,
    2629, -2420), (-1496, 1972, 4165)), 1, 1, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0245 : BasePool := (.node gPool1p52_pool52_part_0243
    gPool1p52_pool52_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0246 : BasePool := (.leaf ⟨((-4165, -2380, 680), (-2444,
    4165, -392), (-392, -680, -4781)), 1, 2, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0247 : BasePool := (.leaf ⟨((845,
    -4480, 1640), (-4000, -1573, -2236), (2600, -964, -3973)), 1, 6, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0248 : BasePool := (.node gPool1p52_pool52_part_0246
    gPool1p52_pool52_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0249 : BasePool := (.node gPool1p52_pool52_part_0245
    gPool1p52_pool52_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0250 : BasePool := (.node gPool1p52_pool52_part_0242
    gPool1p52_pool52_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0251 : BasePool := (.node gPool1p52_pool52_part_0235
    gPool1p52_pool52_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0252 : BasePool := (.node gPool1p52_pool52_part_0220
    gPool1p52_pool52_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0253 : BasePool := (.node gPool1p52_pool52_part_0189
    gPool1p52_pool52_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0254 : BasePool := (.node gPool1p52_pool52_part_0126
    gPool1p52_pool52_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0255 : BasePool := (.leaf ⟨((-901, 4540, -1432), (68,
    -1445,
    -4624), (-4760,
    -880, 205)), 3, 3, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0256 : BasePool := (.leaf ⟨((-3859, -320, 2912), (-1088,
    -4315, -1916), (2720, -2180,
    3365)), 3, 3, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0257 : BasePool := (.node gPool1p52_pool52_part_0255
    gPool1p52_pool52_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0258 : BasePool := (.leaf ⟨((-35, 4580, -1580), (-628,
    -1571, -4540), (-4804, 172,
    605)), 3, 4, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0259 : BasePool := (.leaf ⟨((-4301, 368, 2200), (-1360,
    3355, -3220), (-1768, -3476,
    -2875)), 3, 4, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0260 : BasePool := (.node gPool1p52_pool52_part_0258
    gPool1p52_pool52_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0261 : BasePool := (.node gPool1p52_pool52_part_0257
    gPool1p52_pool52_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0262 : BasePool := (.leaf ⟨((-1819, 3892, -2240), (2380,
    2885, 3080),
    (3808, 56, -2995)), 4, 4, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0263 : BasePool := (.leaf ⟨((4205, -1904, -1472), (2320,
    3995, 1460), (640,
    -1972, 4379)), 4, 5, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0264 : BasePool := (.node gPool1p52_pool52_part_0262
    gPool1p52_pool52_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0265 : BasePool := (.leaf ⟨((205, 488, -4816), (-4840,
    -59,
    -212), (-80,
    4820, 485)), 4, 5, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0266 : BasePool := (.leaf ⟨((3805, 2588, -1516), (-1460,
    -541, -4588), (-2620, 4060,
    355)), 4, 5, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0267 : BasePool := (.node gPool1p52_pool52_part_0265
    gPool1p52_pool52_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0268 : BasePool := (.node gPool1p52_pool52_part_0264
    gPool1p52_pool52_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0269 : BasePool := (.node gPool1p52_pool52_part_0261
    gPool1p52_pool52_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0270 : BasePool := (.leaf ⟨((1285, 4216, -2012), (-4520,
    595,
    -1640), (-1180, 2312, 4091)), 1, 5, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0271 : BasePool := (.leaf ⟨((3227, 1120, -3436), (2240,
    2995, 3080),
    (2836, -3640, 1477)), 3, 3, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0272 : BasePool := (.node gPool1p52_pool52_part_0270
    gPool1p52_pool52_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0273 : BasePool := (.leaf ⟨((2875, -1768, 3476), (2200,
    4301, 368),
    (-3220, 1360, 3355)), 4, 5, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0274 : BasePool := (.leaf ⟨((3155, -1400, -3400), (3400,
    -595, 3400), (-1400,
    -4600, 595)), 3, 0, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0275 : BasePool := (.node gPool1p52_pool52_part_0273
    gPool1p52_pool52_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0276 : BasePool := (.node gPool1p52_pool52_part_0272
    gPool1p52_pool52_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0277 : BasePool := (.leaf ⟨((-3379, -40, -3472), (-472,
    4805, 404),
    (3440, 620, -3355)), 1, 2, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0278 : BasePool := (.leaf ⟨((4435, -296, -1928), (520,
    4795,
    460), (1880,
    -628, 4421)), 1, 5, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0279 : BasePool := (.node gPool1p52_pool52_part_0277
    gPool1p52_pool52_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0280 : BasePool := (.leaf ⟨((1445, 2020, -4160), (-1564,
    4315, 1552), (4352,
    880, 1939)), 4, 3, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0281 : BasePool := (.leaf ⟨((355, 2620, 4060), (1516,
    3805,
    -2588), (-4588, 1460,
    -541)), 1, 3, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0282 : BasePool := (.node gPool1p52_pool52_part_0280
    gPool1p52_pool52_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0283 : BasePool := (.node gPool1p52_pool52_part_0279
    gPool1p52_pool52_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0284 : BasePool := (.node gPool1p52_pool52_part_0276
    gPool1p52_pool52_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0285 : BasePool := (.node gPool1p52_pool52_part_0269
    gPool1p52_pool52_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0286 : BasePool := (.leaf ⟨((-4475, 700, 1720), (-1852,
    -2011, -4000), (136, -4352, 2125)), 1, 1, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0287 : BasePool := (.leaf ⟨((-4315, 320, 2180), (-1088,
    3859,
    -2720), (-1916, -2912, -3365)), 1, 4, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0288 : BasePool := (.node gPool1p52_pool52_part_0286
    gPool1p52_pool52_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0289 : BasePool := (.leaf ⟨((901, -4760, 68), (4568, 845,
    -1376), (1340, 320, 4645)), 2, 2, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0290 : BasePool := (.leaf ⟨((205, -2840, 3920), (-2152,
    3461, 2620),
    (-4336, -1852, -1115)), 2, 4, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0291 : BasePool := (.node gPool1p52_pool52_part_0289
    gPool1p52_pool52_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0292 : BasePool := (.node gPool1p52_pool52_part_0288
    gPool1p52_pool52_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0293 : BasePool := (.leaf ⟨((-2125, 4216, 1088), (-1720,
    -1925, 4100), (4000, 1412, 2341)), 3, 5, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0294 : BasePool := (.leaf ⟨((1285, -4216, -2012), (4520,
    595,
    1640), (-1180, -2312, 4091)), 3, 6, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0295 : BasePool := (.node gPool1p52_pool52_part_0293
    gPool1p52_pool52_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0296 : BasePool := (.leaf ⟨((989, 4060, 2452), (4148,
    -1955,
    1564), (2300, 1780, -3875)), 4, 2, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0297 : BasePool := (.leaf ⟨((845, -320, -4760), (4000,
    -2587, 884),
    (-2600, -4084, -187)), 4, 5, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0298 : BasePool := (.node gPool1p52_pool52_part_0296
    gPool1p52_pool52_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0299 : BasePool := (.node gPool1p52_pool52_part_0295
    gPool1p52_pool52_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0300 : BasePool := (.node gPool1p52_pool52_part_0292
    gPool1p52_pool52_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0301 : BasePool := (.leaf ⟨((-275, 224, 4832),
    (-2720, 3995, -340), (-4000, -2732, -101)), 4, 5, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0302 : BasePool := (.leaf ⟨((355, -4588, -1516),
    (4060, -541, 2588), (-2620, -1460, 3805)), 4, 6, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0303 : BasePool := (.node gPool1p52_pool52_part_0301
    gPool1p52_pool52_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0304 : BasePool := (.leaf ⟨((4195, 2380, 460),
    (-1564, 1955, 4148), (1852, -3740, 2461)), 1, 2, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0305 : BasePool := (.leaf ⟨((1285, 3112, -3484), (-4520,
    1741, -112), (1180, 3280, 3365)), 2, 5, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0306 : BasePool := (.node gPool1p52_pool52_part_0304
    gPool1p52_pool52_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0307 : BasePool := (.node gPool1p52_pool52_part_0303
    gPool1p52_pool52_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0308 : BasePool := (.leaf ⟨((955, -1460, -4520),
    (3532, 3301, -320), (3176, -3232, 1715)), 1, 1, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0309 : BasePool := (.leaf ⟨((-4195, 1340, -2020), (1108,
    -2531, -3980), (-2156, -3908, 1885)), 1, 1, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0310 : BasePool := (.node gPool1p52_pool52_part_0308
    gPool1p52_pool52_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0311 : BasePool := (.leaf ⟨((-2075, 4000, 1780),
    (-352, 1811, -4480), (-4364, -2048, -485)), 1, 4, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0312 : BasePool := (.leaf ⟨((1955, 340, -4420), (340,
    4805, 520), (4420, -520, 1915)), 3, 0, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0313 : BasePool := (.node gPool1p52_pool52_part_0311
    gPool1p52_pool52_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0314 : BasePool := (.node gPool1p52_pool52_part_0310
    gPool1p52_pool52_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0315 : BasePool := (.node gPool1p52_pool52_part_0307
    gPool1p52_pool52_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0316 : BasePool := (.node gPool1p52_pool52_part_0300
    gPool1p52_pool52_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0317 : BasePool := (.node gPool1p52_pool52_part_0285
    gPool1p52_pool52_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0318 : BasePool := (.leaf ⟨((-2765, -680, 3920), (1624,
    4165, 1868), (-3632, 2380, -2149)), 2, 3, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0319 : BasePool := (.leaf ⟨((2629, -3272, -2420), (3560,
    3245, -520), (1972, -1496, 4165)), 1, 4, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0320 : BasePool := (.node gPool1p52_pool52_part_0318
    gPool1p52_pool52_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0321 : BasePool := (.leaf ⟨((-1477, 680, 4564), (4600,
    595,
    1400), (-364, 4760, -827)), 2, 2, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0322 : BasePool := (.leaf ⟨((4765,
    -620, 620), (124, -2915, -3868), (868, 3820, -2851)), 2, 2, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0323 : BasePool := (.node gPool1p52_pool52_part_0321
    gPool1p52_pool52_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0324 : BasePool := (.node gPool1p52_pool52_part_0320
    gPool1p52_pool52_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0325 : BasePool := (.leaf ⟨((349, 4732, -980), (-3500,
    925,
    3220), (3332, 476, 3485)), 1, 1, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0326 : BasePool := (.leaf ⟨((-2747,
    3700, -1496), (3980, 2405, -1360), (-296, -2000, -4403)), 1, 2, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0327 : BasePool := (.node gPool1p52_pool52_part_0325
    gPool1p52_pool52_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0328 : BasePool := (.leaf ⟨((205,
    880, -4760), (-80, -4763, -884), (-4840, 116, -187)), 1, 5, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0329 : BasePool := (.leaf ⟨((1885, 1972,
    -4004), (4420, -221, 1972), (620, -4420, -1885)), 1, 5, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0330 : BasePool := (.node gPool1p52_pool52_part_0328
    gPool1p52_pool52_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0331 : BasePool := (.node gPool1p52_pool52_part_0327
    gPool1p52_pool52_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0332 : BasePool := (.node gPool1p52_pool52_part_0324
    gPool1p52_pool52_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0333 : BasePool := (.leaf ⟨((187, 4216, -2380), (-4616,
    -563, -1360), (-1460, 2320, 3995)), 2, 1, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0334 : BasePool := (.leaf ⟨((-3301, -320, -3532), (-3232,
    -1715, 3176), (-1460, 4520, 955)), 3, 3, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0335 : BasePool := (.node gPool1p52_pool52_part_0333
    gPool1p52_pool52_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0336 : BasePool := (.leaf ⟨((1019, -4580, 1208), (4708,
    1115, 256), (-520, 1120, 4685)), 3, 3, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0337 : BasePool := (.leaf ⟨((-1955, -2380, -3740),
    (-2180,
    -3043, 3076), (-3860, 2924, 157)), 3, 5, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0338 : BasePool := (.node gPool1p52_pool52_part_0336
    gPool1p52_pool52_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0339 : BasePool := (.node gPool1p52_pool52_part_0335
    gPool1p52_pool52_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0340 : BasePool := (.leaf ⟨((4403, 1496, 1360), (1496,
    -4603, 220), (1360, 220, -4645)), 2, 4, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0341 : BasePool := (.leaf ⟨((-4435, 1720, 920), (1192,
    581,
    4660), (1544, 4492, -955)), 3, 1, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0342 : BasePool := (.node gPool1p52_pool52_part_0340
    gPool1p52_pool52_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0343 : BasePool := (.leaf ⟨((4205, -2240, -880), (-2048,
    -4261, 1060), (-1264, -548, -4645)), 3, 4, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0344 : BasePool := (.leaf ⟨((-955, 1460, -4520), (-3532,
    -3301, -320), (-3176, 3232, 1715)), 2, 1, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0345 : BasePool := (.node gPool1p52_pool52_part_0343
    gPool1p52_pool52_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0346 : BasePool := (.node gPool1p52_pool52_part_0342
    gPool1p52_pool52_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0347 : BasePool := (.node gPool1p52_pool52_part_0339
    gPool1p52_pool52_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0348 : BasePool := (.node gPool1p52_pool52_part_0332
    gPool1p52_pool52_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0349 : BasePool := (.leaf ⟨((4709, 812, -800), (-340,
    -2245,
    -4280), (-1088, 4216, -2125)),
    2, 1, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0350 : BasePool := (.leaf ⟨((-4645, -1264, -548), (880,
    -4205, 2240), (-1060, 2048, 4261)), 2, 6,
    9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0351 : BasePool := (.node gPool1p52_pool52_part_0349
    gPool1p52_pool52_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0352 : BasePool := (.leaf ⟨((4037, 1400, 2284), (-920,
    -3155, 3560), (2516, -3400, -2363)), 2, 3,
    8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0353 : BasePool := (.leaf ⟨((-1507, 3476, -3020), (476,
    -3043, -3740), (-4580, -1460, 605)), 2, 4, 15,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0354 : BasePool := (.node gPool1p52_pool52_part_0352
    gPool1p52_pool52_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0355 : BasePool := (.node gPool1p52_pool52_part_0351
    gPool1p52_pool52_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0356 : BasePool := (.leaf ⟨((3589, 2552, 2020), (3080,
    -3635, -880), (1052, 1936, -4315)),
    3, 1, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0357 : BasePool := (.leaf ⟨((4453, 140, 1904), (140,
    4795,
    -680), (-1904, 680, 4403)), 4, 2, 1,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0358 : BasePool := (.node gPool1p52_pool52_part_0356
    gPool1p52_pool52_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0359 : BasePool := (.leaf ⟨((595, 680, 4760), (56, 4795,
    -692), (-4808, 140, 581)), 4, 2, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0360 : BasePool := (.leaf ⟨((4165, 2444, -392), (2380,
    -4165, -680), (-680, 392, -4781)), 3, 6, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0361 : BasePool := (.node gPool1p52_pool52_part_0359
    gPool1p52_pool52_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0362 : BasePool := (.node gPool1p52_pool52_part_0358
    gPool1p52_pool52_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0363 : BasePool := (.node gPool1p52_pool52_part_0355
    gPool1p52_pool52_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0364 : BasePool := (.leaf ⟨((-2669, -1360, -3808), (-592,
    4645, -1244), (4000, -220,
    -2725)), 4, 3, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0365 : BasePool := (.leaf ⟨((1445, -2020, 4160), (1564,
    4315, 1552), (-4352, 880, 1939)),
    1, 2, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0366 : BasePool := (.node gPool1p52_pool52_part_0364
    gPool1p52_pool52_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0367 : BasePool := (.leaf ⟨((4403, -1360, -1496), (-2000,
    -2405, -3700), (296, 3980,
    -2747)), 2, 2, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0368 : BasePool := (.leaf ⟨((2845, 3700, -1300), (-3740,
    3043, 476), (1180, 724, 4643)), 2,
    6, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0369 : BasePool := (.node gPool1p52_pool52_part_0367
    gPool1p52_pool52_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0370 : BasePool := (.node gPool1p52_pool52_part_0366
    gPool1p52_pool52_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0371 : BasePool := (.leaf ⟨((4709, -812, 800), (340,
    -2245,
    -4280), (1088, 4216,
    -2125)), 3, 4, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0372 : BasePool := (.leaf ⟨((-4165, 1972, 1496), (-1780,
    -4421, 872), (1720, 200, 4525)),
    3, 5, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0373 : BasePool := (.node gPool1p52_pool52_part_0371
    gPool1p52_pool52_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0374 : BasePool := (.leaf ⟨((3365, -2912, 1916), (2720,
    3859, 1088), (-2180, 320, 4315)), 3,
    6, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0375 : BasePool := (.leaf ⟨((-4645, 1264, 548), (-880,
    -4205, 2240), (1060, 2048, 4261)), 3, 6, 16,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0376 : BasePool := (.node gPool1p52_pool52_part_0374
    gPool1p52_pool52_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0377 : BasePool := (.node gPool1p52_pool52_part_0373
    gPool1p52_pool52_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0378 : BasePool := (.node gPool1p52_pool52_part_0370
    gPool1p52_pool52_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0379 : BasePool := (.node gPool1p52_pool52_part_0363
    gPool1p52_pool52_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0380 : BasePool := (.node gPool1p52_pool52_part_0348
    gPool1p52_pool52_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0381 : BasePool := (.node gPool1p52_pool52_part_0317
    gPool1p52_pool52_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0382 : BasePool := (.leaf ⟨((4165, -1624, -1868), (680,
    -2765, 3920), (-2380, -3632, -2149)), 3, 6, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0383 : BasePool := (.leaf ⟨((1445, 2116, 4112), (4420,
    635,
    -1880), (-1360, 4312, -1741)), 3, 6, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0384 : BasePool := (.node gPool1p52_pool52_part_0382
    gPool1p52_pool52_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0385 : BasePool := (.leaf ⟨((4781, -392, -680), (-680,
    -4165, -2380), (-392, 2444, -4165)), 4, 1, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0386 : BasePool := (.leaf ⟨((989, 2452, 4060), (2300,
    -3875,
    1780), (4148, 1564, -1955)), 4, 1, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0387 : BasePool := (.node gPool1p52_pool52_part_0385
    gPool1p52_pool52_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0388 : BasePool := (.node gPool1p52_pool52_part_0384
    gPool1p52_pool52_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0389 : BasePool := (.leaf ⟨((-3995, -2560, 980),
    (-1088, -109, -4720), (2516, -4112, -485)), 4, 1, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0390 : BasePool := (.leaf ⟨((3661, 1400, -2848), (2248,
    1925, 3836), (2240, -4220, 805)), 4, 3, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0391 : BasePool := (.node gPool1p52_pool52_part_0389
    gPool1p52_pool52_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0392 : BasePool := (.leaf ⟨((901, 2180, 4232), (-3332,
    3365, -1024), (-3400, -2720, 2125)), 4, 3, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0393 : BasePool := (.leaf ⟨((3155, -3224, 1768), (-520,
    1915,
    4420), (-3640, -3068, 901)), 4, 5, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0394 : BasePool := (.node gPool1p52_pool52_part_0392
    gPool1p52_pool52_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0395 : BasePool := (.node gPool1p52_pool52_part_0391
    gPool1p52_pool52_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0396 : BasePool := (.node gPool1p52_pool52_part_0388
    gPool1p52_pool52_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0397 : BasePool := (.leaf ⟨((-3995, 1088,
    2516), (-2560, 109, -4112), (-980, -4720, 485)), 4, 6, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0398 : BasePool := (.leaf ⟨((1885, 1972, 4004),
    (4420, -221, -1972), (-620, 4420, -1885)), 2, 6, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0399 : BasePool := (.node gPool1p52_pool52_part_0397
    gPool1p52_pool52_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0400 : BasePool := (.leaf ⟨((187, 2380, -4216),
    (-1460, -3995, -2320), (-4616, 1360, 563)), 2, 3, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0401 : BasePool := (.leaf ⟨((541, -1460, 4588), (2588,
    -3805, -1516), (4060, 2620, 355)), 1, 2, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0402 : BasePool := (.node gPool1p52_pool52_part_0400
    gPool1p52_pool52_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0403 : BasePool := (.node gPool1p52_pool52_part_0399
    gPool1p52_pool52_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0404 : BasePool := (.leaf ⟨((3299, 340, -3532),
    (-3332, 1955, -2924), (1220, 4420, 1565)), 3, 3, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0405 : BasePool := (.leaf ⟨((-2075, -4288, -884), (4000,
    -1459, -2312), (1780, -1720, 4165)), 3, 5, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0406 : BasePool := (.node gPool1p52_pool52_part_0404
    gPool1p52_pool52_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0407 : BasePool := (.leaf ⟨((-2845, -212, 3916),
    (3740, 1309, 2788), (-1180, 4660, -605)), 4, 6, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0408 : BasePool := (.leaf ⟨((4709, -1120, 212), (1088,
    4685, 584), (-340, -520, 4805)), 1, 2, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0409 : BasePool := (.node gPool1p52_pool52_part_0407
    gPool1p52_pool52_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0410 : BasePool := (.node gPool1p52_pool52_part_0406
    gPool1p52_pool52_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0411 : BasePool := (.node gPool1p52_pool52_part_0403
    gPool1p52_pool52_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0412 : BasePool := (.node gPool1p52_pool52_part_0396
    gPool1p52_pool52_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0413 : BasePool := (.leaf ⟨((1115,
    -4580, -1120), (4708, 1019, 520), (-256, -1208, 4685)), 3, 1, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0414 : BasePool := (.leaf ⟨((-1309, 4220,
    1988), (-4012, 35, -2716), (-2380, -2380, 3485)), 1, 2, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0415 : BasePool := (.node gPool1p52_pool52_part_0413
    gPool1p52_pool52_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0416 : BasePool := (.leaf ⟨((4195, -2380,
    -460), (1564, 1955, 4148), (-1852, -3740, 2461)), 4, 3, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0417 : BasePool := (.leaf ⟨((-1915, -584, 4412),
    (4280, 1075, 2000), (-1220, 4688, 91)), 3, 6, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0418 : BasePool := (.node gPool1p52_pool52_part_0416
    gPool1p52_pool52_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0419 : BasePool := (.node gPool1p52_pool52_part_0415
    gPool1p52_pool52_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0420 : BasePool := (.leaf ⟨((-205, -80,
    4840), (-4816, -485, -212), (488, -4820, -59)), 4, 3, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0421 : BasePool := (.leaf ⟨((2149, -1868, 3920),
    (-2380, -4165, -680), (3632, -1624, -2765)), 2, 1, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0422 : BasePool := (.node gPool1p52_pool52_part_0420
    gPool1p52_pool52_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0423 : BasePool := (.leaf ⟨((-3643, 3176,
    -340), (2776, 2893, -2720), (-1580, -2240, -3995)), 1, 1, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0424 : BasePool := (.leaf ⟨((1133, -4480,
    -1456), (-2240, 805, -4220), (4144, 1660, -1883)), 1, 2, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0425 : BasePool := (.node gPool1p52_pool52_part_0423
    gPool1p52_pool52_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0426 : BasePool := (.node gPool1p52_pool52_part_0422
    gPool1p52_pool52_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0427 : BasePool := (.node gPool1p52_pool52_part_0419
    gPool1p52_pool52_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0428 : BasePool := (.leaf ⟨((605, -1180, -4660), (3916,
    2845, -212), (2788, -3740, 1309)), 1, 2, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0429 : BasePool := (.leaf ⟨((4781, 392, 680), (680,
    -4165,
    -2380), (392, 2444, -4165)), 1, 4, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0430 : BasePool := (.node gPool1p52_pool52_part_0428
    gPool1p52_pool52_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0431 : BasePool := (.leaf ⟨((-571, 3860, 2872), (-3628,
    -2245, 2296), (3160, -1880, 3155)), 2, 2, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0432 : BasePool := (.leaf ⟨((-2651, 4000, 668), (-1568,
    -275, -4576), (-3740, -2720, 1445)), 2, 3, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0433 : BasePool := (.node gPool1p52_pool52_part_0431
    gPool1p52_pool52_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0434 : BasePool := (.node gPool1p52_pool52_part_0430
    gPool1p52_pool52_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0435 : BasePool := (.leaf ⟨((3293, -460, -3524), (-2020,
    -4195, -1340), (-2924, 2380, -3043)), 2, 3, 15,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0436 : BasePool := (.leaf ⟨((2765, -3920, -680), (2576,
    2395, -3332), (3032, 1540, 3451)), 4, 2, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0437 : BasePool := (.node gPool1p52_pool52_part_0435
    gPool1p52_pool52_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0438 : BasePool := (.leaf ⟨((-4771, -572, -620), (340,
    1955,
    -4420), (772, -4396, -1885)), 4, 4, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0439 : BasePool := (.leaf ⟨((-2461, -3148, -2740),
    (-2020,
    -1885, 3980), (-3652, 3164, -355)), 1, 1, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0440 : BasePool := (.node gPool1p52_pool52_part_0438
    gPool1p52_pool52_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0441 : BasePool := (.node gPool1p52_pool52_part_0437
    gPool1p52_pool52_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0442 : BasePool := (.node gPool1p52_pool52_part_0434
    gPool1p52_pool52_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0443 : BasePool := (.node gPool1p52_pool52_part_0427
    gPool1p52_pool52_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0444 : BasePool := (.node gPool1p52_pool52_part_0412
    gPool1p52_pool52_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0445 : BasePool := (.leaf ⟨((-2203, -3280, -2804),
    (-3920,
    205, 2840), (-1804,
    3560, -2747)), 2, 2, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0446 : BasePool := (.leaf ⟨((-4315, 880, 2020), (1552,
    -1939, 4160), (1564, 4352,
    1445)), 4, 1, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0447 : BasePool := (.node gPool1p52_pool52_part_0445
    gPool1p52_pool52_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0448 : BasePool := (.leaf ⟨((-59, -488, -4820), (-4840,
    -205, 80), (-212, 4816,
    -485)), 1, 4, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0449 : BasePool := (.leaf ⟨((-3995, -2740, -80), (1972,
    -2971, 3280), (-1904, 2672,
    3565)), 3, 4, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0450 : BasePool := (.node gPool1p52_pool52_part_0448
    gPool1p52_pool52_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0451 : BasePool := (.node gPool1p52_pool52_part_0447
    gPool1p52_pool52_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0452 : BasePool := (.leaf ⟨((2555, 680, 4060), (4024,
    595,
    -2632), (-868,
    4760, -251)), 2, 3, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0453 : BasePool := (.leaf ⟨((595, 4760, -680), (1400,
    -827,
    -4564), (-4600, 364,
    -1477)), 3, 6, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0454 : BasePool := (.node gPool1p52_pool52_part_0452
    gPool1p52_pool52_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0455 : BasePool := (.leaf ⟨((4531, -1592, 640), (-1400,
    -4475, -1220), (992, 956,
    -4645)), 1, 1, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0456 : BasePool := (.leaf ⟨((2309, -1288, -4060), (-3640,
    -2995, -1120), (-2212, 3584,
    -2395)), 1, 1, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0457 : BasePool := (.node gPool1p52_pool52_part_0455
    gPool1p52_pool52_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0458 : BasePool := (.node gPool1p52_pool52_part_0454
    gPool1p52_pool52_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0459 : BasePool := (.node gPool1p52_pool52_part_0451
    gPool1p52_pool52_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0460 : BasePool := (.leaf ⟨((3101, 1868, 3220), (-1660,
    4445,
    -980), (-3332, -476, 3485)), 2, 1, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0461 : BasePool := (.leaf ⟨((-1819, 2240, 3892), (3808,
    2995, 56),
    (-2380, 3080, -2885)), 2, 3, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0462 : BasePool := (.node gPool1p52_pool52_part_0460
    gPool1p52_pool52_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0463 : BasePool := (.leaf ⟨((-1669, -2180, 3992), (-508,
    4315,
    2144), (-4520, 320, -1715)), 3, 3, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0464 : BasePool := (.leaf ⟨((4301, 1360, 1768), (-2032,
    805,
    4324),
    (920, -4580, 1285)), 4, 2, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0465 : BasePool := (.node gPool1p52_pool52_part_0463
    gPool1p52_pool52_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0466 : BasePool := (.node gPool1p52_pool52_part_0462
    gPool1p52_pool52_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0467 : BasePool := (.leaf ⟨((-3013, -2840, -2516),
    (-3400,
    595, 3400), (-1684, 3880, -2363)), 4, 3, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0468 : BasePool := (.leaf ⟨((-4195, 1628, 1796), (-140,
    3421,
    -3428), (-2420, -3020, -2915)), 1, 6, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0469 : BasePool := (.node gPool1p52_pool52_part_0467
    gPool1p52_pool52_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0470 : BasePool := (.leaf ⟨((901, 3332, -3400), (2300,
    2725, 3280), (4168, -2224, -1075)), 4, 4, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0471 : BasePool := (.leaf ⟨((5, 3740, 3080), (-4708, 731,
    -880), (-1144, -2992, 3635)), 1, 1, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0472 : BasePool := (.node gPool1p52_pool52_part_0470
    gPool1p52_pool52_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0473 : BasePool := (.node gPool1p52_pool52_part_0469
    gPool1p52_pool52_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0474 : BasePool := (.node gPool1p52_pool52_part_0466
    gPool1p52_pool52_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0475 : BasePool := (.node gPool1p52_pool52_part_0459
    gPool1p52_pool52_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0476 : BasePool := (.leaf ⟨((-1307,
    3776, -2740), (224, 2893, 3880), (4660, 920, -955)), 4, 4, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0477 : BasePool := (.leaf ⟨((2885, -3752,
    1036), (3080, 2989, 2248), (-2380, -680, 4165)), 4, 6, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0478 : BasePool := (.node gPool1p52_pool52_part_0476
    gPool1p52_pool52_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0479 : BasePool := (.leaf ⟨((2125, 800,
    -4280), (1088, -4709, -340), (-4216, -812, -2245)), 3, 4, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0480 : BasePool := (.leaf ⟨((-2363, 3820,
    1816), (-340, -2245, 4280), (4216, 1960, 1363)), 1, 2, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0481 : BasePool := (.node gPool1p52_pool52_part_0479
    gPool1p52_pool52_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0482 : BasePool := (.node gPool1p52_pool52_part_0478
    gPool1p52_pool52_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0483 : BasePool := (.leaf ⟨((-3875, 220, -2900), (-44,
    -4835, -308), (-2908, -220, 3869)), 1, 3, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0484 : BasePool := (.leaf ⟨((-4475, -1592, -956), (-1400,
    4531, -992), (1220, -640, -4645)), 1, 5, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0485 : BasePool := (.node gPool1p52_pool52_part_0483
    gPool1p52_pool52_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0486 : BasePool := (.leaf ⟨((2125, -4232, 1024), (-3400,
    -901, 3332), (-2720, -2180, -3365)), 1, 5, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0487 : BasePool := (.leaf ⟨((-1571, -628, -4540), (4580,
    -35, -1580), (172, -4804, 605)), 4, 1, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0488 : BasePool := (.node gPool1p52_pool52_part_0486
    gPool1p52_pool52_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0489 : BasePool := (.node gPool1p52_pool52_part_0485
    gPool1p52_pool52_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0490 : BasePool := (.node gPool1p52_pool52_part_0482
    gPool1p52_pool52_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0491 : BasePool := (.leaf ⟨((2405, -4160, -620), (4000,
    2483, -1144), (1300, 56, 4667)), 4, 6, 16,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0492 : BasePool := (.leaf ⟨((-1115, -3644, 2992), (-2620,
    3035, 2720), (-3920, -992, -2669)), 1, 6, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0493 : BasePool := (.node gPool1p52_pool52_part_0491
    gPool1p52_pool52_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0494 : BasePool := (.leaf ⟨((-3077, 1640, 3364), (3400,
    -595, 3400), (1564, 4520, -773)), 3, 2, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0495 : BasePool := (.leaf ⟨((3685, -2944, -1108), (-2720,
    -2125, -3400), (1580, 3208, -3269)), 4, 6, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0496 : BasePool := (.node gPool1p52_pool52_part_0494
    gPool1p52_pool52_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0497 : BasePool := (.node gPool1p52_pool52_part_0493
    gPool1p52_pool52_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0498 : BasePool := (.leaf ⟨((-3181, 1360, -3392), (-2608,
    -3995, 844), (-2560, 2380, 3355)), 4, 3,
    2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0499 : BasePool := (.leaf ⟨((1955, 1780, 4060), (-2380,
    4165, -680), (-3740, -1720, 2555)), 4, 0, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0500 : BasePool := (.node gPool1p52_pool52_part_0498
    gPool1p52_pool52_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0501 : BasePool := (.leaf ⟨((3995, 1460, -2320), (1972,
    -4379, 640), (-1904, -1472, -4205)), 1, 1, 18,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0502 : BasePool := (.leaf ⟨((4301, -1360, -1768), (368,
    -3355, 3476), (-2200, -3220, -2875)), 1, 3, 11,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0503 : BasePool := (.node gPool1p52_pool52_part_0501
    gPool1p52_pool52_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0504 : BasePool := (.node gPool1p52_pool52_part_0500
    gPool1p52_pool52_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0505 : BasePool := (.node gPool1p52_pool52_part_0497
    gPool1p52_pool52_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0506 : BasePool := (.node gPool1p52_pool52_part_0490
    gPool1p52_pool52_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0507 : BasePool := (.node gPool1p52_pool52_part_0475
    gPool1p52_pool52_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0508 : BasePool := (.node gPool1p52_pool52_part_0444
    gPool1p52_pool52_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0509 : BasePool := (.node gPool1p52_pool52_part_0381
    gPool1p52_pool52_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p52_pool52_part_0510 : BasePool := (.node gPool1p52_pool52_part_0254
    gPool1p52_pool52_part_0509)

/-- Generated certificate root. -/
noncomputable def pool52 : BasePool := gPool1p52_pool52_part_0510

theorem pool52_ok : poolValid 17 19 dirs17 dirs19 pool52 = true := by
  decide +kernel

end Sun273568.Quad.Geo1
