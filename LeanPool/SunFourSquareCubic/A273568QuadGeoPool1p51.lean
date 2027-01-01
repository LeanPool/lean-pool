/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable1

/-! # Quad Geo Pool1p51 -/

@[expose] public section

namespace Sun273568.Quad.Geo1
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool51` for the quad geo pool1p51 case. -/
noncomputable abbrev gPool1p51_pool51_part_0000 : BasePool := (.leaf ⟨((4645, 548, 1264), (1060,
    -4261, -2048), (880, 2240, -4205)), 3, 5, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0001 : BasePool := (.leaf ⟨((-4195, -1628, 1796), (140,
    3421,
    3428), (-2420, 3020, -2915)), 3, 5, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0002 : BasePool := (.node gPool1p51_pool51_part_0000
    gPool1p51_pool51_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0003 : BasePool := (.leaf ⟨((-2885, 56, 3892), (3080,
    2995,
    2240), (-2380, 3808, -1819)), 3, 6, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0004 : BasePool := (.leaf ⟨((3995, 1972, 1904), (2740,
    -2971, -2672),
    (80, 3280, -3565)), 3, 6, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0005 : BasePool := (.node gPool1p51_pool51_part_0003
    gPool1p51_pool51_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0006 : BasePool := (.node gPool1p51_pool51_part_0002
    gPool1p51_pool51_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0007 : BasePool := (.leaf ⟨((-3917, -856, 2720), (-1256,
    4667,
    -340), (-2560, -980, -3995)), 4, 1, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0008 : BasePool := (.leaf ⟨((-1363, 4216, 1960), (-1816,
    -2363, 3820),
    (4280, 340, 2245)), 4, 1, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0009 : BasePool := (.node gPool1p51_pool51_part_0007
    gPool1p51_pool51_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0010 : BasePool := (.leaf ⟨((-3763, -2984, 640), (1384,
    -763, 4580),
    (-2720, 3740, 1445)), 4, 1, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0011 : BasePool := (.leaf ⟨((1445, -4160, 2020), (-4352,
    -1939, -880), (1564,
    -1552, -4315)), 4, 4, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0012 : BasePool := (.node gPool1p51_pool51_part_0010
    gPool1p51_pool51_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0013 : BasePool := (.node gPool1p51_pool51_part_0009
    gPool1p51_pool51_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0014 : BasePool := (.node gPool1p51_pool51_part_0006
    gPool1p51_pool51_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0015 : BasePool := (.leaf ⟨((-4435, 1192, -1544), (1720,
    581, -4492), (-920, -4660, -955)), 4, 5, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0016 : BasePool := (.leaf ⟨((-3825, -150, -2970), (306,
    -4833,
    -150), (-2958, -306, 3825)), 0, 4, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0017 : BasePool := (.node gPool1p51_pool51_part_0015
    gPool1p51_pool51_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0018 : BasePool := (.leaf ⟨((-4475, 1720, 700), (-136,
    -2125,
    4352), (1852, 4000, 2011)), 1, 2, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0019 : BasePool := (.leaf ⟨((4643, -1180, -724), (-1300,
    -2845, -3700),
    (476, 3740, -3043)), 1, 3, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0020 : BasePool := (.node gPool1p51_pool51_part_0018
    gPool1p51_pool51_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0021 : BasePool := (.node gPool1p51_pool51_part_0017
    gPool1p51_pool51_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0022 : BasePool := (.leaf ⟨((2725, 220, 4000), (1244,
    -4645,
    -592), (3808, 1360, -2669)), 1, 3, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0023 : BasePool := (.leaf ⟨((4613, 1400, -484), (680,
    -595,
    4760),
    (1316, -4600, -763)), 1, 3, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0024 : BasePool := (.node gPool1p51_pool51_part_0022
    gPool1p51_pool51_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0025 : BasePool := (.leaf ⟨((2765, 680, 3920), (-3032,
    3451,
    1540),
    (-2576, -3332, 2395)), 1, 4, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0026 : BasePool := (.leaf ⟨((2501, 2132, 3560), (-2900,
    -2075, 3280), (2968,
    -3824, 205)), 1, 4, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0027 : BasePool := (.node gPool1p51_pool51_part_0025
    gPool1p51_pool51_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0028 : BasePool := (.node gPool1p51_pool51_part_0024
    gPool1p51_pool51_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0029 : BasePool := (.node gPool1p51_pool51_part_0021
    gPool1p51_pool51_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0030 : BasePool := (.node gPool1p51_pool51_part_0014
    gPool1p51_pool51_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0031 : BasePool := (.leaf ⟨((4645, 640, -1220), (-992,
    4531, -1400), (956, 1592, 4475)), 1, 4, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0032 : BasePool := (.leaf ⟨((731, 1892, 4400), (-3740,
    -2555,
    1720), (2992, -3656, 1075)), 1, 4, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0033 : BasePool := (.node gPool1p51_pool51_part_0031
    gPool1p51_pool51_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0034 : BasePool := (.leaf ⟨((-4195, -1108, 2156), (-1340,
    -2531, -3908), (2020, -3980, 1885)), 1, 5, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0035 : BasePool := (.leaf ⟨((955, 3880, 2740), (-920,
    2893,
    -3776), (-4660, 224, 1307)), 1, 5, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0036 : BasePool := (.node gPool1p51_pool51_part_0034
    gPool1p51_pool51_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0037 : BasePool := (.node gPool1p51_pool51_part_0033
    gPool1p51_pool51_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0038 : BasePool := (.leaf ⟨((845, 4760, 320), (2600,
    -187, -4084), (-4000, 884, -2587)), 1, 6, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0039 : BasePool := (.leaf ⟨((4445, -1660, 980), (980,
    4067,
    2444), (-1660, -2044, 4067)), 1, 6, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0040 : BasePool := (.node gPool1p51_pool51_part_0038
    gPool1p51_pool51_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0041 : BasePool := (.leaf ⟨((-2125, -3400, -2720),
    (-1928,
    -1979, 3980), (-3904, 2828, -485)), 2, 1, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0042 : BasePool := (.leaf ⟨((2461, 460, 4148), (1852,
    4195,
    -1564), (-3740, 2380, 1955)), 2, 2, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0043 : BasePool := (.node gPool1p51_pool51_part_0041
    gPool1p51_pool51_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0044 : BasePool := (.node gPool1p51_pool51_part_0040
    gPool1p51_pool51_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0045 : BasePool := (.node gPool1p51_pool51_part_0037
    gPool1p51_pool51_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0046 : BasePool := (.leaf ⟨((3917, 2840,
    256), (-1880, 2245, 3860), (2144, -3220, 2917)), 2, 2, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0047 : BasePool := (.leaf ⟨((-851, -2840, -3832),
    (4232, -2245, 724), (-2200, -3220, 2875)), 2, 3, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0048 : BasePool := (.node gPool1p51_pool51_part_0046
    gPool1p51_pool51_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0049 : BasePool := (.leaf ⟨((-595, -4216,
    -2312), (3880, 955, -2740), (2840, -2188, 3259)), 2, 6, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0050 : BasePool := (.leaf ⟨((4061, 2548, -700),
    (-700, 2275, 4220), (2548, -3436, 2275)), 3, 1, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0051 : BasePool := (.node gPool1p51_pool51_part_0049
    gPool1p51_pool51_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0052 : BasePool := (.node gPool1p51_pool51_part_0048
    gPool1p51_pool51_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0053 : BasePool := (.leaf ⟨((3155, 3640,
    -520), (-1768, 901, -4420), (-3224, 3068, 1915)), 3, 1, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0054 : BasePool := (.leaf ⟨((3995, 2380, -1360),
    (2740, -3397, 2104), (80, -2504, -4147)), 3, 5, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0055 : BasePool := (.node gPool1p51_pool51_part_0053
    gPool1p51_pool51_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0056 : BasePool := (.leaf ⟨((4781, -680, -392),
    (-392, -4165, 2444), (-680, -2380, -4165)), 4, 2, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0057 : BasePool := (.leaf ⟨((1885, 3980, -2020), (3164,
    355, 3652), (3148, -2740, -2461)), 4, 2, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0058 : BasePool := (.node gPool1p51_pool51_part_0056
    gPool1p51_pool51_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0059 : BasePool := (.node gPool1p51_pool51_part_0055
    gPool1p51_pool51_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0060 : BasePool := (.node gPool1p51_pool51_part_0052
    gPool1p51_pool51_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0061 : BasePool := (.node gPool1p51_pool51_part_0045
    gPool1p51_pool51_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0062 : BasePool := (.node gPool1p51_pool51_part_0030
    gPool1p51_pool51_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0063 : BasePool := (.leaf ⟨((2149, 3920, 1868), (-3632,
    2765, -1624), (-2380, -680, 4165)), 4, 3, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0064 : BasePool := (.leaf ⟨((2275, 1220, 4100), (-2956,
    3805, 508), (-3092, -2740, 2531)), 4, 3, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0065 : BasePool := (.node gPool1p51_pool51_part_0063
    gPool1p51_pool51_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0066 : BasePool := (.leaf ⟨((-4709, 212, -1120), (-340,
    -4805, 520), (-1088, 584, 4685)), 4, 4, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0067 : BasePool := (.leaf ⟨((-4795,
    -680, -140), (-680, 4403, 1904), (-140, 1904, -4453)), 4, 5, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0068 : BasePool := (.node gPool1p51_pool51_part_0066
    gPool1p51_pool51_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0069 : BasePool := (.node gPool1p51_pool51_part_0065
    gPool1p51_pool51_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0070 : BasePool := (.leaf ⟨((-3155, -3400, 1400), (-3560,
    2363, -2284), (920, -2516, -4037)), 4, 6, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0071 : BasePool := (.leaf ⟨((4445, 1660, -980), (-980,
    4067,
    2444), (1660, -2044, 4067)), 4, 6, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0072 : BasePool := (.node gPool1p51_pool51_part_0070
    gPool1p51_pool51_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0073 : BasePool := (.leaf ⟨((-4195, -460, -2380), (-1852,
    -2461, 3740), (-1564, 4148, 1955)), 1, 1, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0074 : BasePool := (.leaf ⟨((3995, -2320, 1460), (1904,
    4205, 1472), (-1972, -640, 4379)), 1, 2, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0075 : BasePool := (.node gPool1p51_pool51_part_0073
    gPool1p51_pool51_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0076 : BasePool := (.node gPool1p51_pool51_part_0072
    gPool1p51_pool51_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0077 : BasePool := (.node gPool1p51_pool51_part_0069
    gPool1p51_pool51_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0078 : BasePool := (.leaf ⟨((3805, -2924, 668), (2180,
    1955,
    -3860), (2060, 3332, 2851)), 2, 5, 3,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0079 : BasePool := (.leaf ⟨((4805, 340, -520), (212,
    -4709,
    -1120), (-584, 1088, -4685)), 3, 1, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0080 : BasePool := (.node gPool1p51_pool51_part_0078
    gPool1p51_pool51_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0081 : BasePool := (.leaf ⟨((4315, 320, -2180), (1088,
    3859,
    2720), (1916, -2912, 3365)), 3, 1, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0082 : BasePool := (.leaf ⟨((-2221, 4072, 1400), (4280,
    1915, 1220), (472, 1796, -4475)), 3, 1, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0083 : BasePool := (.node gPool1p51_pool51_part_0081
    gPool1p51_pool51_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0084 : BasePool := (.node gPool1p51_pool51_part_0080
    gPool1p51_pool51_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0085 : BasePool := (.leaf ⟨((-3451, -3260, -968), (-68,
    1445, -4624), (3400, -3280, -1075)), 4, 2, 17,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0086 : BasePool := (.leaf ⟨((-635, 2180, 4280), (-4156,
    1915, -1592), (-2408, -3880, 1619)), 4, 3, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0087 : BasePool := (.node gPool1p51_pool51_part_0085
    gPool1p51_pool51_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0088 : BasePool := (.leaf ⟨((595, 680, -4760), (4600,
    -1477,
    364), (-1400, -4564, -827)), 3, 5, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0089 : BasePool := (.leaf ⟨((3995, -1904, -1972), (-80,
    -3565, 3280), (-2740, -2672, -2971)), 3, 5, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0090 : BasePool := (.node gPool1p51_pool51_part_0088
    gPool1p51_pool51_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0091 : BasePool := (.node gPool1p51_pool51_part_0087
    gPool1p51_pool51_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0092 : BasePool := (.node gPool1p51_pool51_part_0084
    gPool1p51_pool51_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0093 : BasePool := (.node gPool1p51_pool51_part_0077
    gPool1p51_pool51_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0094 : BasePool := (.leaf ⟨((1477, 2836, -3640), (-3436,
    3227, 1120), (3080, 2240,
    2995)), 2, 1, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0095 : BasePool := (.leaf ⟨((2725, 2300, 3280), (3332,
    901,
    -3400), (-2224, 4168, -1075)),
    3, 1, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0096 : BasePool := (.node gPool1p51_pool51_part_0094
    gPool1p51_pool51_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0097 : BasePool := (.leaf ⟨((-3035, -2620, -2720),
    (-3644,
    1115, 2992), (-992, 3920,
    -2669)), 3, 3, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0098 : BasePool := (.leaf ⟨((-35, 1580, -4580), (1948,
    -4189, -1460), (-4436, -1852,
    -605)), 3, 4, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0099 : BasePool := (.node gPool1p51_pool51_part_0097
    gPool1p51_pool51_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0100 : BasePool := (.node gPool1p51_pool51_part_0096
    gPool1p51_pool51_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0101 : BasePool := (.leaf ⟨((-4379, -1460, -1472), (1972,
    -3995, -1904),
    (-640, -2320, 4205)), 1, 2, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0102 : BasePool := (.leaf ⟨((1925, 4220, 1400), (1084,
    -1925, 4312), (4312,
    -1400, -1709)), 1, 2, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0103 : BasePool := (.node gPool1p51_pool51_part_0101
    gPool1p51_pool51_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0104 : BasePool := (.leaf ⟨((-2395, -1540, 3920), (-3332,
    3451, -680),
    (-2576, -3032, -2765)), 1, 4, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0105 : BasePool := (.leaf ⟨((485, -4720, -980), (1264,
    1075,
    -4552), (4652,
    200, 1339)), 2, 3, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0106 : BasePool := (.node gPool1p51_pool51_part_0104
    gPool1p51_pool51_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0107 : BasePool := (.node gPool1p51_pool51_part_0103
    gPool1p51_pool51_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0108 : BasePool := (.node gPool1p51_pool51_part_0100
    gPool1p51_pool51_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0109 : BasePool := (.leaf ⟨((-731, -3740, -2992), (4708,
    -5,
    -1144), (880, -3080, 3635)), 2, 3, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0110 : BasePool := (.leaf ⟨((-1309, -3740, 2788), (2380,
    1955, 3740),
    (-4012, 2380, 1309)), 4, 2, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0111 : BasePool := (.node gPool1p51_pool51_part_0109
    gPool1p51_pool51_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0112 : BasePool := (.leaf ⟨((-3923, 136, -2840), (-2264,
    -3077,
    2980), (-1720, 3740, 2555)), 1, 1, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0113 : BasePool := (.leaf ⟨((1477, 3436, -3080), (2836,
    -3227, -2240),
    (-3640, -1120, -2995)), 1, 1, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0114 : BasePool := (.node gPool1p51_pool51_part_0112
    gPool1p51_pool51_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0115 : BasePool := (.node gPool1p51_pool51_part_0111
    gPool1p51_pool51_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0116 : BasePool := (.leaf ⟨((901, 4420, 1768), (3068,
    -1915, 3224), (3640, 520, -3155)), 1, 2, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0117 : BasePool := (.leaf ⟨((2275, -1220, -4100), (2956,
    3805,
    508), (3092, -2740, 2531)), 1, 2, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0118 : BasePool := (.node gPool1p51_pool51_part_0116
    gPool1p51_pool51_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0119 : BasePool := (.leaf ⟨((4709, 800, 812), (-1088,
    2125,
    4216), (340, -4280, 2245)), 1, 2, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0120 : BasePool := (.leaf ⟨((3155, 3224, -1768), (520,
    1915,
    4420),
    (3640, -3068, 901)), 1, 5, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0121 : BasePool := (.node gPool1p51_pool51_part_0119
    gPool1p51_pool51_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0122 : BasePool := (.node gPool1p51_pool51_part_0118
    gPool1p51_pool51_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0123 : BasePool := (.node gPool1p51_pool51_part_0115
    gPool1p51_pool51_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0124 : BasePool := (.node gPool1p51_pool51_part_0108
    gPool1p51_pool51_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0125 : BasePool := (.node gPool1p51_pool51_part_0093
    gPool1p51_pool51_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0126 : BasePool := (.node gPool1p51_pool51_part_0062
    gPool1p51_pool51_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0127 : BasePool := (.leaf ⟨((-1819, -3892, -2240),
    (-2380,
    2885, -3080), (3808, -56, -2995)), 2, 1, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0128 : BasePool := (.leaf ⟨((-4261, 2048, 1060), (2240,
    4205, 880), (-548, 1264, -4645)), 2, 4, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0129 : BasePool := (.node gPool1p51_pool51_part_0127
    gPool1p51_pool51_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0130 : BasePool := (.leaf ⟨((-4475, 136, -1852), (-1720,
    -2125, 4000), (-700, 4352, 2011)), 2, 5, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0131 : BasePool := (.leaf ⟨((4205,
    -880, -2240), (-2320, -283, -4244), (640, 4756, -667)), 2, 5, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0132 : BasePool := (.node gPool1p51_pool51_part_0130
    gPool1p51_pool51_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0133 : BasePool := (.node gPool1p51_pool51_part_0129
    gPool1p51_pool51_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0134 : BasePool := (.leaf ⟨((-635, 2116, -4312), (-4420,
    1445, 1360), (1880, 4112, 1741)), 2, 5, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0135 : BasePool := (.leaf ⟨((-3805, 2972, -404), (-340,
    221,
    4828), (2980, 3820, 35)), 2, 5, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0136 : BasePool := (.node gPool1p51_pool51_part_0134
    gPool1p51_pool51_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0137 : BasePool := (.leaf ⟨((3805, 2740, 1220), (-2980,
    3677, 1036), (-340, -1564, 4573)), 2, 5, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0138 : BasePool := (.leaf ⟨((1669, 3992, -2180), (4520,
    -1715, 320), (-508, -2144, -4315)), 3, 1, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0139 : BasePool := (.node gPool1p51_pool51_part_0137
    gPool1p51_pool51_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0140 : BasePool := (.node gPool1p51_pool51_part_0136
    gPool1p51_pool51_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0141 : BasePool := (.node gPool1p51_pool51_part_0133
    gPool1p51_pool51_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0142 : BasePool := (.leaf ⟨((-3259, 2188, 2840), (2740,
    -955, 3880), (2312, 4216, -595)), 3, 1, 14,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0143 : BasePool := (.leaf ⟨((-2963, -1984, 3280), (3584,
    37,
    3260), (-1360, 4420, 1445)), 3, 1, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0144 : BasePool := (.node gPool1p51_pool51_part_0142
    gPool1p51_pool51_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0145 : BasePool := (.leaf ⟨((59, -488, 4820), (4840,
    -205,
    -80), (212, 4816, 485)), 3, 1, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0146 : BasePool := (.leaf ⟨((-1915, -4412, 584), (1220,
    91,
    4688), (-4280, 2000, 1075)), 3, 5, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0147 : BasePool := (.node gPool1p51_pool51_part_0145
    gPool1p51_pool51_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0148 : BasePool := (.node gPool1p51_pool51_part_0144
    gPool1p51_pool51_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0149 : BasePool := (.leaf ⟨((-1123, -4364, 1780), (-1636,
    2077, 4060), (-4420, 340, -1955)), 4, 1, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0150 : BasePool := (.leaf ⟨((1709, 4312, -1400), (-1400,
    1925, 4220), (4312, -1084, 1925)), 4, 1, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0151 : BasePool := (.node gPool1p51_pool51_part_0149
    gPool1p51_pool51_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0152 : BasePool := (.leaf ⟨((4765, 620, 620), (-868,
    2851,
    3820), (124, -3868, 2915)), 4, 1, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0153 : BasePool := (.leaf ⟨((4613,
    -1400, 484), (-680, -595, 4760), (-1316, -4600, -763)), 4, 2, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0154 : BasePool := (.node gPool1p51_pool51_part_0152
    gPool1p51_pool51_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0155 : BasePool := (.node gPool1p51_pool51_part_0151
    gPool1p51_pool51_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0156 : BasePool := (.node gPool1p51_pool51_part_0148
    gPool1p51_pool51_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0157 : BasePool := (.node gPool1p51_pool51_part_0141
    gPool1p51_pool51_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0158 : BasePool := (.leaf ⟨((-2851, -3332, -2060),
    (-3860,
    1955, 2180), (-668, 2924, -3805)), 4, 4,
    2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0159 : BasePool := (.leaf ⟨((-4315, -2180, -320), (508,
    -1669, 4520), (-2144, 3992, 1715)), 4, 4, 9,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0160 : BasePool := (.node gPool1p51_pool51_part_0158
    gPool1p51_pool51_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0161 : BasePool := (.leaf ⟨((-157, -3076, 3740), (-2924,
    3043, 2380), (-3860, -2180, -1955)), 1, 1,
    4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0162 : BasePool := (.leaf ⟨((-3043, 476, 3740), (-724,
    4643,
    -1180), (-3700, -1300, -2845)), 1, 1, 10,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0163 : BasePool := (.node gPool1p51_pool51_part_0161
    gPool1p51_pool51_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0164 : BasePool := (.node gPool1p51_pool51_part_0160
    gPool1p51_pool51_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0165 : BasePool := (.leaf ⟨((485, 4112, 2516), (4720,
    109,
    -1088), (-980, 2560, -3995)), 1,
    5, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0166 : BasePool := (.leaf ⟨((2693, 2600, -3076), (-3640,
    3155, -520), (1724, 2600, 3707)), 1, 2, 6,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0167 : BasePool := (.node gPool1p51_pool51_part_0165
    gPool1p51_pool51_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0168 : BasePool := (.leaf ⟨((-59, -212, -4840), (-4820,
    -485, 80), (-488, 4816, -205)), 2, 1, 11,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0169 : BasePool := (.leaf ⟨((-2075, -4000, -1780), (352,
    1811, -4480), (4364, -2048, -485)), 4, 1, 7,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0170 : BasePool := (.node gPool1p51_pool51_part_0168
    gPool1p51_pool51_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0171 : BasePool := (.node gPool1p51_pool51_part_0167
    gPool1p51_pool51_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0172 : BasePool := (.node gPool1p51_pool51_part_0164
    gPool1p51_pool51_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0173 : BasePool := (.leaf ⟨((-731, -880, -4708), (2992,
    3635, -1144), (3740, -3080,
    -5)), 4, 2, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0174 : BasePool := (.leaf ⟨((-1819, -3892, 2240), (-2380,
    2885, 3080), (-3808, 56, -2995)),
    1, 1, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0175 : BasePool := (.node gPool1p51_pool51_part_0173
    gPool1p51_pool51_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0176 : BasePool := (.leaf ⟨((-2587, -4000, 884), (320,
    845,
    4760), (-4084, 2600, -187)),
    1, 2, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0177 : BasePool := (.leaf ⟨((1885, 772, 4396), (620,
    -4771,
    572), (4420, 340, -1955)), 1, 5, 7,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0178 : BasePool := (.node gPool1p51_pool51_part_0176
    gPool1p51_pool51_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0179 : BasePool := (.node gPool1p51_pool51_part_0175
    gPool1p51_pool51_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0180 : BasePool := (.leaf ⟨((-2363, -3820, 1816), (340,
    -2245, -4280), (4216, -1960, 1363)),
    3, 2, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0181 : BasePool := (.leaf ⟨((4445, 1780, -740), (1916,
    -3875, 2188), (212, -2300, -4259)), 4, 2,
    9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0182 : BasePool := (.node gPool1p51_pool51_part_0180
    gPool1p51_pool51_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0183 : BasePool := (.leaf ⟨((3749, -80, -3068), (-2032,
    3565, -2576), (2300, 3280, 2725)), 4, 2,
    9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0184 : BasePool := (.leaf ⟨((4589, 1552, 80), (-80, 485,
    -4820), (-1552, 4564, 485)), 3, 1, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0185 : BasePool := (.node gPool1p51_pool51_part_0183
    gPool1p51_pool51_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0186 : BasePool := (.node gPool1p51_pool51_part_0182
    gPool1p51_pool51_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0187 : BasePool := (.node gPool1p51_pool51_part_0179
    gPool1p51_pool51_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0188 : BasePool := (.node gPool1p51_pool51_part_0172
    gPool1p51_pool51_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0189 : BasePool := (.node gPool1p51_pool51_part_0157
    gPool1p51_pool51_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0190 : BasePool := (.leaf ⟨((2245, 3860, -1880), (3628,
    -571, 3160), (2296,
    -2872, -3155)), 3, 1, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0191 : BasePool := (.leaf ⟨((-2885, 1036, -3752), (-2380,
    -4165, 680), (-3080,
    2248, 2989)), 1, 5, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0192 : BasePool := (.node gPool1p51_pool51_part_0190
    gPool1p51_pool51_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0193 : BasePool := (.leaf ⟨((3013, -2516, -2840), (1684,
    -2363, 3880),
    (-3400, -3400, -595)), 1, 1, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0194 : BasePool := (.leaf ⟨((2341, 4000, -1412), (1088,
    -2125, -4216),
    (-4100, 1720, -1925)), 1, 2, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0195 : BasePool := (.node gPool1p51_pool51_part_0193
    gPool1p51_pool51_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0196 : BasePool := (.node gPool1p51_pool51_part_0192
    gPool1p51_pool51_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0197 : BasePool := (.leaf ⟨((-2971, -3280, -1972), (2672,
    -3565, 1904), (-2740, 80, 3995)), 1, 3, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0198 : BasePool := (.leaf ⟨((-1363, -1960, -4216), (4280,
    -2245,
    -340), (-1816, -3820, 2363)), 1, 3, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0199 : BasePool := (.node gPool1p51_pool51_part_0197
    gPool1p51_pool51_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0200 : BasePool := (.leaf ⟨((595, -680, -4760), (-56,
    4795,
    -692), (4808, 140, 581)), 1, 3, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0201 : BasePool := (.leaf ⟨((-3035, 2320, 2980), (-464,
    3565, -3248),
    (-3748, -2320, -2011)), 1, 3, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0202 : BasePool := (.node gPool1p51_pool51_part_0200
    gPool1p51_pool51_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0203 : BasePool := (.node gPool1p51_pool51_part_0199
    gPool1p51_pool51_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0204 : BasePool := (.node gPool1p51_pool51_part_0196
    gPool1p51_pool51_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0205 : BasePool := (.leaf ⟨((-2989, 3752, 680),
    (3080, 2885, -2380), (-2248, -1036, -4165)), 1, 4, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0206 : BasePool := (.leaf ⟨((-355, -4060, -2620),
    (4588, 541, -1460), (1516, -2588, 3805)), 1, 4, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0207 : BasePool := (.node gPool1p51_pool51_part_0205
    gPool1p51_pool51_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0208 : BasePool := (.leaf ⟨((-3131, -3692, -200),
    (-3500, 2875, 1720), (-1192, 1256, -4525)), 1, 4, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0209 : BasePool := (.leaf ⟨((1309, -212, 4660),
    (-3740, 2845, 1180), (-2788, -3916, 605)), 1, 4, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0210 : BasePool := (.node gPool1p51_pool51_part_0208
    gPool1p51_pool51_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0211 : BasePool := (.node gPool1p51_pool51_part_0207
    gPool1p51_pool51_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0212 : BasePool := (.leaf ⟨((-1955,
    -3740, 2380), (3860, -157, 2924), (-2180, 3076, 3043)), 1, 5, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0213 : BasePool := (.leaf ⟨((-205, -2152,
    -4336), (-2840, -3461, 1852), (-3920, 2620, -1115)), 1, 5, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0214 : BasePool := (.node gPool1p51_pool51_part_0212
    gPool1p51_pool51_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0215 : BasePool := (.leaf ⟨((-2851,
    3860, -668), (-3332, -1955, 2924), (2060, 2180, 3805)), 2, 2, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0216 : BasePool := (.leaf ⟨((2461, 3652,
    -2020), (-2740, -355, -3980), (-3148, 3164, 1885)), 2, 4, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0217 : BasePool := (.node gPool1p51_pool51_part_0215
    gPool1p51_pool51_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0218 : BasePool := (.node gPool1p51_pool51_part_0214
    gPool1p51_pool51_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0219 : BasePool := (.node gPool1p51_pool51_part_0211
    gPool1p51_pool51_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0220 : BasePool := (.node gPool1p51_pool51_part_0204
    gPool1p51_pool51_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0221 : BasePool := (.leaf ⟨((1157, -3076, -3560), (-4676,
    -1157, -520), (-520, 3560, -3245)), 2, 4, 11,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0222 : BasePool := (.leaf ⟨((2245, -3860, 1880), (-3628,
    -571, 3160), (-2296, -2872, -3155)), 2, 4, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0223 : BasePool := (.node gPool1p51_pool51_part_0221
    gPool1p51_pool51_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0224 : BasePool := (.leaf ⟨((-4435, -1720, -920), (-1192,
    581, 4660), (-1544, 4492, -955)), 2, 4, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0225 : BasePool := (.leaf ⟨((1075, -968, -4624), (-3400,
    -3451, -68), (-3280, 3260, -1445)), 2, 5, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0226 : BasePool := (.node gPool1p51_pool51_part_0224
    gPool1p51_pool51_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0227 : BasePool := (.node gPool1p51_pool51_part_0223
    gPool1p51_pool51_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0228 : BasePool := (.leaf ⟨((-595, 4520, -1640), (3400,
    -773, -3364), (-3400, -1564, -3077)), 2, 5,
    18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0229 : BasePool := (.leaf ⟨((731, -1892, -4400), (3740,
    -2555, 1720), (-2992, -3656, 1075)), 4, 1, 17,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0230 : BasePool := (.node gPool1p51_pool51_part_0228
    gPool1p51_pool51_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0231 : BasePool := (.leaf ⟨((-667, 3700, -3056), (2420,
    -2405, -3440), (-4144, -2000, -1517)), 4, 2,
    10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0232 : BasePool := (.leaf ⟨((-1307, -4660, 224), (2740,
    -955, -3880), (3776, -920, 2893)), 4, 2, 13,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0233 : BasePool := (.node gPool1p51_pool51_part_0231
    gPool1p51_pool51_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0234 : BasePool := (.node gPool1p51_pool51_part_0230
    gPool1p51_pool51_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0235 : BasePool := (.node gPool1p51_pool51_part_0227
    gPool1p51_pool51_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0236 : BasePool := (.leaf ⟨((-3643, -3176, 340), (-2776,
    2893, -2720), (1580, -2240,
    -3995)), 4, 4, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0237 : BasePool := (.leaf ⟨((5, -3740, -3080), (4708,
    731,
    -880), (1144, -2992, 3635)), 4,
    4, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0238 : BasePool := (.node gPool1p51_pool51_part_0236
    gPool1p51_pool51_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0239 : BasePool := (.leaf ⟨((-4475, -700, -1720), (1852,
    -2011, -4000), (-136, -4352, 2125)),
    4, 4, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0240 : BasePool := (.leaf ⟨((-2395, 4060, 1120), (-2212,
    -2309, 3640), (3584, 1288, 2995)), 4, 4,
    16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0241 : BasePool := (.node gPool1p51_pool51_part_0239
    gPool1p51_pool51_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0242 : BasePool := (.node gPool1p51_pool51_part_0238
    gPool1p51_pool51_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0243 : BasePool := (.leaf ⟨((485, -4112, -2516), (-4720,
    109, -1088), (980, 2560,
    -3995)), 4, 5, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0244 : BasePool := (.leaf ⟨((595, 4760, 680), (4600,
    -763,
    1316), (1400, 484, -4613)), 4,
    5, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0245 : BasePool := (.node gPool1p51_pool51_part_0243
    gPool1p51_pool51_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0246 : BasePool := (.leaf ⟨((355, 3652, -3164), (-2740,
    -2461, -3148), (-3980, 2020, 1885)),
    1, 5, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0247 : BasePool := (.leaf ⟨((-4763, 884, 80), (116, 187,
    4840), (880, 4760, -205)), 4, 4, 2,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0248 : BasePool := (.node gPool1p51_pool51_part_0246
    gPool1p51_pool51_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0249 : BasePool := (.node gPool1p51_pool51_part_0245
    gPool1p51_pool51_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0250 : BasePool := (.node gPool1p51_pool51_part_0242
    gPool1p51_pool51_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0251 : BasePool := (.node gPool1p51_pool51_part_0235
    gPool1p51_pool51_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0252 : BasePool := (.node gPool1p51_pool51_part_0220
    gPool1p51_pool51_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0253 : BasePool := (.node gPool1p51_pool51_part_0189
    gPool1p51_pool51_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0254 : BasePool := (.node gPool1p51_pool51_part_0126
    gPool1p51_pool51_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0255 : BasePool := (.leaf ⟨((3365, 2180, 2720),
    (3332, -901, -3400), (-1024, 4232, -2125)), 1, 4, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0256 : BasePool := (.leaf ⟨((-805, -4720, -740), (4480,
    -485, -1780), (1660, -980, 4445)), 2, 0, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0257 : BasePool := (.node gPool1p51_pool51_part_0255
    gPool1p51_pool51_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0258 : BasePool := (.leaf ⟨((901, -4568, -1340),
    (-4760, -845, -320), (68, 1376, -4645)), 1, 4, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0259 : BasePool := (.leaf ⟨((-2467, -1844, -3740),
    (-4156,
    733, 2380), (-340, 4420, -1955)), 4, 4, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0260 : BasePool := (.node gPool1p51_pool51_part_0258
    gPool1p51_pool51_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0261 : BasePool := (.node gPool1p51_pool51_part_0257
    gPool1p51_pool51_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0262 : BasePool := (.leaf ⟨((1565, -1220, 4420),
    (-3796, 2275, 1972), (-2572, -4100, -221)), 4, 2, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0263 : BasePool := (.leaf ⟨((-221, 340, 4828), (4828,
    355, 196), (-340, 4820, -355)), 1, 3, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0264 : BasePool := (.node gPool1p51_pool51_part_0262
    gPool1p51_pool51_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0265 : BasePool := (.leaf ⟨((-3995, 2560, -980), (1088,
    -109, -4720), (-2516, -4112, -485)), 1, 4, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0266 : BasePool := (.leaf ⟨((-1531, -2908, -3560), (4580,
    -1285, -920), (-392, -3656, 3155)), 2, 1, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0267 : BasePool := (.node gPool1p51_pool51_part_0265
    gPool1p51_pool51_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0268 : BasePool := (.node gPool1p51_pool51_part_0264
    gPool1p51_pool51_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0269 : BasePool := (.node gPool1p51_pool51_part_0261
    gPool1p51_pool51_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0270 : BasePool := (.leaf ⟨((-635,
    4420, 1880), (2116, -1445, 4112), (4312, 1360, -1741)), 2, 3, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0271 : BasePool := (.leaf ⟨((3485, 1148,
    3164), (2380, -4061, -1148), (2380, 2380, -3485)), 1, 5, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0272 : BasePool := (.node gPool1p51_pool51_part_0270
    gPool1p51_pool51_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0273 : BasePool := (.leaf ⟨((-1955,
    -3740, -2380), (-1012, 2909, -3740), (4316, -1012, -1955)), 2, 1, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0274 : BasePool := (.leaf ⟨((2509,
    -2312, 3440), (-520, -4165, -2420), (4112, 884, -2405)), 2, 4, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0275 : BasePool := (.node gPool1p51_pool51_part_0273
    gPool1p51_pool51_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0276 : BasePool := (.node gPool1p51_pool51_part_0272
    gPool1p51_pool51_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0277 : BasePool := (.leaf ⟨((-845, 4000, -2600), (-320,
    2587, 4084), (4760, 884, -187)), 1, 6, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0278 : BasePool := (.leaf ⟨((-3035,
    -2320, -2980), (464, 3565, -3248), (3748, -2320, -2011)), 4, 2, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0279 : BasePool := (.node gPool1p51_pool51_part_0277
    gPool1p51_pool51_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0280 : BasePool := (.leaf ⟨((-221, 4420, 1972), (1972,
    1885,
    -4004), (-4420, 620, -1885)), 1, 2, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0281 : BasePool := (.leaf ⟨((-2275, -2956, 3092), (-1220,
    3805, 2740), (-4100, 508, -2531)), 1, 5, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0282 : BasePool := (.node gPool1p51_pool51_part_0280
    gPool1p51_pool51_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0283 : BasePool := (.node gPool1p51_pool51_part_0279
    gPool1p51_pool51_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0284 : BasePool := (.node gPool1p51_pool51_part_0276
    gPool1p51_pool51_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0285 : BasePool := (.node gPool1p51_pool51_part_0269
    gPool1p51_pool51_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0286 : BasePool := (.leaf ⟨((-205, 3560, -3280), (-2840,
    -2747, -2804), (-3920, 1804,
    2203)), 1, 6, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0287 : BasePool := (.leaf ⟨((-1715, 4480, 680), (-3424,
    -805, -3332), (-2968, -1660,
    3451)), 2, 2, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0288 : BasePool := (.node gPool1p51_pool51_part_0286
    gPool1p51_pool51_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0289 : BasePool := (.leaf ⟨((-1741, 4520, 112), (-3112,
    -1285, 3484), (3280, 1180,
    3365)), 2, 2, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0290 : BasePool := (.leaf ⟨((-2149, 3920, -1868), (-3632,
    -2765, -1624), (-2380, 680,
    4165)), 2, 3, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0291 : BasePool := (.node gPool1p51_pool51_part_0289
    gPool1p51_pool51_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0292 : BasePool := (.node gPool1p51_pool51_part_0288
    gPool1p51_pool51_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0293 : BasePool := (.leaf ⟨((-3619, 92, 3220), (3220,
    -35,
    3620), (92,
    4844, -35)), 2, 4, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0294 : BasePool := (.leaf ⟨((-3491, -812, 3260), (1060,
    4195, 2180), (-3188, 2284,
    -2845)), 2, 4, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0295 : BasePool := (.node gPool1p51_pool51_part_0293
    gPool1p51_pool51_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0296 : BasePool := (.leaf ⟨((4205, 1904, -1472), (-2320,
    3995, -1460), (640, 1972,
    4379)), 2, 6, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0297 : BasePool := (.leaf ⟨((955, 4492, 1544), (-4660,
    581,
    1192), (920, -1720, 4435)), 2,
    6, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0298 : BasePool := (.node gPool1p51_pool51_part_0296
    gPool1p51_pool51_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0299 : BasePool := (.node gPool1p51_pool51_part_0295
    gPool1p51_pool51_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0300 : BasePool := (.node gPool1p51_pool51_part_0292
    gPool1p51_pool51_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0301 : BasePool := (.leaf ⟨((4453, 1904, -140), (-1904,
    4403, -680), (-140,
    680, 4795)), 3, 1, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0302 : BasePool := (.leaf ⟨((595, 4760, -680), (-4808,
    581,
    -140), (-56, 692, 4795)),
    3, 1, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0303 : BasePool := (.node gPool1p51_pool51_part_0301
    gPool1p51_pool51_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0304 : BasePool := (.leaf ⟨((5, -3080, 3740), (-1144,
    -3635,
    -2992), (4708, -880, -731)),
    3, 2, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0305 : BasePool := (.leaf ⟨((-2651, -4000, -668), (1568,
    -275, -4576), (3740, -2720, 1445)), 3, 2,
    5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0306 : BasePool := (.node gPool1p51_pool51_part_0304
    gPool1p51_pool51_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0307 : BasePool := (.node gPool1p51_pool51_part_0303
    gPool1p51_pool51_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0308 : BasePool := (.leaf ⟨((-403, 4000, -2704), (-1760,
    2405, 3820), (4496, 1300, 1253)),
    3, 2, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0309 : BasePool := (.leaf ⟨((-605, -1180, 4660), (-3916,
    2845, 212), (-2788, -3740, -1309)), 3, 2,
    13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0310 : BasePool := (.node gPool1p51_pool51_part_0308
    gPool1p51_pool51_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0311 : BasePool := (.leaf ⟨((-955, -2060, 4280), (4748,
    -539, 800), (136, 4352, 2125)), 3, 4,
    12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0312 : BasePool := (.leaf ⟨((2917, 2144, 3220), (256,
    3917,
    -2840), (-3860, 1880, 2245)), 3, 4, 16,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0313 : BasePool := (.node gPool1p51_pool51_part_0311
    gPool1p51_pool51_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0314 : BasePool := (.node gPool1p51_pool51_part_0310
    gPool1p51_pool51_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0315 : BasePool := (.node gPool1p51_pool51_part_0307
    gPool1p51_pool51_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0316 : BasePool := (.node gPool1p51_pool51_part_0300
    gPool1p51_pool51_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0317 : BasePool := (.node gPool1p51_pool51_part_0285
    gPool1p51_pool51_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0318 : BasePool := (.leaf ⟨((3451, 3032, 1540), (-680,
    2765,
    -3920),
    (-3332, 2576, 2395)), 3, 4, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0319 : BasePool := (.leaf ⟨((-4445, -1660, -980), (980,
    -4067, 2444),
    (-1660, 2044, 4067)), 3, 5, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0320 : BasePool := (.node gPool1p51_pool51_part_0318
    gPool1p51_pool51_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0321 : BasePool := (.leaf ⟨((-605, -3988, -2684), (-3740,
    -1309,
    2788), (-3020, 2420, -2915)), 3, 5, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0322 : BasePool := (.leaf ⟨((2885, 3892, 56), (-2380,
    1819,
    -3808),
    (-3080, 2240, 2995)), 3, 5, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0323 : BasePool := (.node gPool1p51_pool51_part_0321
    gPool1p51_pool51_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0324 : BasePool := (.node gPool1p51_pool51_part_0320
    gPool1p51_pool51_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0325 : BasePool := (.leaf ⟨((-221, -4828, -340), (340,
    -355,
    4820), (-4828, 196, 355)), 4, 1, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0326 : BasePool := (.leaf ⟨((581, 4660, 1192), (-4492,
    955,
    -1544),
    (-1720, -920, 4435)), 4, 3, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0327 : BasePool := (.node gPool1p51_pool51_part_0325
    gPool1p51_pool51_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0328 : BasePool := (.leaf ⟨((2341, -4000, 1412), (-1088,
    -2125,
    -4216), (4100, 1720, -1925)), 4, 3, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0329 : BasePool := (.leaf ⟨((1757, 4324, 1300), (-3124,
    157,
    3700),
    (3260, -2180, 2845)), 4, 4, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0330 : BasePool := (.node gPool1p51_pool51_part_0328
    gPool1p51_pool51_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0331 : BasePool := (.node gPool1p51_pool51_part_0327
    gPool1p51_pool51_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0332 : BasePool := (.node gPool1p51_pool51_part_0324
    gPool1p51_pool51_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0333 : BasePool := (.leaf ⟨((-2669, -3808, -1360),
    (-4000, 2725, 220), (592, 1244, -4645)), 4, 4, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0334 : BasePool := (.leaf ⟨((2125, -3904, 1928), (2720,
    -485, -3980), (3400, 2828, 1979)), 4, 5, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0335 : BasePool := (.node gPool1p51_pool51_part_0333
    gPool1p51_pool51_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0336 : BasePool := (.leaf ⟨((-4435, -1544, 1192),
    (-920, -955, -4660), (1720, -4492, 581)), 4, 6, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0337 : BasePool := (.leaf ⟨((595, 4808, 56), (-4760, 581,
    692), (680, -140, 4795)), 4, 6, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0338 : BasePool := (.node gPool1p51_pool51_part_0336
    gPool1p51_pool51_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0339 : BasePool := (.node gPool1p51_pool51_part_0335
    gPool1p51_pool51_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0340 : BasePool := (.leaf ⟨((283, 2320, 4244), (880,
    -4205, 2240), (4756, 640, -667)), 2, 2, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0341 : BasePool := (.leaf ⟨((-2363, 1816, 3820), (-4216,
    -1363,
    -1960), (340, -4280, 2245)), 1, 1, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0342 : BasePool := (.node gPool1p51_pool51_part_0340
    gPool1p51_pool51_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0343 : BasePool := (.leaf ⟨((3013, 2516, 2840), (-1684,
    -2363, 3880), (3400, -3400, -595)), 4, 4, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0344 : BasePool := (.leaf ⟨((-605, 1180, -4660), (3916,
    2845,
    212), (2788, -3740, -1309)), 2, 3, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0345 : BasePool := (.node gPool1p51_pool51_part_0343
    gPool1p51_pool51_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0346 : BasePool := (.node gPool1p51_pool51_part_0342
    gPool1p51_pool51_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0347 : BasePool := (.node gPool1p51_pool51_part_0339
    gPool1p51_pool51_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0348 : BasePool := (.node gPool1p51_pool51_part_0332
    gPool1p51_pool51_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0349 : BasePool := (.leaf ⟨((3995,
    -1360, 2380), (2608, 3181, -2560), (-844, 3392, 3355)), 2, 4, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0350 : BasePool := (.leaf ⟨((-2611, 3848,
    1360), (-520, -1915, 4420), (4048, 2236, 1445)), 2, 4, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0351 : BasePool := (.node gPool1p51_pool51_part_0349
    gPool1p51_pool51_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0352 : BasePool := (.leaf ⟨((-1715, -2456,
    -3808), (680, -4165, 2380), (-4480, 308, 1819)), 2, 5, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0353 : BasePool := (.leaf ⟨((-493, -976, -4720),
    (-4624, -1243, 740), (-1360, 4580, -805)), 1, 4, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0354 : BasePool := (.node gPool1p51_pool51_part_0352
    gPool1p51_pool51_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0355 : BasePool := (.node gPool1p51_pool51_part_0351
    gPool1p51_pool51_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0356 : BasePool := (.leaf ⟨((1075,
    3280, 3400), (-4624, 1445, 68), (-968, -3260, 3451)), 1, 2, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0357 : BasePool := (.leaf ⟨((-1285, -2908,
    3656), (4580, -1531, 392), (920, 3560, 3155)), 1, 5, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0358 : BasePool := (.node gPool1p51_pool51_part_0356
    gPool1p51_pool51_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0359 : BasePool := (.leaf ⟨((-1915, 3848,
    2236), (520, 2611, -4048), (-4420, -1360, -1445)), 2, 6, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0360 : BasePool := (.leaf ⟨((-595, 1640,
    -4520), (3400, -3077, -1564), (-3400, -3364, -773)), 2, 6, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0361 : BasePool := (.node gPool1p51_pool51_part_0359
    gPool1p51_pool51_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0362 : BasePool := (.node gPool1p51_pool51_part_0358
    gPool1p51_pool51_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0363 : BasePool := (.node gPool1p51_pool51_part_0355
    gPool1p51_pool51_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0364 : BasePool := (.leaf ⟨((-2875, 1720, -3500), (3896,
    1075, -2672), (-172, -4400, -2021)), 4, 2, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0365 : BasePool := (.leaf ⟨((-35, 4612, -1484), (-2380,
    -1309, -4012), (-4220, 700, 2275)), 1, 5, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0366 : BasePool := (.node gPool1p51_pool51_part_0364
    gPool1p51_pool51_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0367 : BasePool := (.leaf ⟨((173, 1736, 4520), (-2264,
    4027,
    -1460), (-4280, -2060, 955)), 1, 4, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0368 : BasePool := (.leaf ⟨((-3131, 3692, 200), (3500,
    2875,
    1720), (1192, 1256, -4525)), 4, 1, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0369 : BasePool := (.node gPool1p51_pool51_part_0367
    gPool1p51_pool51_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0370 : BasePool := (.node gPool1p51_pool51_part_0366
    gPool1p51_pool51_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0371 : BasePool := (.leaf ⟨((355, 2620, -4060), (4580,
    1115,
    1120), (1540, -3920, -2395)), 2, 0, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0372 : BasePool := (.leaf ⟨((3995, -340, 2720), (1708,
    4069,
    -2000), (-2144, 2608, 3475)), 1, 1, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0373 : BasePool := (.node gPool1p51_pool51_part_0371
    gPool1p51_pool51_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0374 : BasePool := (.leaf ⟨((1445, 4160, -2020), (4352,
    -1939, -880), (-1564, -1552, -4315)), 1, 1, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0375 : BasePool := (.leaf ⟨((-2963, 3280, 1984), (-1360,
    1445, -4420), (-3584, -3260, 37)), 1, 3, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0376 : BasePool := (.node gPool1p51_pool51_part_0374
    gPool1p51_pool51_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0377 : BasePool := (.node gPool1p51_pool51_part_0373
    gPool1p51_pool51_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0378 : BasePool := (.node gPool1p51_pool51_part_0370
    gPool1p51_pool51_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0379 : BasePool := (.node gPool1p51_pool51_part_0363
    gPool1p51_pool51_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0380 : BasePool := (.node gPool1p51_pool51_part_0348
    gPool1p51_pool51_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0381 : BasePool := (.node gPool1p51_pool51_part_0317
    gPool1p51_pool51_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0382 : BasePool := (.leaf ⟨((283, -4244, 2320), (-4756,
    -667, -640), (880,
    -2240, -4205)), 1, 4, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0383 : BasePool := (.leaf ⟨((389, 4100, -2552), (3652,
    -1925, -2536), (-3160,
    -1720, -3245)), 2, 3, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0384 : BasePool := (.node gPool1p51_pool51_part_0382
    gPool1p51_pool51_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0385 : BasePool := (.leaf ⟨((-5, 1144, -4708), (-3080,
    -3635, -880),
    (-3740, 2992, 731)), 2, 5, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0386 : BasePool := (.leaf ⟨((-595, -3880, -2840), (3400,
    -2363, 2516), (-3400,
    -1684, 3013)), 2, 5, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0387 : BasePool := (.node gPool1p51_pool51_part_0385
    gPool1p51_pool51_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0388 : BasePool := (.node gPool1p51_pool51_part_0384
    gPool1p51_pool51_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0389 : BasePool := (.leaf ⟨((1285, 4216, 2012), (-4520,
    595,
    1640),
    (1180, -2312, 4091)), 2, 6, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0390 : BasePool := (.leaf ⟨((1955, 4316, 1012), (-2380,
    1955, -3740), (-3740,
    1012, 2909)), 2, 6, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0391 : BasePool := (.node gPool1p51_pool51_part_0389
    gPool1p51_pool51_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0392 : BasePool := (.leaf ⟨((1613, 3784, -2560), (-4216,
    187, -2380),
    (-1760, 3020, 3355)), 3, 1, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0393 : BasePool := (.leaf ⟨((-2509, -3440, 2312), (4112,
    -2405, 884), (520,
    2420, 4165)), 3, 3, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0394 : BasePool := (.node gPool1p51_pool51_part_0392
    gPool1p51_pool51_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0395 : BasePool := (.node gPool1p51_pool51_part_0391
    gPool1p51_pool51_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0396 : BasePool := (.node gPool1p51_pool51_part_0388
    gPool1p51_pool51_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0397 : BasePool := (.leaf ⟨((-37, -3584, 3260), (1984,
    2963,
    3280), (-4420, 1360, 1445)), 3, 4, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0398 : BasePool := (.leaf ⟨((35, 4612, 1484), (-2380,
    1309,
    -4012),
    (-4220, -700, 2275)), 3, 6, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0399 : BasePool := (.node gPool1p51_pool51_part_0397
    gPool1p51_pool51_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0400 : BasePool := (.leaf ⟨((-355, 3652, 3164), (2740,
    -2461, 3148),
    (3980, 2020, -1885)), 3, 6, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0401 : BasePool := (.leaf ⟨((901, 68, 4760), (1340, 4645,
    -320), (-4568,
    1376, 845)), 4, 1, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0402 : BasePool := (.node gPool1p51_pool51_part_0400
    gPool1p51_pool51_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0403 : BasePool := (.node gPool1p51_pool51_part_0399
    gPool1p51_pool51_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0404 : BasePool := (.leaf ⟨((2149, 2900, -3232), (-4268,
    2075, -976),
    (800, 3280, 3475)), 4, 3, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0405 : BasePool := (.leaf ⟨((3485, -1988, 2716), (-2380,
    1309, 4012), (-2380,
    -4220, -35)), 4, 5, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0406 : BasePool := (.node gPool1p51_pool51_part_0404
    gPool1p51_pool51_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0407 : BasePool := (.leaf ⟨((-1445, -1564, 4352), (-2020,
    4315, 880),
    (-4160, -1552, -1939)), 4, 6, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0408 : BasePool := (.leaf ⟨((1531, -3560, -2908), (392,
    3155, -3656),
    (4580, 920, 1285)), 2, 3, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0409 : BasePool := (.node gPool1p51_pool51_part_0407
    gPool1p51_pool51_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0410 : BasePool := (.node gPool1p51_pool51_part_0406
    gPool1p51_pool51_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0411 : BasePool := (.node gPool1p51_pool51_part_0403
    gPool1p51_pool51_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0412 : BasePool := (.node gPool1p51_pool51_part_0396
    gPool1p51_pool51_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0413 : BasePool := (.leaf ⟨((-3995, 2608,
    -844), (-1360, -3181, -3392), (-2380, -2560, 3355)), 2, 6, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0414 : BasePool := (.leaf ⟨((3485, -2716,
    1988), (2380, -35, -4220), (2380, 4012, 1309)), 1, 6, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0415 : BasePool := (.node gPool1p51_pool51_part_0413
    gPool1p51_pool51_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0416 : BasePool := (.leaf ⟨((-35, 4828,
    404), (3820, -221, 2972), (2980, 340, -3805)), 2, 5, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0417 : BasePool := (.leaf ⟨((-1445, -4112, -2116),
    (1360, 1741, -4312), (4420, -1880, 635)), 2, 5, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0418 : BasePool := (.node gPool1p51_pool51_part_0416
    gPool1p51_pool51_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0419 : BasePool := (.node gPool1p51_pool51_part_0415
    gPool1p51_pool51_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0420 : BasePool := (.leaf ⟨((-805,
    -3836, 2848), (4220, -1925, -1400), (2240, 2248, 3661)), 4, 6, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0421 : BasePool := (.leaf ⟨((-2915, -124,
    -3868), (620, 4765, -620), (3820, -868, -2851)), 4, 6, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0422 : BasePool := (.node gPool1p51_pool51_part_0420
    gPool1p51_pool51_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0423 : BasePool := (.leaf ⟨((1075, 1720,
    -4400), (3896, -2875, -172), (-2672, -3500, -2021)), 1, 2, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0424 : BasePool := (.leaf ⟨((-595, 1640, 4520),
    (3400, -3077, 1564), (3400, 3364, -773)), 1, 5, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0425 : BasePool := (.node gPool1p51_pool51_part_0423
    gPool1p51_pool51_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0426 : BasePool := (.node gPool1p51_pool51_part_0422
    gPool1p51_pool51_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0427 : BasePool := (.node gPool1p51_pool51_part_0419
    gPool1p51_pool51_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0428 : BasePool := (.leaf ⟨((-605, 3988, -2684), (3740,
    -1309, -2788), (-3020, -2420, -2915)), 1, 6, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0429 : BasePool := (.leaf ⟨((1445, 3280, -3260), (1360,
    2963, 3584), (4420, -1984, -37)), 4, 5, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0430 : BasePool := (.node gPool1p51_pool51_part_0428
    gPool1p51_pool51_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0431 : BasePool := (.leaf ⟨((3635, 3080, -880), (-1144,
    5,
    -4708), (-2992, 3740, 731)), 1, 3, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0432 : BasePool := (.leaf ⟨((2917,
    256, -3860), (-2144, -3917, -1880), (-3220, 2840, -2245)), 1, 1, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0433 : BasePool := (.node gPool1p51_pool51_part_0431
    gPool1p51_pool51_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0434 : BasePool := (.node gPool1p51_pool51_part_0430
    gPool1p51_pool51_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0435 : BasePool := (.leaf ⟨((-635, -4280, -2180), (4664,
    -1075, 752), (-1148, -2000, 4261)), 1, 2, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0436 : BasePool := (.leaf ⟨((635, -4732, 824), (4420,
    901,
    1768), (-1880, 520, 4435)), 1, 5, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0437 : BasePool := (.node gPool1p51_pool51_part_0435
    gPool1p51_pool51_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0438 : BasePool := (.leaf ⟨((4165, -1496, -1972), (1720,
    4525, 200), (1780, -872, 4421)), 2, 6, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0439 : BasePool := (.leaf ⟨((-1741,
    112, 4520), (3280, 3365, 1180), (-3112, 3484, -1285)), 3, 1, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0440 : BasePool := (.node gPool1p51_pool51_part_0438
    gPool1p51_pool51_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0441 : BasePool := (.node gPool1p51_pool51_part_0437
    gPool1p51_pool51_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0442 : BasePool := (.node gPool1p51_pool51_part_0434
    gPool1p51_pool51_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0443 : BasePool := (.node gPool1p51_pool51_part_0427
    gPool1p51_pool51_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0444 : BasePool := (.node gPool1p51_pool51_part_0412
    gPool1p51_pool51_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0445 : BasePool := (.leaf ⟨((-1115, -4336, 1852), (3920,
    205, 2840), (-2620, 2152, 3461)),
    3, 5, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0446 : BasePool := (.leaf ⟨((1955, -3332, 2924), (3860,
    2851, 668), (-2180, 2060, 3805)), 3, 5, 6,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0447 : BasePool := (.node gPool1p51_pool51_part_0445
    gPool1p51_pool51_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0448 : BasePool := (.leaf ⟨((205, -4816, -488), (80,
    -485,
    4820), (-4840, -212, 59)), 3, 5, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0449 : BasePool := (.leaf ⟨((2915, -3428, 1796), (3020,
    3421, 1628), (-2420, 140, 4195)), 3, 5, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0450 : BasePool := (.node gPool1p51_pool51_part_0448
    gPool1p51_pool51_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0451 : BasePool := (.node gPool1p51_pool51_part_0447
    gPool1p51_pool51_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0452 : BasePool := (.leaf ⟨((-731, 3740, 2992), (-4708,
    -5,
    -1144), (-880, -3080, 3635)), 3, 2, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0453 : BasePool := (.leaf ⟨((-5, -1144, 4708), (3080,
    -3635,
    -880), (3740, 2992, 731)), 3, 5, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0454 : BasePool := (.node gPool1p51_pool51_part_0452
    gPool1p51_pool51_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0455 : BasePool := (.leaf ⟨((-1507, -3476, -3020), (-476,
    -3043, 3740), (-4580, 1460, 605)), 4, 1, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0456 : BasePool := (.leaf ⟨((1757, -3260, -3124), (-1300,
    2845, -3700), (4324, 2180, 157)), 3, 2, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0457 : BasePool := (.node gPool1p51_pool51_part_0455
    gPool1p51_pool51_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0458 : BasePool := (.node gPool1p51_pool51_part_0454
    gPool1p51_pool51_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0459 : BasePool := (.node gPool1p51_pool51_part_0451
    gPool1p51_pool51_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0460 : BasePool := (.leaf ⟨((2405, 3980, -1360), (3700,
    -2747, -1496), (-2000, -296, -4403)), 1, 5,
    1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0461 : BasePool := (.leaf ⟨((3259, -2840, -2188), (2312,
    -595, 4216), (-2740, -3880, 955)), 2, 2, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0462 : BasePool := (.node gPool1p51_pool51_part_0460
    gPool1p51_pool51_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0463 : BasePool := (.leaf ⟨((4435, -1928, 296), (1880,
    4421,
    628), (-520, -460, 4795)), 2, 5, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0464 : BasePool := (.leaf ⟨((-2555, 1720, 3740), (3656,
    -1075, 2992), (1892, 4400, -731)), 2, 3, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0465 : BasePool := (.node gPool1p51_pool51_part_0463
    gPool1p51_pool51_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0466 : BasePool := (.node gPool1p51_pool51_part_0462
    gPool1p51_pool51_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0467 : BasePool := (.leaf ⟨((3589, -2552, -2020), (-3080,
    -3635, -880), (-1052, 1936, -4315)), 2, 4, 13,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0468 : BasePool := (.leaf ⟨((349, 980, 4732), (3332,
    -3485,
    476), (3500, 3220, -925)), 3, 2, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0469 : BasePool := (.node gPool1p51_pool51_part_0467
    gPool1p51_pool51_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0470 : BasePool := (.leaf ⟨((-595, 3880, 2840), (-4216,
    955,
    -2188), (-2312, -2740, 3259)), 3, 2, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0471 : BasePool := (.leaf ⟨((-901, -2300, -4168), (-3332,
    -2725, 2224), (-3400, 3280, -1075)), 3, 2, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0472 : BasePool := (.node gPool1p51_pool51_part_0470
    gPool1p51_pool51_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0473 : BasePool := (.node gPool1p51_pool51_part_0469
    gPool1p51_pool51_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0474 : BasePool := (.node gPool1p51_pool51_part_0466
    gPool1p51_pool51_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0475 : BasePool := (.node gPool1p51_pool51_part_0459
    gPool1p51_pool51_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0476 : BasePool := (.leaf ⟨((-187, 4840, 116), (-4760,
    -205,
    880), (884, -80, 4763)), 3, 3,
    18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0477 : BasePool := (.leaf ⟨((-595, -4520, 1640), (-3400,
    -773, -3364), (3400, -1564, -3077)), 3, 5, 18,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0478 : BasePool := (.node gPool1p51_pool51_part_0476
    gPool1p51_pool51_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0479 : BasePool := (.leaf ⟨((2125, -3400, 2720), (-3208,
    -3269, -1580), (2944, -1108, -3685)), 4, 1,
    14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0480 : BasePool := (.leaf ⟨((-901, 1432, 4540), (4760,
    205,
    880), (68, 4624, -1445)), 4, 1, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0481 : BasePool := (.node gPool1p51_pool51_part_0479
    gPool1p51_pool51_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0482 : BasePool := (.node gPool1p51_pool51_part_0478
    gPool1p51_pool51_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0483 : BasePool := (.leaf ⟨((901, 4760, 68), (-4568, 845,
    1376), (1340, -320, 4645)), 4, 2, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0484 : BasePool := (.leaf ⟨((-4763, 80, 884), (-880, 205,
    -4760), (-116, -4840, -187)), 4, 3, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0485 : BasePool := (.node gPool1p51_pool51_part_0483
    gPool1p51_pool51_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0486 : BasePool := (.leaf ⟨((157, 3860, 2924), (-3740,
    1955,
    -2380), (-3076, -2180, 3043)), 4, 3, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0487 : BasePool := (.leaf ⟨((-3043, 724, 3700), (476,
    -4643,
    1300), (3740, 1180, 2845)), 4, 4, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0488 : BasePool := (.node gPool1p51_pool51_part_0486
    gPool1p51_pool51_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0489 : BasePool := (.node gPool1p51_pool51_part_0485
    gPool1p51_pool51_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0490 : BasePool := (.node gPool1p51_pool51_part_0482
    gPool1p51_pool51_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0491 : BasePool := (.leaf ⟨((-355, 196, 4828), (-4820,
    -355,
    -340), (340, -4828, 221)), 4, 5, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0492 : BasePool := (.leaf ⟨((-1955, -4060, -1780), (-340,
    2077, -4364), (4420, -1636, -1123)), 4, 5, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0493 : BasePool := (.node gPool1p51_pool51_part_0491
    gPool1p51_pool51_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0494 : BasePool := (.leaf ⟨((-35, 4436, -1948), (-4580,
    605,
    1460), (1580, 1852, 4189)), 4, 6, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0495 : BasePool := (.leaf ⟨((-221, 340, -4828), (4828,
    355,
    -196), (340, -4820, -355)), 2, 2, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0496 : BasePool := (.node gPool1p51_pool51_part_0494
    gPool1p51_pool51_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0497 : BasePool := (.node gPool1p51_pool51_part_0493
    gPool1p51_pool51_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0498 : BasePool := (.leaf ⟨((1531, 3560, 2908), (-392,
    3155,
    -3656), (-4580, 920, 1285)), 3, 2, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0499 : BasePool := (.leaf ⟨((-1379, 3628, 2900), (-4580,
    -1565, -220), (772, -2804, 3875)), 2, 1, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0500 : BasePool := (.node gPool1p51_pool51_part_0498
    gPool1p51_pool51_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0501 : BasePool := (.leaf ⟨((4261, 1060, 2048), (548,
    -4645,
    1264), (2240, -880, -4205)), 2, 2, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0502 : BasePool := (.leaf ⟨((255, 4770, -810), (3978,
    255,
    2754), (2754, -810, -3903)), 0, 2, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0503 : BasePool := (.node gPool1p51_pool51_part_0501
    gPool1p51_pool51_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0504 : BasePool := (.node gPool1p51_pool51_part_0500
    gPool1p51_pool51_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0505 : BasePool := (.node gPool1p51_pool51_part_0497
    gPool1p51_pool51_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0506 : BasePool := (.node gPool1p51_pool51_part_0490
    gPool1p51_pool51_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0507 : BasePool := (.node gPool1p51_pool51_part_0475
    gPool1p51_pool51_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0508 : BasePool := (.node gPool1p51_pool51_part_0444
    gPool1p51_pool51_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0509 : BasePool := (.node gPool1p51_pool51_part_0381
    gPool1p51_pool51_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p51_pool51_part_0510 : BasePool := (.node gPool1p51_pool51_part_0254
    gPool1p51_pool51_part_0509)

/-- Generated certificate root. -/
noncomputable def pool51 : BasePool := gPool1p51_pool51_part_0510

theorem pool51_ok : poolValid 17 19 dirs17 dirs19 pool51 = true := by
  decide +kernel

end Sun273568.Quad.Geo1
