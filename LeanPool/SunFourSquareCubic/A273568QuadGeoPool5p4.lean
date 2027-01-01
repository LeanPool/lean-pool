/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable5

/-! # Quad Geo Pool5p4 -/

@[expose] public section

namespace Sun273568.Quad.Geo5
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool4` for the quad geo pool5p4 case. -/
noncomputable abbrev gPool5p4_pool4_part_0000 : BasePool := (.leaf ⟨((-5047, -4154, -490), (-4054,
    5047, -1030), (1030, -490, -6455)), 3, 4, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0001 : BasePool := (.leaf ⟨((-5575, -350, -3430), (-1778,
    5879,
    2290), (2954, 2878, -5095)), 3, 4, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0002 : BasePool := (.node gPool5p4_pool4_part_0000
    gPool5p4_pool4_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0003 : BasePool := (.leaf ⟨((5593, -574, 3370), (3326,
    2407,
    -5110), (-790, 6070, 2345)), 3, 4, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0004 : BasePool := (.leaf ⟨((-5063, 2834, -3050), (334,
    5063,
    4150),
    (4150, 3050, -4055)), 3, 4, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0005 : BasePool := (.node gPool5p4_pool4_part_0003
    gPool5p4_pool4_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0006 : BasePool := (.node gPool5p4_pool4_part_0002
    gPool5p4_pool4_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0007 : BasePool := (.leaf ⟨((5401, 182, -3710), (490, 6455,
    1030), (3682, -1126, 5305)), 3, 4, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0008 : BasePool := (.leaf ⟨((4153, -3754, -3410), (3254,
    5353,
    -1930),
    (3890, -470, 5255)), 3, 4, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0009 : BasePool := (.node gPool5p4_pool4_part_0007
    gPool5p4_pool4_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0010 : BasePool := (.leaf ⟨((5879, -2522, 1430), (1430,
    5335,
    3530),
    (-2522, -2854, 5335)), 3, 4, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0011 : BasePool := (.leaf ⟨((-5431, -2042, 3050), (-3670,
    2935, -4570), (58,
    -5494, -3575)), 3, 4, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0012 : BasePool := (.node gPool5p4_pool4_part_0010
    gPool5p4_pool4_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0013 : BasePool := (.node gPool5p4_pool4_part_0009
    gPool5p4_pool4_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0014 : BasePool := (.node gPool5p4_pool4_part_0006
    gPool5p4_pool4_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0015 : BasePool := (.leaf ⟨((-3863, 1934, 4930), (1234,
    6263, -1490), (-5150, 50, -4055)), 3, 4, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0016 : BasePool := (.leaf ⟨((4039, 3098, -4130), (4570,
    -4585,
    1030), (-2402, -3514, -4985)), 3, 4, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0017 : BasePool := (.node gPool5p4_pool4_part_0015
    gPool5p4_pool4_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0018 : BasePool := (.leaf ⟨((-6505, 790, 170), (-58, 919,
    -6490), (-806, -6442, -905)), 3, 4, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0019 : BasePool := (.leaf ⟨((-3689, 4802, -2510), (-5410,
    -3095,
    2030), (302, 3214, 5705)), 3, 4, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0020 : BasePool := (.node gPool5p4_pool4_part_0018
    gPool5p4_pool4_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0021 : BasePool := (.node gPool5p4_pool4_part_0017
    gPool5p4_pool4_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0022 : BasePool := (.leaf ⟨((-7, -1274, -6430), (-2374,
    -5993, 1190), (-6110, 2330, -455)), 3, 4, 19, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0023 : BasePool := (.leaf ⟨((-4265, -1030, 4870), (2182,
    -6151,
    610), (4474, 2018, 4345)), 3, 4, 19, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0024 : BasePool := (.node gPool5p4_pool4_part_0022
    gPool5p4_pool4_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0025 : BasePool := (.leaf ⟨((1625, -902, -6286), (-4550,
    4361,
    -1802), (4430, 4810, 455)), 3, 5, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0026 : BasePool := (.leaf ⟨((-1465, 202, 6386), (-3130,
    5689,
    -898),
    (-5570, -3250, -1175)), 3, 5, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0027 : BasePool := (.node gPool5p4_pool4_part_0025
    gPool5p4_pool4_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0028 : BasePool := (.node gPool5p4_pool4_part_0024
    gPool5p4_pool4_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0029 : BasePool := (.node gPool5p4_pool4_part_0021
    gPool5p4_pool4_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0030 : BasePool := (.node gPool5p4_pool4_part_0014
    gPool5p4_pool4_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0031 : BasePool := (.leaf ⟨((-2455, 6046,
    -622), (-3470, -1945, -5210), (-4990, -1622, 3929)), 3, 5, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0032 : BasePool := (.leaf ⟨((-3865, 1414,
    5102), (3130, 5705, 790), (-4270, 2902, -4039)), 3, 5, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0033 : BasePool := (.node gPool5p4_pool4_part_0031
    gPool5p4_pool4_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0034 : BasePool := (.leaf ⟨((-5495, -2086,
    2902), (-2330, -1945, -5810), (2710, -5902, 889)), 3, 5, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0035 : BasePool := (.leaf ⟨((5735, 2302, 2186),
    (-3170, 3911, 4198), (170, -4730, 4535)), 3, 5, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0036 : BasePool := (.node gPool5p4_pool4_part_0034
    gPool5p4_pool4_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0037 : BasePool := (.node gPool5p4_pool4_part_0033
    gPool5p4_pool4_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0038 : BasePool := (.leaf ⟨((-3865,
    -1538, 5066), (4930, 1241, 4138), (-1930, 6250, 425)), 3, 5, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0039 : BasePool := (.leaf ⟨((3095, -4430,
    3710), (-5410, -743, 3626), (-2030, -4774, -4007)), 3, 5, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0040 : BasePool := (.node gPool5p4_pool4_part_0038
    gPool5p4_pool4_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0041 : BasePool := (.leaf ⟨((5945,
    -1010, 2570), (2050, -2473, -5714), (1850, 5986, -1927)), 3, 5, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0042 : BasePool := (.leaf ⟨((-5495,
    3566, 238), (-1070, -1225, -6350), (-3410, -5362, 1609)), 3, 5, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0043 : BasePool := (.node gPool5p4_pool4_part_0041
    gPool5p4_pool4_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0044 : BasePool := (.node gPool5p4_pool4_part_0040
    gPool5p4_pool4_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0045 : BasePool := (.node gPool5p4_pool4_part_0037
    gPool5p4_pool4_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0046 : BasePool := (.leaf ⟨((-3815, 5174, 1282), (70, 1625,
    -6350), (-5330, -3682, -1001)), 3, 5, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0047 : BasePool := (.leaf ⟨((3305, -3698, 4286), (590,
    5161,
    3998), (-5630, -1630, 2935)), 3, 5, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0048 : BasePool := (.node gPool5p4_pool4_part_0046
    gPool5p4_pool4_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0049 : BasePool := (.leaf ⟨((5735, 2434, -2038), (-530,
    -3415,
    -5570), (-3130, 5038, -2791)), 3, 5, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0050 : BasePool := (.leaf ⟨((6055, 1562, 1966), (2390,
    -5159,
    -3262), (770, 3730, -5335)), 3, 5, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0051 : BasePool := (.node gPool5p4_pool4_part_0049
    gPool5p4_pool4_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0052 : BasePool := (.node gPool5p4_pool4_part_0048
    gPool5p4_pool4_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0053 : BasePool := (.leaf ⟨((5255, -3590, -1570), (-2710,
    -1433, -5794), (2830, 5294, -2633)), 3,
    5, 20, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0054 : BasePool := (.leaf ⟨((3655, -4990, 2170), (-1870,
    1303,
    6146), (-5110, -4046, -697)), 3, 6, 2,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0055 : BasePool := (.node gPool5p4_pool4_part_0053
    gPool5p4_pool4_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0056 : BasePool := (.leaf ⟨((4055, -3050, -4150), (4090,
    -1303, 4954), (-3130, -5654, 1097)), 3, 6,
    4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0057 : BasePool := (.leaf ⟨((425, 4138, 5066), (-6250,
    -1241,
    1538), (1930, -4930, 3865)), 3, 6, 4,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0058 : BasePool := (.node gPool5p4_pool4_part_0056
    gPool5p4_pool4_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0059 : BasePool := (.node gPool5p4_pool4_part_0055
    gPool5p4_pool4_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0060 : BasePool := (.node gPool5p4_pool4_part_0052
    gPool5p4_pool4_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0061 : BasePool := (.node gPool5p4_pool4_part_0045
    gPool5p4_pool4_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0062 : BasePool := (.node gPool5p4_pool4_part_0030
    gPool5p4_pool4_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0063 : BasePool := (.leaf ⟨((6055, 158, 2506), (2290,
    -3031,
    -5342),
    (1030, 5810, -2855)), 3, 6, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0064 : BasePool := (.leaf ⟨((-5705, -3130, 790), (-2390,
    3017,
    -5306), (2170,
    -4906, -3767)), 3, 6, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0065 : BasePool := (.node gPool5p4_pool4_part_0063
    gPool5p4_pool4_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0066 : BasePool := (.leaf ⟨((-1465, 2578, 5846), (5230,
    3929,
    -422),
    (-3670, 4570, -2935)), 3, 6, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0067 : BasePool := (.leaf ⟨((6025, 554, -2522), (1430,
    4615,
    4430), (2150,
    -4622, 4121)), 3, 6, 19, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0068 : BasePool := (.node gPool5p4_pool4_part_0066
    gPool5p4_pool4_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0069 : BasePool := (.node gPool5p4_pool4_part_0065
    gPool5p4_pool4_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0070 : BasePool := (.leaf ⟨((-2455, -218, 6074), (-5210,
    3449,
    -1982), (-3130, -5570, -1465)), 3, 6, 20, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0071 : BasePool := (.leaf ⟨((4265, -4430, -2270), (2098,
    -1111,
    6110), (-4514, -4702, 695)), 4, 1, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0072 : BasePool := (.node gPool5p4_pool4_part_0070
    gPool5p4_pool4_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0073 : BasePool := (.leaf ⟨((-3865, 3130, 4270), (-4502,
    839,
    -4690), (-2786, -5698, 1655)), 4, 1, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0074 : BasePool := (.leaf ⟨((4391, -4262, 2350), (-4790,
    -4345,
    1070), (862, -2434, -6025)), 4, 1, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0075 : BasePool := (.node gPool5p4_pool4_part_0073
    gPool5p4_pool4_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0076 : BasePool := (.node gPool5p4_pool4_part_0072
    gPool5p4_pool4_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0077 : BasePool := (.node gPool5p4_pool4_part_0069
    gPool5p4_pool4_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0078 : BasePool := (.leaf ⟨((-5353, 3646,
    -1010), (-3746, -5353, 530), (-530, 1010, 6455)), 4, 1, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0079 : BasePool := (.leaf ⟨((-4697, 2954, -3490),
    (3046, 5753, 770), (3410, -1070, -5495)), 4, 1, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0080 : BasePool := (.node gPool5p4_pool4_part_0078
    gPool5p4_pool4_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0081 : BasePool := (.leaf ⟨((4697, 3046, -3410),
    (2954, -5753, -1070), (-3490, -770, -5495)), 4, 1, 19, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0082 : BasePool := (.leaf ⟨((3481, -5542, -370),
    (-1030, -215, -6470), (5458, 3494, -985)), 4, 1, 19, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0083 : BasePool := (.node gPool5p4_pool4_part_0081
    gPool5p4_pool4_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0084 : BasePool := (.node gPool5p4_pool4_part_0080
    gPool5p4_pool4_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0085 : BasePool := (.leaf ⟨((4121,
    -2522, -4430), (-2150, -6025, 1430), (-4622, 554, -4615)), 4, 1, 20, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0086 : BasePool := (.leaf ⟨((-4471,
    2350, -4178), (4222, -775, -4954), (-2270, -6070, -985)), 4, 2, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0087 : BasePool := (.node gPool5p4_pool4_part_0085
    gPool5p4_pool4_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0088 : BasePool := (.leaf ⟨((3143,
    -1910, -5426), (-550, 6055, -2450), (5726, 1630, 2743)), 4, 2, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0089 : BasePool := (.leaf ⟨((1447, -6250,
    1346), (2570, -695, -5990), (5854, 1850, 2297)), 4, 2, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0090 : BasePool := (.node gPool5p4_pool4_part_0088
    gPool5p4_pool4_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0091 : BasePool := (.node gPool5p4_pool4_part_0087
    gPool5p4_pool4_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0092 : BasePool := (.node gPool5p4_pool4_part_0084
    gPool5p4_pool4_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0093 : BasePool := (.node gPool5p4_pool4_part_0077
    gPool5p4_pool4_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0094 : BasePool := (.leaf ⟨((-4873, -2030, 3886), (-2030,
    -4105, -4690), (3886, -4690, 2423)), 4, 2, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0095 : BasePool := (.leaf ⟨((-4361, -4810, 902), (-1802,
    455,
    -6286), (4550, -4430, -1625)), 4, 2, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0096 : BasePool := (.node gPool5p4_pool4_part_0094
    gPool5p4_pool4_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0097 : BasePool := (.leaf ⟨((6185, -2030, -770), (-1246,
    -1415, -6278), (1778, 6070, -1721)), 4, 2, 6,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0098 : BasePool := (.leaf ⟨((3911, -3170, 4198), (-2302,
    -5735, -2186), (4730, -170, -4535)), 4, 2, 7,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0099 : BasePool := (.node gPool5p4_pool4_part_0097
    gPool5p4_pool4_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0100 : BasePool := (.node gPool5p4_pool4_part_0096
    gPool5p4_pool4_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0101 : BasePool := (.leaf ⟨((1015, -6430, 770), (6014,
    1225,
    2302), (-2402, 350, 6089)), 4,
    2, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0102 : BasePool := (.leaf ⟨((-4265, 2270, 4430), (4514,
    -695,
    4702), (2098, 6110, -1111)), 4, 2, 8,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0103 : BasePool := (.node gPool5p4_pool4_part_0101
    gPool5p4_pool4_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0104 : BasePool := (.leaf ⟨((695, -2570, -5990), (26, 6025,
    -2582), (6518, 250, 649)), 4, 2, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0105 : BasePool := (.leaf ⟨((425, 1930, 6250), (2554,
    -5815,
    1622), (6022, 2330, -1129)), 4, 2, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0106 : BasePool := (.node gPool5p4_pool4_part_0104
    gPool5p4_pool4_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0107 : BasePool := (.node gPool5p4_pool4_part_0103
    gPool5p4_pool4_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0108 : BasePool := (.node gPool5p4_pool4_part_0100
    gPool5p4_pool4_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0109 : BasePool := (.leaf ⟨((1015, -3370, -5530), (-5606,
    2345, -2458), (3242, 5110,
    -2519)), 4, 2, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0110 : BasePool := (.leaf ⟨((5977, 2450, -1114), (-2290,
    6055,
    1030), (1414, -550,
    6377)), 4, 2, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0111 : BasePool := (.node gPool5p4_pool4_part_0109
    gPool5p4_pool4_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0112 : BasePool := (.leaf ⟨((6263, 790, -1766), (1850,
    -695,
    6250), (566, -6470,
    -887)), 4, 2, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0113 : BasePool := (.leaf ⟨((-2105, -1630, 5990), (5234,
    2935,
    2638), (-3338, 5630, 359)),
    4, 3, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0114 : BasePool := (.node gPool5p4_pool4_part_0112
    gPool5p4_pool4_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0115 : BasePool := (.node gPool5p4_pool4_part_0111
    gPool5p4_pool4_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0116 : BasePool := (.leaf ⟨((3655, -2170, -4990), (-3226,
    -5705, 118), (-4382, 2390,
    -4249)), 4, 3, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0117 : BasePool := (.leaf ⟨((-1625, 4430, 4550), (-6286,
    -455,
    -1802), (-902, -4810,
    4361)), 4, 3, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0118 : BasePool := (.node gPool5p4_pool4_part_0116
    gPool5p4_pool4_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0119 : BasePool := (.leaf ⟨((5033, 3370, 2506), (-2330,
    5495,
    -2710), (-3494, 1190,
    5417)), 4, 3, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0120 : BasePool := (.leaf ⟨((-3575, 4430, -3250), (1826,
    4615,
    4282), (5182, 1430, -3751)),
    4, 3, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0121 : BasePool := (.node gPool5p4_pool4_part_0119
    gPool5p4_pool4_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0122 : BasePool := (.node gPool5p4_pool4_part_0118
    gPool5p4_pool4_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0123 : BasePool := (.node gPool5p4_pool4_part_0115
    gPool5p4_pool4_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0124 : BasePool := (.node gPool5p4_pool4_part_0108
    gPool5p4_pool4_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0125 : BasePool := (.node gPool5p4_pool4_part_0093
    gPool5p4_pool4_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0126 : BasePool := (.node gPool5p4_pool4_part_0062
    gPool5p4_pool4_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0127 : BasePool := (.leaf ⟨((4649, -3110, 3418),
    (-4618, -3305, 3274), (170, -4730, -4535)), 4, 3, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0128 : BasePool := (.leaf ⟨((-1609, 5770, 2662), (3638,
    -1415, 5266), (5210, 2770, -2855)), 4, 3, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0129 : BasePool := (.node gPool5p4_pool4_part_0127
    gPool5p4_pool4_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0130 : BasePool := (.leaf ⟨((-4087, 4030, 3166), (4510,
    905, 4670), (2434, 5090, -3337)), 4, 3, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0131 : BasePool := (.leaf ⟨((5465, -3470, 1030), (-3614,
    -5335,
    1202), (202, -1570, -6361)), 4, 3, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0132 : BasePool := (.node gPool5p4_pool4_part_0130
    gPool5p4_pool4_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0133 : BasePool := (.node gPool5p4_pool4_part_0129
    gPool5p4_pool4_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0134 : BasePool := (.leaf ⟨((-985, 6070, -2270),
    (-4954, 775, 4222), (4178, 2350, 4471)), 4, 3, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0135 : BasePool := (.leaf ⟨((5255, -470, -3890), (3814,
    2105, 4898), (898, -6190, 1961)), 4, 3, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0136 : BasePool := (.node gPool5p4_pool4_part_0134
    gPool5p4_pool4_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0137 : BasePool := (.leaf ⟨((3977, -5210, -86), (-4730,
    -3655, 2690), (-2186, -1570, -5977)), 4, 3, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0138 : BasePool := (.leaf ⟨((6263, 1930, -134), (-1370,
    4745,
    4310), (1366, -4090, 4937)), 4, 3, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0139 : BasePool := (.node gPool5p4_pool4_part_0137
    gPool5p4_pool4_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0140 : BasePool := (.node gPool5p4_pool4_part_0136
    gPool5p4_pool4_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0141 : BasePool := (.node gPool5p4_pool4_part_0133
    gPool5p4_pool4_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0142 : BasePool := (.leaf ⟨((-3143, -3850,
    4274), (2710, 3305, 4970), (-5074, 4150, 7)), 4, 3, 19, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0143 : BasePool := (.leaf ⟨((-5879, -2878, 350),
    (2290, -5095, -3430), (1778, -2954, 5575)), 4, 4, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0144 : BasePool := (.node gPool5p4_pool4_part_0142
    gPool5p4_pool4_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0145 : BasePool := (.leaf ⟨((1225, 2150,
    -6070), (4438, -4759, -790), (-4666, -3962, -2345)), 4, 4, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0146 : BasePool := (.leaf ⟨((-5353, 3754,
    -470), (3254, 4153, -3890), (-1930, -3410, -5255)), 4, 4, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0147 : BasePool := (.node gPool5p4_pool4_part_0145
    gPool5p4_pool4_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0148 : BasePool := (.node gPool5p4_pool4_part_0144
    gPool5p4_pool4_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0149 : BasePool := (.leaf ⟨((695, -6110, -2270), (4702,
    -1111,
    4430), (-4514, -2098, 4265)), 4, 4, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0150 : BasePool := (.leaf ⟨((-4985, 4130, -1030), (2402,
    4039,
    4570), (3514, 3098, -4585)), 4, 4, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0151 : BasePool := (.node gPool5p4_pool4_part_0149
    gPool5p4_pool4_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0152 : BasePool := (.leaf ⟨((6295, 590, 1730), (1822,
    -2521,
    -5770), (146, 6022, -2585)), 4, 4, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0153 : BasePool := (.leaf ⟨((5671,
    3122, -1030), (3010, -4105, 4130), (1322, -4046, -4985)), 4, 4, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0154 : BasePool := (.node gPool5p4_pool4_part_0152
    gPool5p4_pool4_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0155 : BasePool := (.node gPool5p4_pool4_part_0151
    gPool5p4_pool4_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0156 : BasePool := (.node gPool5p4_pool4_part_0148
    gPool5p4_pool4_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0157 : BasePool := (.node gPool5p4_pool4_part_0141
    gPool5p4_pool4_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0158 : BasePool := (.leaf ⟨((-2711, 4898, 3410), (-3410,
    -4345, 3530), (4898, -314, 4345)), 4, 4,
    16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0159 : BasePool := (.leaf ⟨((-5689, 202, 3250), (-3130,
    1465,
    -5570), (-898, -6386, -1175)), 4, 4, 18,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0160 : BasePool := (.node gPool5p4_pool4_part_0158
    gPool5p4_pool4_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0161 : BasePool := (.leaf ⟨((5495, 3490, -770), (1982,
    -4151,
    -4670), (-2974, 3682, -4535)), 4, 4,
    18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0162 : BasePool := (.leaf ⟨((5801, 1282, 2770), (-2290,
    -2105,
    5770), (2018, -6074, -1415)), 4, 4, 19,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0163 : BasePool := (.node gPool5p4_pool4_part_0161
    gPool5p4_pool4_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0164 : BasePool := (.node gPool5p4_pool4_part_0160
    gPool5p4_pool4_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0165 : BasePool := (.leaf ⟨((4697, -146, 4570), (-4546,
    553,
    4690), (-490, -6530, 295)), 4,
    4, 19, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0166 : BasePool := (.leaf ⟨((6185, 1834, 1162), (-2170,
    5335,
    3130), (-70, -3338, 5641)), 4, 5, 2,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0167 : BasePool := (.node gPool5p4_pool4_part_0165
    gPool5p4_pool4_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0168 : BasePool := (.leaf ⟨((-695, 2270, 6110), (-3250,
    -5447,
    1654), (5650, -2854, 1703)), 4, 5, 4,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0169 : BasePool := (.leaf ⟨((5255, -3866, -638), (-1930,
    -1625, -6050), (3410, 5038, -2441)), 4, 5, 4,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0170 : BasePool := (.node gPool5p4_pool4_part_0168
    gPool5p4_pool4_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0171 : BasePool := (.node gPool5p4_pool4_part_0167
    gPool5p4_pool4_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0172 : BasePool := (.node gPool5p4_pool4_part_0164
    gPool5p4_pool4_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0173 : BasePool := (.leaf ⟨((-5815, -146, 3022), (-1070,
    -6025, -2350), (2830,
    -2578, 5321)), 4, 5, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0174 : BasePool := (.leaf ⟨((-3305, 5630, 590), (-2350,
    -743,
    -6074), (-5150, -3274,
    2393)), 4, 5, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0175 : BasePool := (.node gPool5p4_pool4_part_0173
    gPool5p4_pool4_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0176 : BasePool := (.leaf ⟨((-4345, 1594, 4642), (4570,
    3575,
    3050), (-1790, 5258,
    -3481)), 4, 5, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0177 : BasePool := (.leaf ⟨((-2105, 5990, -1630), (-4090,
    -2633, -4394), (-4670, -394,
    4583)), 4, 5, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0178 : BasePool := (.node gPool5p4_pool4_part_0176
    gPool5p4_pool4_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0179 : BasePool := (.node gPool5p4_pool4_part_0175
    gPool5p4_pool4_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0180 : BasePool := (.leaf ⟨((-6055, -2510, 70), (2050,
    -5047,
    -3646),
    (1450, -3346, 5447)), 4, 5, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0181 : BasePool := (.leaf ⟨((-3655, 3226, -4382), (2170,
    5705,
    2390), (4990,
    -118, -4249)), 4, 5, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0182 : BasePool := (.node gPool5p4_pool4_part_0180
    gPool5p4_pool4_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0183 : BasePool := (.leaf ⟨((295, 1358, -6406), (-4690,
    4519,
    742), (4570,
    4550, 1175)), 4, 5, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0184 : BasePool := (.leaf ⟨((6265, 746, 1778), (-1030,
    -3815,
    5230), (1630, -5278,
    -3529)), 4, 5, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0185 : BasePool := (.node gPool5p4_pool4_part_0183
    gPool5p4_pool4_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0186 : BasePool := (.node gPool5p4_pool4_part_0182
    gPool5p4_pool4_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0187 : BasePool := (.node gPool5p4_pool4_part_0179
    gPool5p4_pool4_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0188 : BasePool := (.node gPool5p4_pool4_part_0172
    gPool5p4_pool4_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0189 : BasePool := (.node gPool5p4_pool4_part_0157
    gPool5p4_pool4_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0190 : BasePool := (.leaf ⟨((1975, -2374, -5782),
    (-70, 6055, -2510), (6250, 818, 1799)), 4, 5, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0191 : BasePool := (.leaf ⟨((-3305, 5570, 1010), (-5150,
    -2473, -3214), (-2350, -2414, 5623)), 4, 5, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0192 : BasePool := (.node gPool5p4_pool4_part_0190
    gPool5p4_pool4_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0193 : BasePool := (.leaf ⟨((-4345, 2830, -4010),
    (-1790, 4073, 4814), (4570, 4286, -1927)), 4, 5, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0194 : BasePool := (.leaf ⟨((6265, 1922, -154), (-1870,
    5929, -2078), (-470, 2030, 6215)), 4, 5, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0195 : BasePool := (.node gPool5p4_pool4_part_0193
    gPool5p4_pool4_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0196 : BasePool := (.node gPool5p4_pool4_part_0192
    gPool5p4_pool4_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0197 : BasePool := (.leaf ⟨((6025, 554, 2522),
    (1430, 4615, -4430), (-2150, 4622, 4121)), 4, 5, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0198 : BasePool := (.leaf ⟨((-6265, -1802, -686),
    (-470, 3689, -5398), (1870, -5110, -3655)), 4, 5, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0199 : BasePool := (.node gPool5p4_pool4_part_0197
    gPool5p4_pool4_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0200 : BasePool := (.leaf ⟨((-3815, -1282,
    5174), (5330, -1001, 3682), (70, 6350, 1625)), 4, 5, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0201 : BasePool := (.leaf ⟨((6215, -434, 2038),
    (2030, -185, -6230), (470, 6538, -41)), 4, 5, 19, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0202 : BasePool := (.node gPool5p4_pool4_part_0200
    gPool5p4_pool4_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0203 : BasePool := (.node gPool5p4_pool4_part_0199
    gPool5p4_pool4_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0204 : BasePool := (.node gPool5p4_pool4_part_0196
    gPool5p4_pool4_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0205 : BasePool := (.leaf ⟨((1735,
    -4594, -4342), (-4030, 2665, -4430), (4870, 3842, -2119)), 4, 5, 20, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0206 : BasePool := (.leaf ⟨((1895,
    -5990, 1870), (2890, 2567, 5294), (-5570, -706, 3383)), 4, 6, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0207 : BasePool := (.node gPool5p4_pool4_part_0205
    gPool5p4_pool4_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0208 : BasePool := (.leaf ⟨((5735,
    -1766, 2638), (3130, 4055, -4090), (-530, 4838, 4391)), 4, 6, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0209 : BasePool := (.leaf ⟨((5095, -1654,
    -3778), (-1370, 4985, -4030), (3890, 3922, 3529)), 4, 6, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0210 : BasePool := (.node gPool5p4_pool4_part_0208
    gPool5p4_pool4_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0211 : BasePool := (.node gPool5p4_pool4_part_0207
    gPool5p4_pool4_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0212 : BasePool := (.leaf ⟨((-4345, 3190, 3730), (-4870,
    -2183, -3806), (-610, -5294, 3817)), 4, 6, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0213 : BasePool := (.leaf ⟨((6055, -2506, 158), (-1030,
    -2855,
    -5810), (2290, 5342, -3031)), 4, 6, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0214 : BasePool := (.node gPool5p4_pool4_part_0212
    gPool5p4_pool4_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0215 : BasePool := (.leaf ⟨((295, -4570, -4690), (-490,
    -4697,
    4546), (-6530, 146, -553)), 4, 6, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0216 : BasePool := (.leaf ⟨((-2345, 2066, 5762), (5330,
    -2345,
    3010), (3010, 5762, -841)), 4, 6, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0217 : BasePool := (.node gPool5p4_pool4_part_0215
    gPool5p4_pool4_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0218 : BasePool := (.node gPool5p4_pool4_part_0214
    gPool5p4_pool4_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0219 : BasePool := (.node gPool5p4_pool4_part_0211
    gPool5p4_pool4_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0220 : BasePool := (.node gPool5p4_pool4_part_0204
    gPool5p4_pool4_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0221 : BasePool := (.leaf ⟨((-4345, 778, 4846), (3190,
    -4471,
    3578), (3730, 4730, 2585)), 4,
    6, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0222 : BasePool := (.leaf ⟨((5705, -2390, 2170), (-3130,
    -3017, 4906), (-790, -5306, -3767)), 4, 6,
    12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0223 : BasePool := (.node gPool5p4_pool4_part_0221
    gPool5p4_pool4_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0224 : BasePool := (.leaf ⟨((6215, 2038, -434), (470, -41,
    6538), (2030, -6230, -185)), 4, 6, 16,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0225 : BasePool := (.leaf ⟨((3305, -3698, -4286), (590,
    5161,
    -3998), (5630, 1630, 2935)), 4, 6, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0226 : BasePool := (.node gPool5p4_pool4_part_0224
    gPool5p4_pool4_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0227 : BasePool := (.node gPool5p4_pool4_part_0223
    gPool5p4_pool4_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0228 : BasePool := (.leaf ⟨((3095, -5762, -434), (-3710,
    -2359, 4862), (-4430, -2050, -4375)), 4,
    6, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0229 : BasePool := (.leaf ⟨((1895, -4334, -4538), (-1870,
    4135, -4730), (5990, 2662, -41)), 4, 6, 18,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0230 : BasePool := (.node gPool5p4_pool4_part_0228
    gPool5p4_pool4_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0231 : BasePool := (.leaf ⟨((2455, -5770, 1910), (5210,
    937,
    -3866), (3130, 2966, 4937)), 4, 6, 19,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0232 : BasePool := (.leaf ⟨((-1945, 6250, -350), (6230,
    1897,
    -746), (-610, -554, -6503)), 4, 6, 19, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0233 : BasePool := (.node gPool5p4_pool4_part_0231
    gPool5p4_pool4_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0234 : BasePool := (.node gPool5p4_pool4_part_0230
    gPool5p4_pool4_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0235 : BasePool := (.node gPool5p4_pool4_part_0227
    gPool5p4_pool4_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0236 : BasePool := (.leaf ⟨((985, -5398, -3586), (-6070,
    -2039, 1402), (-2270, 3110,
    -5305)), 4, 6, 20, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0237 : BasePool := (.leaf ⟨((3933, 0, 5244), (0, -6555, 0),
    (5244, 0, -3933)), 0, 2, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0238 : BasePool := (.node gPool5p4_pool4_part_0236
    gPool5p4_pool4_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0239 : BasePool := (.leaf ⟨((5175, -3450, -2070), (-2070,
    -5175, 3450), (-3450, -2070, -5175)), 0, 0,
    16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0240 : BasePool := (.leaf ⟨((-4807, 874, 4370), (4370,
    2185,
    4370), (-874, 6118, -2185)), 3, 1, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0241 : BasePool := (.node gPool5p4_pool4_part_0239
    gPool5p4_pool4_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0242 : BasePool := (.node gPool5p4_pool4_part_0238
    gPool5p4_pool4_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0243 : BasePool := (.leaf ⟨((-4807, 874, -4370), (4370,
    2185,
    -4370), (874, -6118, -2185)), 4, 1,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0244 : BasePool := (.leaf ⟨((-4807, 4370, -874), (-874,
    -2185,
    -6118), (-4370, -4370, 2185)), 1, 3, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0245 : BasePool := (.node gPool5p4_pool4_part_0243
    gPool5p4_pool4_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0246 : BasePool := (.leaf ⟨((2875, -3680, -4600), (-3680,
    2875, -4600), (4600, 4600, -805)), 2, 0, 2,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0247 : BasePool := (.leaf ⟨((2645, 5980, 460), (-5060,
    1955,
    3680), (3220, -1840, 5405)), 4, 0, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0248 : BasePool := (.node gPool5p4_pool4_part_0246
    gPool5p4_pool4_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0249 : BasePool := (.node gPool5p4_pool4_part_0245
    gPool5p4_pool4_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0250 : BasePool := (.node gPool5p4_pool4_part_0242
    gPool5p4_pool4_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0251 : BasePool := (.node gPool5p4_pool4_part_0235
    gPool5p4_pool4_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0252 : BasePool := (.node gPool5p4_pool4_part_0220
    gPool5p4_pool4_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0253 : BasePool := (.node gPool5p4_pool4_part_0189
    gPool5p4_pool4_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0254 : BasePool := (.node gPool5p4_pool4_part_0126
    gPool5p4_pool4_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0255 : BasePool := (.leaf ⟨((5635, 920, -3220), (920, 5635,
    3220), (3220, -3220, 4715)), 4, 0, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0256 : BasePool := (.leaf ⟨((-5405, -460, -3680), (-3220,
    -2645, 5060),
    (-1840, 5980, 1955)), 3, 0, 19, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0257 : BasePool := (.node gPool5p4_pool4_part_0255
    gPool5p4_pool4_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0258 : BasePool := (.leaf ⟨((2645, 460, -5980), (3220,
    5405,
    1840),
    (5060, -3680, 1955)), 3, 0, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0259 : BasePool := (.leaf ⟨((1449, -3450, -5382), (-1518,
    5175, -3726), (6210,
    2070, 345)), 0, 3, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0260 : BasePool := (.node gPool5p4_pool4_part_0258
    gPool5p4_pool4_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0261 : BasePool := (.node gPool5p4_pool4_part_0257
    gPool5p4_pool4_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0262 : BasePool := (.leaf ⟨((5405, -1840, -3220), (-3680,
    -1955,
    -5060), (460, 5980, -2645)), 1, 0, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0263 : BasePool := (.leaf ⟨((4761, 4002, -2070), (-3450,
    5175,
    2070),
    (2898, -414, 5865)), 0, 4, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0264 : BasePool := (.node gPool5p4_pool4_part_0262
    gPool5p4_pool4_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0265 : BasePool := (.leaf ⟨((3705, -5130, -1710), (5130,
    2679,
    3078),
    (-1710, -3078, 5529)), 0, 6, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0266 : BasePool := (.leaf ⟨((-5405, 3220, 1840), (-460,
    2645,
    -5980), (-3680,
    -5060, -1955)), 1, 0, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0267 : BasePool := (.node gPool5p4_pool4_part_0265
    gPool5p4_pool4_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0268 : BasePool := (.node gPool5p4_pool4_part_0264
    gPool5p4_pool4_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0269 : BasePool := (.node gPool5p4_pool4_part_0261
    gPool5p4_pool4_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0270 : BasePool := (.leaf ⟨((6365, -380, 1520), (-380,
    5795,
    3040), (-1520, -3040, 5605)), 3, 0, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0271 : BasePool := (.leaf ⟨((855, -1710, -6270), (-6270,
    -1881,
    -342), (-1710, 6042, -1881)), 0, 6, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0272 : BasePool := (.node gPool5p4_pool4_part_0270
    gPool5p4_pool4_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0273 : BasePool := (.leaf ⟨((3705, 3078, 4446), (5130,
    -3705,
    -1710), (1710, 4446, -4503)), 0, 6, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0274 : BasePool := (.leaf ⟨((3515, -1520, -5320), (1520,
    -5795, 2660),
    (-5320, -2660, -2755)), 3, 0, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0275 : BasePool := (.node gPool5p4_pool4_part_0273
    gPool5p4_pool4_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0276 : BasePool := (.node gPool5p4_pool4_part_0272
    gPool5p4_pool4_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0277 : BasePool := (.leaf ⟨((6365, -1520, -380), (1520,
    5605, 3040), (-380, -3040, 5795)), 4, 0, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0278 : BasePool := (.leaf ⟨((-5175, -3450, 2070), (-1518,
    -1449,
    -6210), (3726, -5382, 345)), 0, 1, 20, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0279 : BasePool := (.node gPool5p4_pool4_part_0277
    gPool5p4_pool4_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0280 : BasePool := (.leaf ⟨((-5795, 2660, 1520), (-2660,
    -2755, -5320), (-1520, -5320, 3515)), 4, 0, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0281 : BasePool := (.leaf ⟨((3705, 1710, -5130), (-1710,
    -5529, -3078), (-5130, 3078, -2679)), 0, 6, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0282 : BasePool := (.node gPool5p4_pool4_part_0280
    gPool5p4_pool4_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0283 : BasePool := (.node gPool5p4_pool4_part_0279
    gPool5p4_pool4_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0284 : BasePool := (.node gPool5p4_pool4_part_0276
    gPool5p4_pool4_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0285 : BasePool := (.node gPool5p4_pool4_part_0269
    gPool5p4_pool4_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0286 : BasePool := (.leaf ⟨((-6327, -114, -1710), (1710,
    -855,
    -6270), (-114, -6498, 855)), 0, 4, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0287 : BasePool := (.leaf ⟨((855,
    3990, -5130), (5130, -3591, -1938), (-3990, -3762, -3591)), 0, 5, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0288 : BasePool := (.node gPool5p4_pool4_part_0286
    gPool5p4_pool4_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0289 : BasePool := (.leaf ⟨((3705, -3078, 4446), (-5130,
    -3705, 1710), (1710, -4446, -4503)), 0, 5, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0290 : BasePool := (.leaf ⟨((-5795, -1520, -2660), (1520,
    3515, -5320), (2660, -5320, -2755)), 1, 0, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0291 : BasePool := (.node gPool5p4_pool4_part_0289
    gPool5p4_pool4_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0292 : BasePool := (.node gPool5p4_pool4_part_0288
    gPool5p4_pool4_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0293 : BasePool := (.leaf ⟨((-3591, 5130, 1938), (3990,
    855,
    5130), (3762, 3990, -3591)), 0, 3, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0294 : BasePool := (.leaf ⟨((855, -6498, -114), (6270, 855,
    -1710), (1710, 114, 6327)), 0, 5, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0295 : BasePool := (.node gPool5p4_pool4_part_0293
    gPool5p4_pool4_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0296 : BasePool := (.leaf ⟨((3325, 3800, -4180), (5320,
    -475,
    3800), (1900, -5320, -3325)), 4, 0, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0297 : BasePool := (.leaf ⟨((-5529, -3078, -1710), (3078,
    -2679, -5130), (1710, -5130, 3705)), 0, 4, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0298 : BasePool := (.node gPool5p4_pool4_part_0296
    gPool5p4_pool4_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0299 : BasePool := (.node gPool5p4_pool4_part_0295
    gPool5p4_pool4_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0300 : BasePool := (.node gPool5p4_pool4_part_0292
    gPool5p4_pool4_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0301 : BasePool := (.leaf ⟨((-3591, -1938, 5130), (-3762,
    -3591, -3990), (3990, -5130, 855)), 0, 1,
    0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0302 : BasePool := (.leaf ⟨((4503, -4446, 1710), (1710,
    3705,
    5130), (-4446, -3078, 3705)), 0, 1, 0,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0303 : BasePool := (.node gPool5p4_pool4_part_0301
    gPool5p4_pool4_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0304 : BasePool := (.leaf ⟨((3325, -4180, -3800), (1900,
    -3325, 5320), (-5320, -3800, -475)), 3, 0,
    0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0305 : BasePool := (.leaf ⟨((-3705, 1710, -5130), (-4446,
    -4503, 1710), (-3078, 4446, 3705)), 0, 1, 0,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0306 : BasePool := (.node gPool5p4_pool4_part_0304
    gPool5p4_pool4_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0307 : BasePool := (.node gPool5p4_pool4_part_0303
    gPool5p4_pool4_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0308 : BasePool := (.leaf ⟨((2679, -3078, 5130), (3078,
    5529,
    1710), (-5130, 1710, 3705)),
    0, 1, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0309 : BasePool := (.leaf ⟨((-4163, 184, 5060), (-4600,
    -2875,
    -3680), (2116, -5888, 1955)), 2, 4,
    10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0310 : BasePool := (.node gPool5p4_pool4_part_0308
    gPool5p4_pool4_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0311 : BasePool := (.leaf ⟨((-5635, 1196, 3128), (3220,
    253,
    5704), (920, 6440, -805)), 1, 5, 20,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0312 : BasePool := (.leaf ⟨((-3611, 1840, -5152), (-1840,
    5405, 3220), (5152, 3220, -2461)), 2, 3, 9,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0313 : BasePool := (.node gPool5p4_pool4_part_0311
    gPool5p4_pool4_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0314 : BasePool := (.node gPool5p4_pool4_part_0310
    gPool5p4_pool4_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0315 : BasePool := (.node gPool5p4_pool4_part_0307
    gPool5p4_pool4_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0316 : BasePool := (.node gPool5p4_pool4_part_0300
    gPool5p4_pool4_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0317 : BasePool := (.node gPool5p4_pool4_part_0285
    gPool5p4_pool4_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0318 : BasePool := (.leaf ⟨((-4761, -2898, 3450), (-2070,
    5865,
    2070), (-4002, 414, -5175)), 0, 1, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0319 : BasePool := (.leaf ⟨((805, -6440, -920), (-4600,
    -1219,
    4508),
    (-4600, 92, -4669)), 1, 5, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0320 : BasePool := (.node gPool5p4_pool4_part_0318
    gPool5p4_pool4_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0321 : BasePool := (.leaf ⟨((5957, 920, -2576), (2024,
    -5635,
    2668),
    (-1840, -3220, -5405)), 2, 3, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0322 : BasePool := (.leaf ⟨((5957, 1840, 2024), (2576,
    -5405,
    -2668), (920,
    3220, -5635)), 3, 3, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0323 : BasePool := (.node gPool5p4_pool4_part_0321
    gPool5p4_pool4_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0324 : BasePool := (.node gPool5p4_pool4_part_0320
    gPool5p4_pool4_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0325 : BasePool := (.leaf ⟨((5635, 920, 3220), (-3128,
    -805,
    5704),
    (1196, -6440, -253)), 3, 3, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0326 : BasePool := (.leaf ⟨((-299, -5980, -2668), (460,
    2645,
    -5980), (6532,
    -460, 299)), 4, 3, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0327 : BasePool := (.node gPool5p4_pool4_part_0325
    gPool5p4_pool4_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0328 : BasePool := (.leaf ⟨((345, 6210, 2070), (-5382,
    1449,
    -3450), (-3726,
    -1518, 5175)), 0, 1, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0329 : BasePool := (.leaf ⟨((4515, -1980, 4320), (3780,
    -2115,
    -4920), (2880, 5880,
    -315)), 0, 0, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0330 : BasePool := (.node gPool5p4_pool4_part_0328
    gPool5p4_pool4_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0331 : BasePool := (.node gPool5p4_pool4_part_0327
    gPool5p4_pool4_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0332 : BasePool := (.node gPool5p4_pool4_part_0324
    gPool5p4_pool4_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0333 : BasePool := (.leaf ⟨((6165, -1020, 1980), (2220,
    3285,
    -5220), (-180, 5580, 3435)), 0, 0, 20, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0334 : BasePool := (.leaf ⟨((2755, -5852, -1064), (2660,
    2261,
    -5548),
    (5320, 1900, 3325)), 1, 6, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0335 : BasePool := (.node gPool5p4_pool4_part_0333
    gPool5p4_pool4_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0336 : BasePool := (.leaf ⟨((-4693, -3724, -2660), (-3724,
    893, 5320),
    (-2660, 5320, -2755)), 2, 1, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0337 : BasePool := (.leaf ⟨((-3325, 1064, 5548), (5320,
    2755,
    2660), (-1900,
    5852, -2261)), 2, 6, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0338 : BasePool := (.node gPool5p4_pool4_part_0336
    gPool5p4_pool4_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0339 : BasePool := (.node gPool5p4_pool4_part_0335
    gPool5p4_pool4_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0340 : BasePool := (.leaf ⟨((2147, 3040, -5396), (1520,
    -5795,
    -2660), (-6004, -380, -2603)), 4, 3, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0341 : BasePool := (.leaf ⟨((-5445, 2520, 2640), (3240,
    1155,
    5580),
    (1680, 5940, -2205)), 0, 0, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0342 : BasePool := (.node gPool5p4_pool4_part_0340
    gPool5p4_pool4_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0343 : BasePool := (.leaf ⟨((5405, 2668, 2576), (3220,
    -5635,
    -920),
    (1840, 2024, -5957)), 3, 6, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0344 : BasePool := (.leaf ⟨((4541, 4712, 380), (3800,
    -3325,
    -4180), (-2812,
    3116, -5035)), 1, 4, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0345 : BasePool := (.node gPool5p4_pool4_part_0343
    gPool5p4_pool4_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0346 : BasePool := (.node gPool5p4_pool4_part_0342
    gPool5p4_pool4_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0347 : BasePool := (.node gPool5p4_pool4_part_0339
    gPool5p4_pool4_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0348 : BasePool := (.node gPool5p4_pool4_part_0332
    gPool5p4_pool4_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0349 : BasePool := (.leaf ⟨((4579, -3572, 3040),
    (4180, 5035, -380), (-2128, 2204, 5795)), 1, 4, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0350 : BasePool := (.leaf ⟨((931, -6308, 1520), (6460,
    1045, 380), (-608, 1444, 6365)), 2, 4, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0351 : BasePool := (.node gPool5p4_pool4_part_0349
    gPool5p4_pool4_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0352 : BasePool := (.leaf ⟨((-5795, 2128, 2204), (-3040,
    -4579, -3572), (380, -4180, 5035)), 2, 5, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0353 : BasePool := (.leaf ⟨((-6365, 1216, -988), (1520,
    5795,
    -2660), (380, -2812, -5909)), 2, 6, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0354 : BasePool := (.node gPool5p4_pool4_part_0352
    gPool5p4_pool4_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0355 : BasePool := (.node gPool5p4_pool4_part_0351
    gPool5p4_pool4_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0356 : BasePool := (.leaf ⟨((3971, 1672, -4940),
    (-3800, -3325, -4180), (-3572, 5396, -1045)), 4, 4, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0357 : BasePool := (.leaf ⟨((5085, 3780, -1680),
    (3780, -3165, 4320), (1680, -4320, -4635)), 0, 0, 19, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0358 : BasePool := (.node gPool5p4_pool4_part_0356
    gPool5p4_pool4_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0359 : BasePool := (.leaf ⟨((4515, -2880,
    3780), (4320, 315, -4920), (1980, 5880, 2115)), 0, 0, 20, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0360 : BasePool := (.leaf ⟨((4669, -4600, -92),
    (-920, -805, -6440), (4508, 4600, -1219)), 3, 3, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0361 : BasePool := (.node gPool5p4_pool4_part_0359
    gPool5p4_pool4_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0362 : BasePool := (.node gPool5p4_pool4_part_0358
    gPool5p4_pool4_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0363 : BasePool := (.node gPool5p4_pool4_part_0355
    gPool5p4_pool4_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0364 : BasePool := (.leaf ⟨((5035, -3572, -2204), (-4180,
    -4579, -2128), (-380, 3040, -5795)), 1, 6, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0365 : BasePool := (.leaf ⟨((2755, -2660, -5320), (2660,
    -4693, 3724), (-5320, -3724, -893)), 2, 6, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0366 : BasePool := (.node gPool5p4_pool4_part_0364
    gPool5p4_pool4_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0367 : BasePool := (.leaf ⟨((3645, -1080, 5340), (3240,
    5595,
    -1080), (-4380, 3240, 3645)), 0, 0, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0368 : BasePool := (.leaf ⟨((4395, -3060, -3780), (-3780,
    -5355, -60), (-3060, 2220, -5355)), 0, 0, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0369 : BasePool := (.node gPool5p4_pool4_part_0367
    gPool5p4_pool4_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0370 : BasePool := (.node gPool5p4_pool4_part_0366
    gPool5p4_pool4_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0371 : BasePool := (.leaf ⟨((4395, -180, -4860), (-4860,
    -405,
    -4380), (-180, 6540, -405)), 0, 0, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0372 : BasePool := (.leaf ⟨((-3515, -1520, 5320), (-5168,
    -1349, -3800), (1976, -6232, -475)), 1, 1, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0373 : BasePool := (.node gPool5p4_pool4_part_0371
    gPool5p4_pool4_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0374 : BasePool := (.leaf ⟨((-4541, 2812, -3800), (-380,
    5035,
    4180), (4712, 3116, -3325)), 1, 1, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0375 : BasePool := (.leaf ⟨((5339, 3800, -152), (-152, 475,
    6536), (3800, -5320, 475)), 2, 3, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0376 : BasePool := (.node gPool5p4_pool4_part_0374
    gPool5p4_pool4_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0377 : BasePool := (.node gPool5p4_pool4_part_0373
    gPool5p4_pool4_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0378 : BasePool := (.node gPool5p4_pool4_part_0370
    gPool5p4_pool4_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0379 : BasePool := (.node gPool5p4_pool4_part_0363
    gPool5p4_pool4_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0380 : BasePool := (.node gPool5p4_pool4_part_0348
    gPool5p4_pool4_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0381 : BasePool := (.node gPool5p4_pool4_part_0317
    gPool5p4_pool4_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0382 : BasePool := (.leaf ⟨((-2717, 4180, 4256), (-4940,
    1045,
    -4180), (-3344,
    -4940, 2717)), 2, 3, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0383 : BasePool := (.leaf ⟨((-3515, -5320, 1520), (1976,
    475,
    6232), (-5168, 3800,
    1349)), 4, 3, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0384 : BasePool := (.node gPool5p4_pool4_part_0382
    gPool5p4_pool4_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0385 : BasePool := (.leaf ⟨((5795, -1520, -2660), (-1216,
    -6365, 988), (-2812,
    -380, -5909)), 4, 3, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0386 : BasePool := (.leaf ⟨((5445, -3240, -1680), (2520,
    1155,
    5940), (-2640, -5580,
    2205)), 0, 0, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0387 : BasePool := (.node gPool5p4_pool4_part_0385
    gPool5p4_pool4_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0388 : BasePool := (.node gPool5p4_pool4_part_0384
    gPool5p4_pool4_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0389 : BasePool := (.leaf ⟨((-3045, -2880, 5040), (-5760,
    2205, -2220),
    (-720, -5460, -3555)), 0, 0, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0390 : BasePool := (.leaf ⟨((-5355, -60, 3780), (2220,
    -5355,
    3060), (3060,
    3780, 4395)), 0, 0, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0391 : BasePool := (.node gPool5p4_pool4_part_0389
    gPool5p4_pool4_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0392 : BasePool := (.leaf ⟨((5475, -180, -3600), (-180,
    6525,
    -600), (3600,
    600, 5445)), 0, 0, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0393 : BasePool := (.leaf ⟨((5339, 152, 3800), (3800, -475,
    -5320), (152, 6536,
    -475)), 1, 1, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0394 : BasePool := (.node gPool5p4_pool4_part_0392
    gPool5p4_pool4_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0395 : BasePool := (.node gPool5p4_pool4_part_0391
    gPool5p4_pool4_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0396 : BasePool := (.node gPool5p4_pool4_part_0388
    gPool5p4_pool4_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0397 : BasePool := (.leaf ⟨((5795, -1216, -2812), (-1520,
    -6365,
    -380), (-2660, 988, -5909)), 1, 6, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0398 : BasePool := (.leaf ⟨((5035, -380, -4180), (-2204,
    -5795,
    -2128), (-3572, 3040, -4579)), 2, 3, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0399 : BasePool := (.node gPool5p4_pool4_part_0397
    gPool5p4_pool4_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0400 : BasePool := (.leaf ⟨((-1349, 1520, 6232), (-5168,
    3515, -1976), (-3800, -5320, 475)), 3, 3, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0401 : BasePool := (.leaf ⟨((-2261, 2660, 5548), (-5852,
    -2755,
    -1064), (1900, -5320, 3325)), 3, 3, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0402 : BasePool := (.node gPool5p4_pool4_part_0400
    gPool5p4_pool4_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0403 : BasePool := (.node gPool5p4_pool4_part_0399
    gPool5p4_pool4_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0404 : BasePool := (.leaf ⟨((-5605, 3040, 1520),
    (-608, -3781, 5320), (3344, 4408, 3515)), 3, 4, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0405 : BasePool := (.leaf ⟨((5595, -1080, -3240), (3240,
    3645, 4380), (1080, -5340, 3645)), 0, 0, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0406 : BasePool := (.node gPool5p4_pool4_part_0404
    gPool5p4_pool4_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0407 : BasePool := (.leaf ⟨((-5355, 3060, 2220), (3780,
    4395, 3060), (-60, 3780, -5355)), 0, 0, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0408 : BasePool := (.leaf ⟨((765, 1080, -6420), (-6120,
    -2085,
    -1080), (-2220, 6120, 765)), 0, 0, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0409 : BasePool := (.node gPool5p4_pool4_part_0407
    gPool5p4_pool4_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0410 : BasePool := (.node gPool5p4_pool4_part_0406
    gPool5p4_pool4_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0411 : BasePool := (.node gPool5p4_pool4_part_0403
    gPool5p4_pool4_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0412 : BasePool := (.node gPool5p4_pool4_part_0396
    gPool5p4_pool4_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0413 : BasePool := (.leaf ⟨((-3165,
    -3780, 4320), (3780, -5085, -1680), (4320, 1680, 4635)), 0, 0, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0414 : BasePool := (.leaf ⟨((1755, 4920,
    -3960), (1560, 3645, 5220), (6120, -2340, -195)), 0, 0, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0415 : BasePool := (.node gPool5p4_pool4_part_0413
    gPool5p4_pool4_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0416 : BasePool := (.leaf ⟨((4515, 3780,
    2880), (1980, 2115, -5880), (-4320, 4920, 315)), 0, 0, 19, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0417 : BasePool := (.leaf ⟨((3325, 1900, 5320),
    (5548, -2261, -2660), (1064, 5852, -2755)), 1, 1, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0418 : BasePool := (.node gPool5p4_pool4_part_0416
    gPool5p4_pool4_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0419 : BasePool := (.node gPool5p4_pool4_part_0415
    gPool5p4_pool4_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0420 : BasePool := (.leaf ⟨((-3305,
    1210, 5530), (590, -6295, 1730), (5630, 1370, 3065)), 1, 0, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0421 : BasePool := (.leaf ⟨((-3815, 4670,
    -2570), (-1030, 2455, 5990), (5230, 3890, -695)), 3, 0, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0422 : BasePool := (.node gPool5p4_pool4_part_0420
    gPool5p4_pool4_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0423 : BasePool := (.leaf ⟨((-5735, 3170,
    170), (-3130, -5705, 790), (530, 610, 6505)), 4, 0, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0424 : BasePool := (.leaf ⟨((-2115, -1020, 6120),
    (1020, -6435, -720), (6120, 720, 2235)), 0, 0, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0425 : BasePool := (.node gPool5p4_pool4_part_0423
    gPool5p4_pool4_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0426 : BasePool := (.node gPool5p4_pool4_part_0422
    gPool5p4_pool4_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0427 : BasePool := (.node gPool5p4_pool4_part_0419
    gPool5p4_pool4_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0428 : BasePool := (.leaf ⟨((3515,
    -5320, 1520), (4408, 3781, 3040), (-3344, -608, 5605)), 1, 4, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0429 : BasePool := (.leaf ⟨((-6025, -1570,
    -2050), (250, 4825, -4430), (2570, -4150, -4375)), 1, 0, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0430 : BasePool := (.node gPool5p4_pool4_part_0428
    gPool5p4_pool4_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0431 : BasePool := (.leaf ⟨((5945,
    -1450, -2350), (-2050, -6055, -1450), (-1850, 2050, -5945)), 1, 0, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0432 : BasePool := (.leaf ⟨((-4055,
    -50, -5150), (3050, -5305, -2350), (-4150, -3850, 3305)), 1, 0, 19, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0433 : BasePool := (.node gPool5p4_pool4_part_0431
    gPool5p4_pool4_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0434 : BasePool := (.node gPool5p4_pool4_part_0430
    gPool5p4_pool4_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0435 : BasePool := (.leaf ⟨((2695, -2450, 5450), (550,
    6055,
    2450), (-5950, -550, 2695)), 2, 0, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0436 : BasePool := (.leaf ⟨((3655,
    4990, -2170), (5210, -2455, 3130), (1570, -3470, -5335)), 2, 0, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0437 : BasePool := (.node gPool5p4_pool4_part_0435
    gPool5p4_pool4_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0438 : BasePool := (.leaf ⟨((-1655, 4270, -4690), (6230,
    185,
    -2030), (-1190, -4970, -4105)), 2, 0, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0439 : BasePool := (.leaf ⟨((1225, -6430, -350), (5450,
    1225,
    -3430), (3430, 350, 5575)), 3, 0, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0440 : BasePool := (.node gPool5p4_pool4_part_0438
    gPool5p4_pool4_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0441 : BasePool := (.node gPool5p4_pool4_part_0437
    gPool5p4_pool4_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0442 : BasePool := (.node gPool5p4_pool4_part_0434
    gPool5p4_pool4_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0443 : BasePool := (.node gPool5p4_pool4_part_0427
    gPool5p4_pool4_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0444 : BasePool := (.node gPool5p4_pool4_part_0412
    gPool5p4_pool4_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0445 : BasePool := (.leaf ⟨((2455, -2290, -5630), (-1910,
    -6055, 1630), (-5770, 1030,
    -2935)), 3, 0, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0446 : BasePool := (.leaf ⟨((5815, -2830, 1070), (1930,
    5255,
    3410), (-2330, -2710,
    5495)), 4, 0, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0447 : BasePool := (.node gPool5p4_pool4_part_0445
    gPool5p4_pool4_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0448 : BasePool := (.leaf ⟨((1015, -6430, 770), (-5530,
    -455,
    3490), (-3370, -1190,
    -5495)), 4, 0, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0449 : BasePool := (.leaf ⟨((-3305, -5530, -1210), (-5630,
    3065, 1370), (-590, 1730,
    -6295)), 4, 0, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0450 : BasePool := (.node gPool5p4_pool4_part_0448
    gPool5p4_pool4_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0451 : BasePool := (.node gPool5p4_pool4_part_0447
    gPool5p4_pool4_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0452 : BasePool := (.leaf ⟨((1625, -6050, 1930), (70,
    -1975,
    -6250),
    (6350, 1570, -425)), 4, 0, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0453 : BasePool := (.leaf ⟨((-6025, 2350, -1070), (-1430,
    -775, 6350), (2150,
    6070, 1225)), 4, 0, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0454 : BasePool := (.node gPool5p4_pool4_part_0452
    gPool5p4_pool4_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0455 : BasePool := (.leaf ⟨((-3095, -5770, -310), (-2030,
    1415, -6070),
    (5410, -2770, -2455)), 4, 0, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0456 : BasePool := (.leaf ⟨((5945, -2750, 250), (-250, 55,
    6550), (-2750,
    -5950, -55)), 4, 0, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0457 : BasePool := (.node gPool5p4_pool4_part_0455
    gPool5p4_pool4_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0458 : BasePool := (.node gPool5p4_pool4_part_0454
    gPool5p4_pool4_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0459 : BasePool := (.node gPool5p4_pool4_part_0451
    gPool5p4_pool4_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0460 : BasePool := (.leaf ⟨((5495, -3410, -1070), (2710,
    5255, -2830), (2330, 1930, 5815)), 4, 0, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0461 : BasePool := (.leaf ⟨((5945, -1010, -2570), (2710,
    3305,
    4970), (530, -5570, 3415)), 4, 0, 19, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0462 : BasePool := (.node gPool5p4_pool4_part_0460
    gPool5p4_pool4_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0463 : BasePool := (.leaf ⟨((-5973, -2700, -36), (-1836,
    4125,
    -4752), (1980, -4320, -4515)), 0, 3, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0464 : BasePool := (.leaf ⟨((6237, 384, 1980), (720, -6435,
    -1020),
    (1884, 1188, -6165)), 0, 4, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0465 : BasePool := (.node gPool5p4_pool4_part_0463
    gPool5p4_pool4_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0466 : BasePool := (.node gPool5p4_pool4_part_0462
    gPool5p4_pool4_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0467 : BasePool := (.leaf ⟨((-3645, -5112, 1884), (-4920,
    2115, -3780), (2340, -3516, -5013)), 0, 5, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0468 : BasePool := (.leaf ⟨((-3645, 3624, -4068), (-3240,
    2493,
    5124), (4380, 4860, 405)), 0, 5, 19, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0469 : BasePool := (.node gPool5p4_pool4_part_0467
    gPool5p4_pool4_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0470 : BasePool := (.leaf ⟨((-4635, 3936, -2448), (4320,
    4923,
    -264), (1680, -1800, -6075)), 0, 6, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0471 : BasePool := (.leaf ⟨((-4395, -3060, 3780), (180,
    4989,
    4248),
    (-4860, 2952, -3261)), 0, 6, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0472 : BasePool := (.node gPool5p4_pool4_part_0470
    gPool5p4_pool4_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0473 : BasePool := (.node gPool5p4_pool4_part_0469
    gPool5p4_pool4_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0474 : BasePool := (.node gPool5p4_pool4_part_0466
    gPool5p4_pool4_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0475 : BasePool := (.node gPool5p4_pool4_part_0459
    gPool5p4_pool4_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0476 : BasePool := (.leaf ⟨((-3285, 5076,
    2532), (2220, 3843, -4824), (-5220, -1560, -3645)), 0, 6, 19, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0477 : BasePool := (.leaf ⟨((-5355, 60, 3780),
    (-2220, -5355, -3060), (3060, -3780, 4395)), 0, 0, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0478 : BasePool := (.node gPool5p4_pool4_part_0476
    gPool5p4_pool4_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0479 : BasePool := (.leaf ⟨((-3555, 2700,
    4800), (2700, -4125, 4320), (4800, 4320, 1125)), 0, 0, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0480 : BasePool := (.leaf ⟨((2205, -5460, -2880),
    (-2220, -3555, 5040), (-5760, -720, -3045)), 0, 0, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0481 : BasePool := (.node gPool5p4_pool4_part_0479
    gPool5p4_pool4_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0482 : BasePool := (.node gPool5p4_pool4_part_0478
    gPool5p4_pool4_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0483 : BasePool := (.leaf ⟨((4635,
    1680, 4320), (1680, 5085, -3780), (-4320, 3780, 3165)), 0, 0, 19, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0484 : BasePool := (.leaf ⟨((-5495, -1190,
    3370), (3490, -455, 5530), (-770, 6430, 1015)), 1, 0, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0485 : BasePool := (.node gPool5p4_pool4_part_0483
    gPool5p4_pool4_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0486 : BasePool := (.leaf ⟨((-4345, 1310,
    4730), (4010, -2695, 4430), (2830, 5830, 985)), 1, 0, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0487 : BasePool := (.leaf ⟨((-1945, -610, 6230),
    (-4790, 4345, -1070), (-4030, -4870, -1735)), 1, 0, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0488 : BasePool := (.node gPool5p4_pool4_part_0486
    gPool5p4_pool4_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0489 : BasePool := (.node gPool5p4_pool4_part_0485
    gPool5p4_pool4_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0490 : BasePool := (.node gPool5p4_pool4_part_0482
    gPool5p4_pool4_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0491 : BasePool := (.leaf ⟨((4055, -3130, -4090), (-4930,
    -3865, -1930), (-1490, 4270, -4745)), 1, 0, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0492 : BasePool := (.leaf ⟨((4345, -3410, -3530), (3190,
    5545,
    -1430), (3730, -770, 5335)), 1, 0, 19, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0493 : BasePool := (.node gPool5p4_pool4_part_0491
    gPool5p4_pool4_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0494 : BasePool := (.leaf ⟨((2585, -3730, -4730), (5770,
    55,
    3110), (-1730, -5390, 3305)), 2, 0, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0495 : BasePool := (.leaf ⟨((1945, -5210, 3470), (5810,
    2855,
    1030), (-2330, 2770, 5465)), 2, 0, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0496 : BasePool := (.node gPool5p4_pool4_part_0494
    gPool5p4_pool4_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0497 : BasePool := (.node gPool5p4_pool4_part_0493
    gPool5p4_pool4_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0498 : BasePool := (.leaf ⟨((-3065, 5530, 1730), (5630,
    3305,
    -590), (-1370, 1210, -6295)), 2, 0, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0499 : BasePool := (.leaf ⟨((3625, 4930, -2350), (-4250,
    775,
    -4930), (-3430, 4250, 3625)), 2, 0, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0500 : BasePool := (.node gPool5p4_pool4_part_0498
    gPool5p4_pool4_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0501 : BasePool := (.leaf ⟨((4345, 1510, 4670), (-1790,
    6295,
    -370), (-4570, -1030, 4585)), 2, 0, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0502 : BasePool := (.leaf ⟨((-2665, 4430, 4030), (1370,
    4745,
    -4310), (-5830, -910, -2855)), 2, 0, 20, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0503 : BasePool := (.node gPool5p4_pool4_part_0501
    gPool5p4_pool4_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0504 : BasePool := (.node gPool5p4_pool4_part_0500
    gPool5p4_pool4_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0505 : BasePool := (.node gPool5p4_pool4_part_0497
    gPool5p4_pool4_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0506 : BasePool := (.node gPool5p4_pool4_part_0490
    gPool5p4_pool4_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0507 : BasePool := (.node gPool5p4_pool4_part_0475
    gPool5p4_pool4_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0508 : BasePool := (.node gPool5p4_pool4_part_0444
    gPool5p4_pool4_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0509 : BasePool := (.node gPool5p4_pool4_part_0381
    gPool5p4_pool4_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p4_pool4_part_0510 : BasePool := (.node gPool5p4_pool4_part_0254
    gPool5p4_pool4_part_0509)

/-- Generated certificate root. -/
noncomputable def pool4 : BasePool := gPool5p4_pool4_part_0510

theorem pool4_ok : poolValid 19 23 dirs19 dirs23 pool4 = true := by
  decide +kernel

end Sun273568.Quad.Geo5
