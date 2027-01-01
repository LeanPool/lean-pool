/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable5

/-! # Quad Geo Pool5p71 -/

@[expose] public section

namespace Sun273568.Quad.Geo5
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool71` for the quad geo pool5p71 case. -/
noncomputable abbrev gPool5p71_pool71_part_0000 : BasePool := (.leaf ⟨((-2681, 4858, 3490), (-1210,
    3305, -5530), (-5858, -2906, -455)), 1, 4, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0001 : BasePool := (.leaf ⟨((-455, 5530, 3490), (-4810,
    2087,
    -3934), (-4430, -2834, 3913)), 1, 5, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0002 : BasePool := (.node gPool5p71_pool71_part_0000
    gPool5p71_pool71_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0003 : BasePool := (.leaf ⟨((5335, -3806, 142), (1570,
    1975,
    -6050), (3470, 4958, 2519)), 1, 5, 19, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0004 : BasePool := (.leaf ⟨((-5255, -638, -3866), (-3410,
    -2441,
    5038), (-1930, 6050, 1625)), 1, 6, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0005 : BasePool := (.node gPool5p71_pool71_part_0003
    gPool5p71_pool71_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0006 : BasePool := (.node gPool5p71_pool71_part_0002
    gPool5p71_pool71_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0007 : BasePool := (.leaf ⟨((889, -5810, 2902),
    (-5902, -1945, -2086), (2710, -2330, -5495)), 1, 2, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0008 : BasePool := (.leaf ⟨((-3305, -350, -5650),
    (4690, -3833, -2506), (-3170, -5306, 2183)), 2, 6, 19, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0009 : BasePool := (.node gPool5p71_pool71_part_0007
    gPool5p71_pool71_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0010 : BasePool := (.leaf ⟨((4105, 3262,
    -3934), (-4690, 4409, -1238), (2030, 3590, 5095)), 2, 5, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0011 : BasePool := (.leaf ⟨((1303, 4990, -4046),
    (1870, 3655, 5110), (6146, -2170, -697)), 1, 2, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0012 : BasePool := (.node gPool5p71_pool71_part_0010
    gPool5p71_pool71_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0013 : BasePool := (.node gPool5p71_pool71_part_0009
    gPool5p71_pool71_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0014 : BasePool := (.node gPool5p71_pool71_part_0006
    gPool5p71_pool71_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0015 : BasePool := (.leaf ⟨((425, 6250, 1930), (-4138,
    -1241, 4930), (5066, -1538, 3865)), 4, 4, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0016 : BasePool := (.leaf ⟨((3655, -5398, 686), (5110,
    3689,
    1802), (-1870, -470, 6265)), 4, 5, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0017 : BasePool := (.node gPool5p71_pool71_part_0015
    gPool5p71_pool71_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0018 : BasePool := (.leaf ⟨((-1895, 2522, -5746), (-4810,
    3271, 3022), (4030, 5090, 905)), 4, 6, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0019 : BasePool := (.leaf ⟨((-697,
    -6454, -910), (-2954, -503, 5830), (-5810, 1030, -2855)), 1, 4, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0020 : BasePool := (.node gPool5p71_pool71_part_0018
    gPool5p71_pool71_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0021 : BasePool := (.node gPool5p71_pool71_part_0017
    gPool5p71_pool71_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0022 : BasePool := (.leaf ⟨((-2855, -4310, -4030), (5210,
    -3943, 526), (-2770, -2974, 5143)), 2, 5, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0023 : BasePool := (.leaf ⟨((5705, 2030, 2510), (-610,
    -4327, 4886), (3170, -4486, -3577)), 1, 6, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0024 : BasePool := (.node gPool5p71_pool71_part_0022
    gPool5p71_pool71_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0025 : BasePool := (.leaf ⟨((5095, -4118, -226), (4090,
    4999, 1118), (-530, -1010, 6455)), 2, 6, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0026 : BasePool := (.leaf ⟨((-1799, 6250, -818), (-5782,
    -1975, -2374), (-2510, 70, 6055)), 1, 3, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0027 : BasePool := (.node gPool5p71_pool71_part_0025
    gPool5p71_pool71_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0028 : BasePool := (.node gPool5p71_pool71_part_0024
    gPool5p71_pool71_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0029 : BasePool := (.node gPool5p71_pool71_part_0021
    gPool5p71_pool71_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0030 : BasePool := (.node gPool5p71_pool71_part_0014
    gPool5p71_pool71_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0031 : BasePool := (.leaf ⟨((-1895, -5654, 2722), (-3670,
    3305, 4310), (-5090, -278,
    -4121)), 1, 6, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0032 : BasePool := (.leaf ⟨((553, 146, 6530), (-4546,
    -4697,
    490), (4690, -4570, -295)), 4,
    4, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0033 : BasePool := (.node gPool5p71_pool71_part_0031
    gPool5p71_pool71_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0034 : BasePool := (.leaf ⟨((-3305, -1730, 5390), (5326,
    -3065, 2282), (1918, 5530, 2951)), 2,
    3, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0035 : BasePool := (.leaf ⟨((-505, 770, -6490), (770,
    -6457,
    -826), (-6490, -826, 407)), 1, 5, 5,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0036 : BasePool := (.node gPool5p71_pool71_part_0034
    gPool5p71_pool71_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0037 : BasePool := (.node gPool5p71_pool71_part_0033
    gPool5p71_pool71_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0038 : BasePool := (.leaf ⟨((-1895, 5654, 2722), (3670,
    3305, -4310), (-5090, 278, -4121)),
    3, 5, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0039 : BasePool := (.leaf ⟨((5815, -2330, -1930), (-2906,
    -5465, -2158), (-842, 2770, -5881)), 2,
    2, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0040 : BasePool := (.node gPool5p71_pool71_part_0038
    gPool5p71_pool71_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0041 : BasePool := (.leaf ⟨((-953, 4310, 4846), (6470,
    295,
    1010), (446, 4930, -4297)), 3, 2,
    2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0042 : BasePool := (.leaf ⟨((185, -434, 6538), (-2030,
    6215,
    470), (-6230, -2038, 41)), 4, 5, 20, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0043 : BasePool := (.node gPool5p71_pool71_part_0041
    gPool5p71_pool71_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0044 : BasePool := (.node gPool5p71_pool71_part_0040
    gPool5p71_pool71_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0045 : BasePool := (.node gPool5p71_pool71_part_0037
    gPool5p71_pool71_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0046 : BasePool := (.leaf ⟨((-2455, 5410, 2770), (-4670,
    233, -4594), (-3890, -3694, 3767)),
    4, 6, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0047 : BasePool := (.leaf ⟨((-4345, 4870, 610), (3190,
    2183,
    5294), (3730, 3806, -3817)), 4, 5, 1,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0048 : BasePool := (.node gPool5p71_pool71_part_0046
    gPool5p71_pool71_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0049 : BasePool := (.leaf ⟨((3481, 5458, -1030), (370,
    985,
    6470), (5542, -3494, 215)), 2, 1, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0050 : BasePool := (.leaf ⟨((425, -6350, -1570), (3842,
    -1031, 5210), (-5294, -1258, 3655)), 3, 4, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0051 : BasePool := (.node gPool5p71_pool71_part_0049
    gPool5p71_pool71_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0052 : BasePool := (.node gPool5p71_pool71_part_0048
    gPool5p71_pool71_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0053 : BasePool := (.leaf ⟨((1895, -4538, 4334), (5990,
    -41,
    -2662), (1870, 4730, 4135)), 3, 6, 20,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0054 : BasePool := (.leaf ⟨((743, 3626, 5410), (4774,
    -4007,
    2030), (4430, 3710, -3095)), 2, 4, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0055 : BasePool := (.node gPool5p71_pool71_part_0053
    gPool5p71_pool71_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0056 : BasePool := (.leaf ⟨((-3625, 2350, 4930), (-1342,
    -6119, 1930), (5294, 58, 3865)), 4, 4, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0057 : BasePool := (.leaf ⟨((-1175, -6406, -742), (-4570,
    295, 4690), (-4550, 1358, -4519)), 4, 6, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0058 : BasePool := (.node gPool5p71_pool71_part_0056
    gPool5p71_pool71_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0059 : BasePool := (.node gPool5p71_pool71_part_0055
    gPool5p71_pool71_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0060 : BasePool := (.node gPool5p71_pool71_part_0052
    gPool5p71_pool71_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0061 : BasePool := (.node gPool5p71_pool71_part_0045
    gPool5p71_pool71_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0062 : BasePool := (.node gPool5p71_pool71_part_0030
    gPool5p71_pool71_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0063 : BasePool := (.leaf ⟨((-1433, -4306, -4730), (3506,
    -4583, 3110),
    (-5350, -1850, 3305)), 3, 4, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0064 : BasePool := (.leaf ⟨((233, 3694, 5410), (4594,
    3767,
    -2770), (-4670,
    3890, -2455)), 4, 1, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0065 : BasePool := (.node gPool5p71_pool71_part_0063
    gPool5p71_pool71_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0066 : BasePool := (.leaf ⟨((2953, 1510, -5654), (-4730,
    4345, -1310), (3446,
    4670, 3047)), 1, 3, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0067 : BasePool := (.leaf ⟨((-1063, -6410, 866), (170,
    -905,
    -6490), (6466, -1030,
    313)), 3, 2, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0068 : BasePool := (.node gPool5p71_pool71_part_0066
    gPool5p71_pool71_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0069 : BasePool := (.node gPool5p71_pool71_part_0065
    gPool5p71_pool71_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0070 : BasePool := (.leaf ⟨((-919, 6442, -790), (-6490,
    -905, 170), (58,
    806, 6505)), 3, 4, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0071 : BasePool := (.leaf ⟨((1639, -4150, 4802), (4298,
    4375, 2314), (-4670, 2570,
    3815)), 4, 2, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0072 : BasePool := (.node gPool5p71_pool71_part_0070
    gPool5p71_pool71_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0073 : BasePool := (.leaf ⟨((-3481, -3242, 4510), (-4090,
    -2105, -4670), (3758,
    -5294, -905)), 4, 4, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0074 : BasePool := (.leaf ⟨((-5735, -1454, -2822), (3170,
    -2935, -4930), (-170,
    -5678, 3271)), 1, 5, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0075 : BasePool := (.node gPool5p71_pool71_part_0073
    gPool5p71_pool71_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0076 : BasePool := (.node gPool5p71_pool71_part_0072
    gPool5p71_pool71_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0077 : BasePool := (.node gPool5p71_pool71_part_0069
    gPool5p71_pool71_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0078 : BasePool := (.leaf ⟨((-5623, -2350, -2414), (1010,
    3305, -5570), (3214, -5150, -2473)), 2, 2, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0079 : BasePool := (.leaf ⟨((-1015, -4474, -4682),
    (-5530,
    3065, -1730), (3370, 3682, -4249)), 2, 5, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0080 : BasePool := (.node gPool5p71_pool71_part_0078
    gPool5p71_pool71_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0081 : BasePool := (.leaf ⟨((1721, 6278, 770), (-6070,
    1415, 2030), (1778, -1246, 6185)), 1, 1, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0082 : BasePool := (.leaf ⟨((4105, 3262, 3934), (-4690,
    4409,
    1238), (-2030, -3590, 5095)), 1, 6, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0083 : BasePool := (.node gPool5p71_pool71_part_0081
    gPool5p71_pool71_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0084 : BasePool := (.node gPool5p71_pool71_part_0080
    gPool5p71_pool71_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0085 : BasePool := (.leaf ⟨((-3337, -4670, -3166),
    (-5090, 905, 4030), (-2434, 4510, -4087)), 3, 2, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0086 : BasePool := (.leaf ⟨((-2791, 3130, -5038), (2038,
    5735, 2434), (5570, -530, -3415)), 3, 2, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0087 : BasePool := (.node gPool5p71_pool71_part_0085
    gPool5p71_pool71_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0088 : BasePool := (.leaf ⟨((-55, 1594, -6358), (-1370,
    6215, 1570), (6410, 1342, 281)), 3, 5, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0089 : BasePool := (.leaf ⟨((505, 770, 6490), (770, 6457,
    -826),
    (-6490, 826, 407)), 3, 6, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0090 : BasePool := (.node gPool5p71_pool71_part_0088
    gPool5p71_pool71_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0091 : BasePool := (.node gPool5p71_pool71_part_0087
    gPool5p71_pool71_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0092 : BasePool := (.node gPool5p71_pool71_part_0084
    gPool5p71_pool71_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0093 : BasePool := (.node gPool5p71_pool71_part_0077
    gPool5p71_pool71_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0094 : BasePool := (.leaf ⟨((-5143, 526, 4030),
    (-2974, 3943, -4310), (-2770, -5210, -2855)), 4, 1, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0095 : BasePool := (.leaf ⟨((4345, -1510, 4670),
    (-4730, -2953, 3446), (1310, -5654, -3047)), 4, 5, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0096 : BasePool := (.node gPool5p71_pool71_part_0094
    gPool5p71_pool71_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0097 : BasePool := (.leaf ⟨((1895, -6266,
    -338), (1430, 775, -6350), (6110, 1762, 1591)), 4, 5, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0098 : BasePool := (.leaf ⟨((-985, 1234, 6362),
    (4430, 4825, -250), (-4730, 4262, -1559)), 3, 5, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0099 : BasePool := (.node gPool5p71_pool71_part_0097
    gPool5p71_pool71_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0100 : BasePool := (.node gPool5p71_pool71_part_0096
    gPool5p71_pool71_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0101 : BasePool := (.leaf ⟨((5095, 2030,
    3590), (-2290, -3353, 5146), (3430, -5254, -1897)), 4, 5, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0102 : BasePool := (.leaf ⟨((5095, -4090, 530),
    (-1370, -2473, -5914), (3890, 4486, -2777)), 4, 5, 19, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0103 : BasePool := (.node gPool5p71_pool71_part_0101
    gPool5p71_pool71_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0104 : BasePool := (.leaf ⟨((215, 3494,
    -5542), (-6470, 985, 370), (1030, 5458, 3481)), 1, 6, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0105 : BasePool := (.leaf ⟨((-1655, -1190, 6230),
    (-602, 6439, 1070), (-6314, -302, -1735)), 2, 1, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0106 : BasePool := (.node gPool5p71_pool71_part_0104
    gPool5p71_pool71_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0107 : BasePool := (.node gPool5p71_pool71_part_0103
    gPool5p71_pool71_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0108 : BasePool := (.node gPool5p71_pool71_part_0100
    gPool5p71_pool71_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0109 : BasePool := (.leaf ⟨((-1303, 4090, -4954), (-3050,
    4055, 4150), (5654, 3130, 1097)), 3, 2, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0110 : BasePool := (.leaf ⟨((295,
    -4570, 4690), (6406, 1175, 742), (-1358, 4550, 4519)), 3, 3, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0111 : BasePool := (.node gPool5p71_pool71_part_0109
    gPool5p71_pool71_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0112 : BasePool := (.leaf ⟨((4087,
    -4690, -2066), (4270, 1655, 4690), (-2834, -4270, 4087)), 3, 3, 19, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0113 : BasePool := (.leaf ⟨((5047, -3346,
    -2510), (3646, 5447, 70), (2050, -1450, 6055)), 3, 4, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0114 : BasePool := (.node gPool5p71_pool71_part_0112
    gPool5p71_pool71_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0115 : BasePool := (.node gPool5p71_pool71_part_0111
    gPool5p71_pool71_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0116 : BasePool := (.leaf ⟨((-1895,
    -5914, -2098), (1030, -2455, 5990), (-6190, 1402, 1639)), 4, 6, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0117 : BasePool := (.leaf ⟨((-4265, -2098,
    4514), (4430, 1111, 4702), (-2270, 6110, 695)), 4, 6, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0118 : BasePool := (.node gPool5p71_pool71_part_0116
    gPool5p71_pool71_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0119 : BasePool := (.leaf ⟨((-919, 790,
    6442), (58, -6505, 806), (6490, 170, 905)), 4, 3, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0120 : BasePool := (.leaf ⟨((-6215, -470, 2030),
    (-154, -6265, -1922), (2078, -1870, 5929)), 2, 2, 20, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0121 : BasePool := (.node gPool5p71_pool71_part_0119
    gPool5p71_pool71_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0122 : BasePool := (.node gPool5p71_pool71_part_0118
    gPool5p71_pool71_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0123 : BasePool := (.node gPool5p71_pool71_part_0115
    gPool5p71_pool71_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0124 : BasePool := (.node gPool5p71_pool71_part_0108
    gPool5p71_pool71_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0125 : BasePool := (.node gPool5p71_pool71_part_0093
    gPool5p71_pool71_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0126 : BasePool := (.node gPool5p71_pool71_part_0062
    gPool5p71_pool71_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0127 : BasePool := (.leaf ⟨((2695, 5866, -1138), (-5830,
    2855, 910), (1310, 638, 6391)), 2, 6, 14,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0128 : BasePool := (.leaf ⟨((-1225, 5450, -3430), (-3578,
    -3479, -4250), (-5354, 1078, 3625)), 1, 1, 4,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0129 : BasePool := (.node gPool5p71_pool71_part_0127
    gPool5p71_pool71_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0130 : BasePool := (.leaf ⟨((4519, 1358, 4550), (-4690,
    295,
    4570), (742, -6406, 1175)), 4, 4, 12,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0131 : BasePool := (.leaf ⟨((1799, -2510, -5782), (818,
    6055, -2374), (6250, -70, 1975)), 3, 3, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0132 : BasePool := (.node gPool5p71_pool71_part_0130
    gPool5p71_pool71_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0133 : BasePool := (.node gPool5p71_pool71_part_0129
    gPool5p71_pool71_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0134 : BasePool := (.leaf ⟨((6455, -1030, -490), (-490,
    -5047, 4154), (-1030, -4054, -5047)), 1, 5,
    11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0135 : BasePool := (.leaf ⟨((5815, -1930, -2330), (-842,
    -5881, 2770), (-2906, -2158, -5465)), 3, 1, 18,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0136 : BasePool := (.node gPool5p71_pool71_part_0134
    gPool5p71_pool71_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0137 : BasePool := (.leaf ⟨((-505, -770, 6490), (-770,
    -6457, -826), (6490, -826, 407)), 4, 5, 4,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0138 : BasePool := (.leaf ⟨((-1303, -4090, 4954), (3050,
    4055, 4150), (-5654, 3130, 1097)), 2, 3, 12,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0139 : BasePool := (.node gPool5p71_pool71_part_0137
    gPool5p71_pool71_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0140 : BasePool := (.node gPool5p71_pool71_part_0136
    gPool5p71_pool71_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0141 : BasePool := (.node gPool5p71_pool71_part_0133
    gPool5p71_pool71_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0142 : BasePool := (.leaf ⟨((-1625, -1930, -6050),
    (-3754,
    -4745, 2522), (-5122,
    4090, 71)), 3, 3, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0143 : BasePool := (.leaf ⟨((1015, -6430, 770), (622,
    -679,
    -6490), (6446, 1078, 505)),
    4, 1, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0144 : BasePool := (.node gPool5p71_pool71_part_0142
    gPool5p71_pool71_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0145 : BasePool := (.leaf ⟨((-4391, 4090, -2638), (-4838,
    -4055, 1766), (-530, 3130, 5735)),
    2, 2, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0146 : BasePool := (.leaf ⟨((55, 5390, -3730), (6482,
    -599,
    -770), (-974, -3682, -5335)), 4, 1, 9,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0147 : BasePool := (.node gPool5p71_pool71_part_0145
    gPool5p71_pool71_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0148 : BasePool := (.node gPool5p71_pool71_part_0144
    gPool5p71_pool71_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0149 : BasePool := (.leaf ⟨((-919, -790, 6442), (-58,
    -6505,
    -806), (6490, -170, 905)), 2, 3,
    13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0150 : BasePool := (.leaf ⟨((-1015, -4682, -4474), (3370,
    -4249, 3682), (-5530, -1730, 3065)), 3, 6, 1,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0151 : BasePool := (.node gPool5p71_pool71_part_0149
    gPool5p71_pool71_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0152 : BasePool := (.leaf ⟨((-937, 5770, 2966), (5210,
    2455,
    -3130), (-3866, 1910, -4937)), 3, 3, 2,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0153 : BasePool := (.leaf ⟨((4999, 3110, 2882), (1318,
    3095,
    -5626), (-4030, 4870, 1735)), 4, 2, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0154 : BasePool := (.node gPool5p71_pool71_part_0152
    gPool5p71_pool71_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0155 : BasePool := (.node gPool5p71_pool71_part_0151
    gPool5p71_pool71_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0156 : BasePool := (.node gPool5p71_pool71_part_0148
    gPool5p71_pool71_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0157 : BasePool := (.node gPool5p71_pool71_part_0141
    gPool5p71_pool71_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0158 : BasePool := (.leaf ⟨((3017, -2390, -5306), (-3130,
    -5705, 790), (-4906, 2170,
    -3767)), 4, 3, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0159 : BasePool := (.leaf ⟨((-4937, 1534, -4030), (-2834,
    3463, 4790), (3250, 5350,
    -1945)), 2, 1, 19, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0160 : BasePool := (.node gPool5p71_pool71_part_0158
    gPool5p71_pool71_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0161 : BasePool := (.leaf ⟨((6119, 2350, -58), (1342,
    -3625,
    -5294), (-1930, 4930,
    -3865)), 3, 2, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0162 : BasePool := (.leaf ⟨((-5593, 3370, -574), (-790,
    -2345, -6070), (-3326, -5110,
    2407)), 3, 2, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0163 : BasePool := (.node gPool5p71_pool71_part_0161
    gPool5p71_pool71_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0164 : BasePool := (.node gPool5p71_pool71_part_0160
    gPool5p71_pool71_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0165 : BasePool := (.leaf ⟨((601, 350, 6518), (6418,
    -1225,
    -526), (1190,
    6430, -455)), 4, 2, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0166 : BasePool := (.leaf ⟨((4105, -3934, -3262), (2030,
    5095, -3590), (4690, 1238,
    4409)), 4, 5, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0167 : BasePool := (.node gPool5p71_pool71_part_0165
    gPool5p71_pool71_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0168 : BasePool := (.leaf ⟨((-3833, -4690, -2506), (350,
    -3305, 5650), (-5306,
    3170, 2183)), 4, 3, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0169 : BasePool := (.leaf ⟨((5047, 4054, -1030), (4154,
    -5047, 490), (-490, -1030,
    -6455)), 2, 4, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0170 : BasePool := (.node gPool5p71_pool71_part_0168
    gPool5p71_pool71_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0171 : BasePool := (.node gPool5p71_pool71_part_0167
    gPool5p71_pool71_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0172 : BasePool := (.node gPool5p71_pool71_part_0164
    gPool5p71_pool71_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0173 : BasePool := (.leaf ⟨((5447, 1654, 3250), (2854,
    1703,
    -5650), (-2270, 6110, 695)), 4, 4, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0174 : BasePool := (.leaf ⟨((-55, 6410, -1370), (6358,
    -281,
    -1570),
    (-1594, -1342, -6215)), 2, 1, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0175 : BasePool := (.node gPool5p71_pool71_part_0173
    gPool5p71_pool71_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0176 : BasePool := (.leaf ⟨((-1703, 1654, 6110), (2854,
    -5447,
    2270), (5650, 3250, 695)), 2, 4, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0177 : BasePool := (.leaf ⟨((3305, 5150, 2350), (-590,
    -2393, 6074),
    (5630, -3274, -743)), 2, 6, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0178 : BasePool := (.node gPool5p71_pool71_part_0176
    gPool5p71_pool71_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0179 : BasePool := (.node gPool5p71_pool71_part_0175
    gPool5p71_pool71_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0180 : BasePool := (.leaf ⟨((5623, 3214, -1010), (-2414,
    2473, -5570), (-2350, 5150, 3305)), 1, 1, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0181 : BasePool := (.leaf ⟨((3383, -5570, -706), (1870,
    1895,
    -5990), (5294, 2890, 2567)), 3, 2, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0182 : BasePool := (.node gPool5p71_pool71_part_0180
    gPool5p71_pool71_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0183 : BasePool := (.leaf ⟨((-3113, -2434, -5230), (4766,
    2263, -3890), (3250, -5650, 695)), 4, 1, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0184 : BasePool := (.leaf ⟨((1367, 6410, 106), (-250,
    -55,
    6550), (6406, -1370, 233)), 2, 2, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0185 : BasePool := (.node gPool5p71_pool71_part_0183
    gPool5p71_pool71_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0186 : BasePool := (.node gPool5p71_pool71_part_0182
    gPool5p71_pool71_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0187 : BasePool := (.node gPool5p71_pool71_part_0179
    gPool5p71_pool71_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0188 : BasePool := (.node gPool5p71_pool71_part_0172
    gPool5p71_pool71_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0189 : BasePool := (.node gPool5p71_pool71_part_0157
    gPool5p71_pool71_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0190 : BasePool := (.leaf ⟨((1289, 2030, -6098), (-6398,
    -185, -1414), (-610, 6230, 1945)), 2, 2, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0191 : BasePool := (.leaf ⟨((-55,
    -6358, -1594), (6410, 281, -1342), (1370, -1570, 6215)), 1, 5, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0192 : BasePool := (.node gPool5p71_pool71_part_0190
    gPool5p71_pool71_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0193 : BasePool := (.leaf ⟨((-1993, 5626, 2710), (-6074,
    -2407, 530), (1450, -2350, 5945)), 4, 1, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0194 : BasePool := (.leaf ⟨((6407, 926, 1030), (-674,
    6343,
    -1510), (-1210, 1370, 6295)), 2, 1, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0195 : BasePool := (.node gPool5p71_pool71_part_0193
    gPool5p71_pool71_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0196 : BasePool := (.node gPool5p71_pool71_part_0192
    gPool5p71_pool71_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0197 : BasePool := (.leaf ⟨((-6055, 1910, 1630), (550,
    -3143, 5726), (2450, 5426, 2743)), 2, 5, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0198 : BasePool := (.leaf ⟨((4345, 4174, -2582), (-4670,
    2455, -3890), (-1510, 4418, 4601)), 1, 6, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0199 : BasePool := (.node gPool5p71_pool71_part_0197
    gPool5p71_pool71_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0200 : BasePool := (.leaf ⟨((3383, 706, 5570), (5294,
    -2567,
    -2890), (1870, 5990, -1895)), 3, 4, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0201 : BasePool := (.leaf ⟨((-3065, 4670, -3430), (-3038,
    2009, 5450), (4934, 4138, 1225)), 4, 4, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0202 : BasePool := (.node gPool5p71_pool71_part_0200
    gPool5p71_pool71_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0203 : BasePool := (.node gPool5p71_pool71_part_0199
    gPool5p71_pool71_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0204 : BasePool := (.node gPool5p71_pool71_part_0196
    gPool5p71_pool71_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0205 : BasePool := (.leaf ⟨((-5465, 3614, -202), (-3470,
    -5335, -1570), (-1030, -1202, 6361)), 4,
    6, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0206 : BasePool := (.leaf ⟨((-2137, -2350, -5734), (2350,
    5305, -3050), (5734, -3050, -887)), 1, 3, 17,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0207 : BasePool := (.node gPool5p71_pool71_part_0205
    gPool5p71_pool71_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0208 : BasePool := (.leaf ⟨((4937, 3130, -2966), (1910,
    2455, 5770), (3866, -5210, 937)), 4, 3, 18,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0209 : BasePool := (.leaf ⟨((-905, -4510, -4670), (4030,
    -4087, 3166), (-5090, -2434, 3337)), 3, 6, 8,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0210 : BasePool := (.node gPool5p71_pool71_part_0208
    gPool5p71_pool71_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0211 : BasePool := (.node gPool5p71_pool71_part_0207
    gPool5p71_pool71_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0212 : BasePool := (.leaf ⟨((1799, 2510, -5782), (-818,
    6055, 2374), (6250, 70, 1975)), 1,
    3, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0213 : BasePool := (.leaf ⟨((5095, 3778, 1654), (-3890,
    3529, 3922), (1370, -4030, 4985)), 1, 5, 7,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0214 : BasePool := (.node gPool5p71_pool71_part_0212
    gPool5p71_pool71_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0215 : BasePool := (.leaf ⟨((1703, -6110, -1654), (5650,
    695, 3250), (-2854, -2270, 5447)), 3, 3,
    20, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0216 : BasePool := (.leaf ⟨((-505, 6490, 770), (6490,
    407,
    826), (770, 826, -6457)), 3, 5, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0217 : BasePool := (.node gPool5p71_pool71_part_0215
    gPool5p71_pool71_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0218 : BasePool := (.node gPool5p71_pool71_part_0214
    gPool5p71_pool71_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0219 : BasePool := (.node gPool5p71_pool71_part_0211
    gPool5p71_pool71_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0220 : BasePool := (.node gPool5p71_pool71_part_0204
    gPool5p71_pool71_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0221 : BasePool := (.leaf ⟨((5815, -2330, 1930), (-2906,
    -5465, 2158), (842, -2770,
    -5881)), 1, 3, 20, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0222 : BasePool := (.leaf ⟨((-697, 910, -6454), (5810,
    -2855, -1030), (-2954, -5830,
    -503)), 3, 3, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0223 : BasePool := (.node gPool5p71_pool71_part_0221
    gPool5p71_pool71_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0224 : BasePool := (.leaf ⟨((-3319, 4858, -2890), (1030,
    3815, 5230), (5558, 2194,
    -2695)), 3, 1, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0225 : BasePool := (.leaf ⟨((-695, -4514, 4702), (2270,
    4265, 4430), (-6110, 2098, 1111)),
    1, 6, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0226 : BasePool := (.node gPool5p71_pool71_part_0224
    gPool5p71_pool71_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0227 : BasePool := (.node gPool5p71_pool71_part_0223
    gPool5p71_pool71_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0228 : BasePool := (.leaf ⟨((-5993, 1190, 2374), (2330,
    -455, 6110), (1274, 6430,
    -7)), 3, 3, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0229 : BasePool := (.leaf ⟨((3383, -5294, 1870), (-706,
    -2567, -5990), (5570, 2890, -1895)),
    4, 4, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0230 : BasePool := (.node gPool5p71_pool71_part_0228
    gPool5p71_pool71_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0231 : BasePool := (.leaf ⟨((6055, -2050, -1450), (-770,
    2087, -6166), (2390, 5866, 1687)),
    4, 6, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0232 : BasePool := (.leaf ⟨((-5945, 2050, -1850), (-2750,
    -4793, 3526), (-250, 3974, 5207)), 1, 5,
    8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0233 : BasePool := (.node gPool5p71_pool71_part_0231
    gPool5p71_pool71_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0234 : BasePool := (.node gPool5p71_pool71_part_0230
    gPool5p71_pool71_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0235 : BasePool := (.node gPool5p71_pool71_part_0227
    gPool5p71_pool71_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0236 : BasePool := (.leaf ⟨((-4937, 3130, 2966), (1910,
    -2455, 5770), (3866,
    5210, 937)), 2, 3, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0237 : BasePool := (.leaf ⟨((377, -1430, 6386), (-3190,
    5545, 1430), (-5714, -3190,
    -377)), 3, 2, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0238 : BasePool := (.node gPool5p71_pool71_part_0236
    gPool5p71_pool71_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0239 : BasePool := (.leaf ⟨((-3017, -1394, 5650), (-2194,
    6167, 350), (-5390,
    -1730, -3305)), 1, 4, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0240 : BasePool := (.leaf ⟨((6263, -734, 1790), (-866,
    -6487, 370), (1730, -590,
    -6295)), 3, 4, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0241 : BasePool := (.node gPool5p71_pool71_part_0239
    gPool5p71_pool71_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0242 : BasePool := (.node gPool5p71_pool71_part_0238
    gPool5p71_pool71_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0243 : BasePool := (.leaf ⟨((-3065, 5530, -1730), (2282,
    2951, 5390),
    (5326, 1918, -3305)), 1, 1, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0244 : BasePool := (.leaf ⟨((2665, -2402, -5486), (4030,
    5161, -302), (4430,
    -3250, 3575)), 1, 5, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0245 : BasePool := (.node gPool5p71_pool71_part_0243
    gPool5p71_pool71_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0246 : BasePool := (.leaf ⟨((3367, 2750, 4906), (-5390,
    -55,
    3730), (1606,
    -5950, 2233)), 3, 2, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0247 : BasePool := (.leaf ⟨((1511, -6202, -1490), (-4970,
    -185, -4270), (3998, 2114,
    -4745)), 2, 1, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0248 : BasePool := (.node gPool5p71_pool71_part_0246
    gPool5p71_pool71_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0249 : BasePool := (.node gPool5p71_pool71_part_0245
    gPool5p71_pool71_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0250 : BasePool := (.node gPool5p71_pool71_part_0242
    gPool5p71_pool71_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0251 : BasePool := (.node gPool5p71_pool71_part_0235
    gPool5p71_pool71_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0252 : BasePool := (.node gPool5p71_pool71_part_0220
    gPool5p71_pool71_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0253 : BasePool := (.node gPool5p71_pool71_part_0189
    gPool5p71_pool71_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0254 : BasePool := (.node gPool5p71_pool71_part_0126
    gPool5p71_pool71_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0255 : BasePool := (.leaf ⟨((-4745, 1370, 4310), (-1930,
    -6263, -134), (4090, -1366, 4937)), 4, 5, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0256 : BasePool := (.leaf ⟨((1751, -4118, 4790), (-4310,
    2855, 4030), (-4618, -4226, -1945)), 3, 4, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0257 : BasePool := (.node gPool5p71_pool71_part_0255
    gPool5p71_pool71_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0258 : BasePool := (.leaf ⟨((-1993, -2710, -5626),
    (-1450,
    5945, -2350), (6074, 530, -2407)), 1, 3, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0259 : BasePool := (.leaf ⟨((-185, 434, 6538), (-2030,
    6215,
    -470), (-6230, -2038, -41)), 3, 6, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0260 : BasePool := (.node gPool5p71_pool71_part_0258
    gPool5p71_pool71_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0261 : BasePool := (.node gPool5p71_pool71_part_0257
    gPool5p71_pool71_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0262 : BasePool := (.leaf ⟨((-1015, 6430, 770), (-622,
    679,
    -6490), (-6446, -1078, 505)), 3, 1, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0263 : BasePool := (.leaf ⟨((-919, 790, -6442), (58,
    -6505,
    -806), (-6490, -170, 905)), 3, 2, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0264 : BasePool := (.node gPool5p71_pool71_part_0262
    gPool5p71_pool71_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0265 : BasePool := (.leaf ⟨((-4105, 2030, -4690), (-3934,
    -5095, 1238), (-3262, 3590, 4409)), 1, 2, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0266 : BasePool := (.leaf ⟨((-121, -5522, -3530), (6350,
    775, -1430), (1622, -3446, 5335)), 4, 4, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0267 : BasePool := (.node gPool5p71_pool71_part_0265
    gPool5p71_pool71_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0268 : BasePool := (.node gPool5p71_pool71_part_0264
    gPool5p71_pool71_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0269 : BasePool := (.node gPool5p71_pool71_part_0261
    gPool5p71_pool71_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0270 : BasePool := (.leaf ⟨((185, 434, -6538), (2030,
    6215,
    470), (6230, -2038, 41)), 1, 5,
    17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0271 : BasePool := (.leaf ⟨((-919, -790, -6442), (-58,
    -6505, 806), (-6490, 170, 905)), 1, 2, 20, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0272 : BasePool := (.node gPool5p71_pool71_part_0270
    gPool5p71_pool71_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0273 : BasePool := (.leaf ⟨((-1225, 6350, 1070), (1922,
    -679, 6230), (6146, 1478, -1735)), 1, 1, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0274 : BasePool := (.leaf ⟨((4585, 2506, 3958), (4570,
    -1175, -4550), (-1030, 5942, -2569)), 1, 5, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0275 : BasePool := (.node gPool5p71_pool71_part_0273
    gPool5p71_pool71_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0276 : BasePool := (.node gPool5p71_pool71_part_0272
    gPool5p71_pool71_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0277 : BasePool := (.leaf ⟨((-6439, 1190, -302), (-602,
    -1655, 6314), (1070, 6230, 1735)), 2, 2, 5,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0278 : BasePool := (.leaf ⟨((-1895, -5654, -2722),
    (-3670,
    3305, -4310), (5090, 278, -4121)), 2, 5, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0279 : BasePool := (.node gPool5p71_pool71_part_0277
    gPool5p71_pool71_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0280 : BasePool := (.leaf ⟨((-1625, -3754, -5122), (1930,
    4745, -4090), (6050, -2522, -71)), 4, 5, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0281 : BasePool := (.leaf ⟨((-2585, -4730, 3730), (-5654,
    505, -3278), (2078, -4510, -4279)), 1, 3, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0282 : BasePool := (.node gPool5p71_pool71_part_0280
    gPool5p71_pool71_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0283 : BasePool := (.node gPool5p71_pool71_part_0279
    gPool5p71_pool71_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0284 : BasePool := (.node gPool5p71_pool71_part_0276
    gPool5p71_pool71_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0285 : BasePool := (.node gPool5p71_pool71_part_0269
    gPool5p71_pool71_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0286 : BasePool := (.leaf ⟨((-5095, -3934, -1238), (2030,
    -4105, 4690), (-3590, 3262,
    4409)), 2, 6, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0287 : BasePool := (.leaf ⟨((-5671, -3122, -1030), (3010,
    -4105, -4130), (1322, -4046,
    4985)), 3, 4, 20, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0288 : BasePool := (.node gPool5p71_pool71_part_0286
    gPool5p71_pool71_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0289 : BasePool := (.leaf ⟨((5353, 3746, -530), (3646,
    -5353, -1010), (-1010, 530,
    -6455)), 3, 4, 20, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0290 : BasePool := (.leaf ⟨((4585, -1030, -4570), (3958,
    -2569, 4550), (-2506, -5942,
    -1175)), 4, 4, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0291 : BasePool := (.node gPool5p71_pool71_part_0289
    gPool5p71_pool71_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0292 : BasePool := (.node gPool5p71_pool71_part_0288
    gPool5p71_pool71_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0293 : BasePool := (.leaf ⟨((-1703, 5650, -2854), (-6110,
    -695, 2270),
    (1654, 3250, 5447)), 2, 2, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0294 : BasePool := (.leaf ⟨((-5623, -2414, 2350), (3214,
    -2473, 5150), (-1010,
    5570, 3305)), 4, 1, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0295 : BasePool := (.node gPool5p71_pool71_part_0293
    gPool5p71_pool71_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0296 : BasePool := (.leaf ⟨((-1111, 4430, -4702), (-2098,
    4265, 4514), (6110,
    2270, 695)), 1, 3, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0297 : BasePool := (.leaf ⟨((695, 6470, -790), (-3526,
    -295,
    -5518), (-5482, 1010,
    3449)), 1, 2, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0298 : BasePool := (.node gPool5p71_pool71_part_0296
    gPool5p71_pool71_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0299 : BasePool := (.node gPool5p71_pool71_part_0295
    gPool5p71_pool71_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0300 : BasePool := (.node gPool5p71_pool71_part_0292
    gPool5p71_pool71_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0301 : BasePool := (.leaf ⟨((-2087, 6166, -770), (5866,
    1687,
    -2390), (-2050, -1450, -6055)), 1, 4, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0302 : BasePool := (.leaf ⟨((-5735, 530, -3130), (2434,
    -3415,
    -5038), (-2038, -5570, 2791)), 4, 2, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0303 : BasePool := (.node gPool5p71_pool71_part_0301
    gPool5p71_pool71_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0304 : BasePool := (.leaf ⟨((6505, 338, 734), (-610,
    5959,
    2662), (-530, -2710, 5945)), 4, 5, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0305 : BasePool := (.leaf ⟨((-937, 6466, 530), (-6466,
    -887,
    -610),
    (-530, -610, 6505)), 3, 4, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0306 : BasePool := (.node gPool5p71_pool71_part_0304
    gPool5p71_pool71_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0307 : BasePool := (.node gPool5p71_pool71_part_0303
    gPool5p71_pool71_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0308 : BasePool := (.leaf ⟨((-5305, 3586, -1402), (-2270,
    -985, 6070), (3110, 5398, 2039)), 3, 5, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0309 : BasePool := (.leaf ⟨((-5255, -3886, 502), (-2830,
    4345,
    4010), (-2710, 2998, -5161)), 3, 5, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0310 : BasePool := (.node gPool5p71_pool71_part_0308
    gPool5p71_pool71_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0311 : BasePool := (.leaf ⟨((-1111, 4702, -4430), (-6110,
    695, 2270), (2098, 4514, 4265)), 4, 1, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0312 : BasePool := (.leaf ⟨((-2791, 5038, -3130), (5570,
    3415,
    530), (2038, -2434, -5735)), 3, 4, 19, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0313 : BasePool := (.node gPool5p71_pool71_part_0311
    gPool5p71_pool71_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0314 : BasePool := (.node gPool5p71_pool71_part_0310
    gPool5p71_pool71_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0315 : BasePool := (.node gPool5p71_pool71_part_0307
    gPool5p71_pool71_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0316 : BasePool := (.node gPool5p71_pool71_part_0300
    gPool5p71_pool71_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0317 : BasePool := (.node gPool5p71_pool71_part_0285
    gPool5p71_pool71_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0318 : BasePool := (.leaf ⟨((4345, -4906, 142), (-4730,
    -4135, 1870), (-1310, -1342, -6281)), 3, 5, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0319 : BasePool := (.leaf ⟨((-4345, -1790, -4570),
    (-4642,
    3481, 3050), (1594, 5258, -3575)), 3, 4, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0320 : BasePool := (.node gPool5p71_pool71_part_0318
    gPool5p71_pool71_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0321 : BasePool := (.leaf ⟨((-2855, 5266, 2662), (2770,
    -1415, 5770), (5210, 3638, -1609)), 1, 6, 20, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0322 : BasePool := (.leaf ⟨((-1975, -6250, 70), (3898,
    -1289, -5110), (4886, -1498, 4105)), 2, 4, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0323 : BasePool := (.node gPool5p71_pool71_part_0321
    gPool5p71_pool71_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0324 : BasePool := (.node gPool5p71_pool71_part_0320
    gPool5p71_pool71_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0325 : BasePool := (.leaf ⟨((-2519, 3242, -5110), (5530,
    -1015, -3370), (-2458, -5606, -2345)), 4, 4, 19, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0326 : BasePool := (.leaf ⟨((2263, 4766, 3890), (-2434,
    -3113, 5230), (5650, -3250, 695)), 4, 4, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0327 : BasePool := (.node gPool5p71_pool71_part_0325
    gPool5p71_pool71_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0328 : BasePool := (.leaf ⟨((2857, -3010, 5074), (3010,
    -4105, -4130), (5074, 4130, -407)), 3, 3, 20, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0329 : BasePool := (.leaf ⟨((-4375, 1018, 4774), (-4150,
    -4151, -2918), (2570, -4970, 3415)), 4, 5, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0330 : BasePool := (.node gPool5p71_pool71_part_0328
    gPool5p71_pool71_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0331 : BasePool := (.node gPool5p71_pool71_part_0327
    gPool5p71_pool71_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0332 : BasePool := (.node gPool5p71_pool71_part_0324
    gPool5p71_pool71_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0333 : BasePool := (.leaf ⟨((-6185, -1358, -1694),
    (-2030,
    5431, 3058), (770, 3410, -5545)), 1, 5,
    8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0334 : BasePool := (.leaf ⟨((-5095, 1238, -3934), (3590,
    4409, -3262), (2030, -4690, -4105)), 1, 6, 7,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0335 : BasePool := (.node gPool5p71_pool71_part_0333
    gPool5p71_pool71_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0336 : BasePool := (.leaf ⟨((-2855, -2662, -5266),
    (-5210,
    -1609, 3638), (-2770, 5770, -1415)), 4,
    5, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0337 : BasePool := (.leaf ⟨((-1799, 5918, -2170), (5090,
    2695, 3130), (3718, -826, -5335)), 4, 1, 19,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0338 : BasePool := (.node gPool5p71_pool71_part_0336
    gPool5p71_pool71_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0339 : BasePool := (.node gPool5p71_pool71_part_0335
    gPool5p71_pool71_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0340 : BasePool := (.leaf ⟨((-2855, 2662, -5266), (5210,
    -1609, -3638), (-2770, -5770,
    -1415)), 2, 6, 19, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0341 : BasePool := (.leaf ⟨((-1015, 770, -6430), (-6446,
    505, 1078), (622, 6490, 679)),
    1, 3, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0342 : BasePool := (.node gPool5p71_pool71_part_0340
    gPool5p71_pool71_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0343 : BasePool := (.leaf ⟨((1015, 770, 6430), (6446,
    505,
    -1078), (-622, 6490, -679)), 3,
    3, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0344 : BasePool := (.leaf ⟨((6215, -470, -2030), (-154,
    6265, -1922), (2078, 1870, 5929)), 4, 2, 16,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0345 : BasePool := (.node gPool5p71_pool71_part_0343
    gPool5p71_pool71_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0346 : BasePool := (.node gPool5p71_pool71_part_0342
    gPool5p71_pool71_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0347 : BasePool := (.node gPool5p71_pool71_part_0339
    gPool5p71_pool71_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0348 : BasePool := (.node gPool5p71_pool71_part_0332
    gPool5p71_pool71_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0349 : BasePool := (.leaf ⟨((5095, -2954, -2878), (-3430,
    -5575, -350),
    (-2290, 1778, -5879)), 2, 6, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0350 : BasePool := (.leaf ⟨((6361, 202, 1570), (-1030,
    5465,
    3470), (-1202,
    -3614, 5335)), 1, 4, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0351 : BasePool := (.node gPool5p71_pool71_part_0349
    gPool5p71_pool71_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0352 : BasePool := (.leaf ⟨((-215, 6530, 530), (4706,
    -215,
    4558), (4558,
    530, -4681)), 4, 2, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0353 : BasePool := (.leaf ⟨((4345, 4906, 142), (4730,
    -4135,
    -1870), (-1310, 1342,
    -6281)), 1, 6, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0354 : BasePool := (.node gPool5p71_pool71_part_0352
    gPool5p71_pool71_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0355 : BasePool := (.node gPool5p71_pool71_part_0351
    gPool5p71_pool71_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0356 : BasePool := (.leaf ⟨((4007, 3710, -3626), (2030,
    3095, 5410),
    (4774, -4430, 743)), 2, 3, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0357 : BasePool := (.leaf ⟨((2057, 3530, 5126), (-4790,
    4345, -1070), (-3974,
    -3410, 3943)), 1, 2, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0358 : BasePool := (.node gPool5p71_pool71_part_0356
    gPool5p71_pool71_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0359 : BasePool := (.leaf ⟨((1625, 902, -6286), (4550,
    4361,
    1802), (4430,
    -4810, 455)), 1, 6, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0360 : BasePool := (.leaf ⟨((-3689, 2510, -4802), (302,
    -5705, -3214), (-5410, -2030,
    3095)), 3, 2, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0361 : BasePool := (.node gPool5p71_pool71_part_0359
    gPool5p71_pool71_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0362 : BasePool := (.node gPool5p71_pool71_part_0358
    gPool5p71_pool71_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0363 : BasePool := (.node gPool5p71_pool71_part_0355
    gPool5p71_pool71_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0364 : BasePool := (.leaf ⟨((-6295, -1730, -590), (-146,
    2585,
    -6022), (1822, -5770, -2521)), 4, 3, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0365 : BasePool := (.leaf ⟨((-2855, -5266, -2662),
    (-2770,
    -1415,
    5770), (-5210, 3638, -1609)), 4, 6, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0366 : BasePool := (.node gPool5p71_pool71_part_0364
    gPool5p71_pool71_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0367 : BasePool := (.leaf ⟨((569, -6442, -1070), (5830,
    985,
    -2830), (2942, -706, 5815)), 2, 4, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0368 : BasePool := (.leaf ⟨((-4873, -4214, -1210),
    (-1414,
    3223,
    -5530), (4150, -3850, -3305)), 3, 1, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0369 : BasePool := (.node gPool5p71_pool71_part_0367
    gPool5p71_pool71_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0370 : BasePool := (.node gPool5p71_pool71_part_0366
    gPool5p71_pool71_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0371 : BasePool := (.leaf ⟨((-4745, 4310, -1370),
    (4090, 4937, 1366), (1930, 134, -6263)), 3, 5, 20, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0372 : BasePool := (.leaf ⟨((-4039, -5102, 790), (4270,
    -3865, -3130), (2902, -1414, 5705)), 4, 1, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0373 : BasePool := (.node gPool5p71_pool71_part_0371
    gPool5p71_pool71_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0374 : BasePool := (.leaf ⟨((-3319, -2890, 4858),
    (5558, -2695, 2194), (1030, 5230, 3815)), 2, 2, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0375 : BasePool := (.leaf ⟨((1927, 5714, -2570), (5986,
    -2473, -1010), (-1850, -2050, -5945)), 3, 4, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0376 : BasePool := (.node gPool5p71_pool71_part_0374
    gPool5p71_pool71_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0377 : BasePool := (.node gPool5p71_pool71_part_0373
    gPool5p71_pool71_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0378 : BasePool := (.node gPool5p71_pool71_part_0370
    gPool5p71_pool71_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0379 : BasePool := (.node gPool5p71_pool71_part_0363
    gPool5p71_pool71_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0380 : BasePool := (.node gPool5p71_pool71_part_0348
    gPool5p71_pool71_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0381 : BasePool := (.node gPool5p71_pool71_part_0317
    gPool5p71_pool71_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0382 : BasePool := (.leaf ⟨((-1687, -3710, 5134), (50,
    5305,
    3850), (-6334, 1030, -1337)), 4, 2, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0383 : BasePool := (.leaf ⟨((3911, 4730, -2302), (-4198,
    4535, 2186), (3170, 170, 5735)), 1, 2, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0384 : BasePool := (.node gPool5p71_pool71_part_0382
    gPool5p71_pool71_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0385 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0386 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0387 : BasePool := (.node gPool5p71_pool71_part_0385
    gPool5p71_pool71_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0388 : BasePool := (.node gPool5p71_pool71_part_0384
    gPool5p71_pool71_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0389 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4,
    0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0390 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0391 : BasePool := (.node gPool5p71_pool71_part_0389
    gPool5p71_pool71_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0392 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4,
    0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0393 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0394 : BasePool := (.node gPool5p71_pool71_part_0392
    gPool5p71_pool71_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0395 : BasePool := (.node gPool5p71_pool71_part_0391
    gPool5p71_pool71_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0396 : BasePool := (.node gPool5p71_pool71_part_0388
    gPool5p71_pool71_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0397 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370,
    4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0398 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370,
    4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0399 : BasePool := (.node gPool5p71_pool71_part_0397
    gPool5p71_pool71_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0400 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370),
    (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0401 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370),
    (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0402 : BasePool := (.node gPool5p71_pool71_part_0400
    gPool5p71_pool71_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0403 : BasePool := (.node gPool5p71_pool71_part_0399
    gPool5p71_pool71_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0404 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0405 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0406 : BasePool := (.node gPool5p71_pool71_part_0404
    gPool5p71_pool71_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0407 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0408 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0409 : BasePool := (.node gPool5p71_pool71_part_0407
    gPool5p71_pool71_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0410 : BasePool := (.node gPool5p71_pool71_part_0406
    gPool5p71_pool71_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0411 : BasePool := (.node gPool5p71_pool71_part_0403
    gPool5p71_pool71_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0412 : BasePool := (.node gPool5p71_pool71_part_0396
    gPool5p71_pool71_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0413 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0414 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0415 : BasePool := (.node gPool5p71_pool71_part_0413
    gPool5p71_pool71_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0416 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0417 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0418 : BasePool := (.node gPool5p71_pool71_part_0416
    gPool5p71_pool71_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0419 : BasePool := (.node gPool5p71_pool71_part_0415
    gPool5p71_pool71_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0420 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370,
    -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0421 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370,
    -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0422 : BasePool := (.node gPool5p71_pool71_part_0420
    gPool5p71_pool71_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0423 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370,
    4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0424 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370,
    4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0425 : BasePool := (.node gPool5p71_pool71_part_0423
    gPool5p71_pool71_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0426 : BasePool := (.node gPool5p71_pool71_part_0422
    gPool5p71_pool71_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0427 : BasePool := (.node gPool5p71_pool71_part_0419
    gPool5p71_pool71_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0428 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0429 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0430 : BasePool := (.node gPool5p71_pool71_part_0428
    gPool5p71_pool71_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0431 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0432 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0433 : BasePool := (.node gPool5p71_pool71_part_0431
    gPool5p71_pool71_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0434 : BasePool := (.node gPool5p71_pool71_part_0430
    gPool5p71_pool71_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0435 : BasePool := (.leaf ⟨((-2185,
    -4370, -4370), (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0436 : BasePool := (.leaf ⟨((-2185,
    -4370, -4370), (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0437 : BasePool := (.node gPool5p71_pool71_part_0435
    gPool5p71_pool71_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0438 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0439 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0440 : BasePool := (.node gPool5p71_pool71_part_0438
    gPool5p71_pool71_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0441 : BasePool := (.node gPool5p71_pool71_part_0437
    gPool5p71_pool71_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0442 : BasePool := (.node gPool5p71_pool71_part_0434
    gPool5p71_pool71_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0443 : BasePool := (.node gPool5p71_pool71_part_0427
    gPool5p71_pool71_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0444 : BasePool := (.node gPool5p71_pool71_part_0412
    gPool5p71_pool71_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0445 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370,
    4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0446 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370,
    4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0447 : BasePool := (.node gPool5p71_pool71_part_0445
    gPool5p71_pool71_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0448 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370),
    (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0449 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370),
    (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0450 : BasePool := (.node gPool5p71_pool71_part_0448
    gPool5p71_pool71_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0451 : BasePool := (.node gPool5p71_pool71_part_0447
    gPool5p71_pool71_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0452 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0453 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0454 : BasePool := (.node gPool5p71_pool71_part_0452
    gPool5p71_pool71_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0455 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0456 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0457 : BasePool := (.node gPool5p71_pool71_part_0455
    gPool5p71_pool71_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0458 : BasePool := (.node gPool5p71_pool71_part_0454
    gPool5p71_pool71_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0459 : BasePool := (.node gPool5p71_pool71_part_0451
    gPool5p71_pool71_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0460 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0461 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0462 : BasePool := (.node gPool5p71_pool71_part_0460
    gPool5p71_pool71_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0463 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0464 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0465 : BasePool := (.node gPool5p71_pool71_part_0463
    gPool5p71_pool71_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0466 : BasePool := (.node gPool5p71_pool71_part_0462
    gPool5p71_pool71_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0467 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4,
    0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0468 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0469 : BasePool := (.node gPool5p71_pool71_part_0467
    gPool5p71_pool71_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0470 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4,
    0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0471 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0472 : BasePool := (.node gPool5p71_pool71_part_0470
    gPool5p71_pool71_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0473 : BasePool := (.node gPool5p71_pool71_part_0469
    gPool5p71_pool71_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0474 : BasePool := (.node gPool5p71_pool71_part_0466
    gPool5p71_pool71_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0475 : BasePool := (.node gPool5p71_pool71_part_0459
    gPool5p71_pool71_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0476 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370),
    (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0477 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370),
    (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0478 : BasePool := (.node gPool5p71_pool71_part_0476
    gPool5p71_pool71_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0479 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185,
    4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0480 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185,
    4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0481 : BasePool := (.node gPool5p71_pool71_part_0479
    gPool5p71_pool71_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0482 : BasePool := (.node gPool5p71_pool71_part_0478
    gPool5p71_pool71_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0483 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0484 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0485 : BasePool := (.node gPool5p71_pool71_part_0483
    gPool5p71_pool71_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0486 : BasePool := (.leaf ⟨((-2185, -4370,
    -4370), (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0487 : BasePool := (.leaf ⟨((-2185, -4370,
    -4370), (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0488 : BasePool := (.node gPool5p71_pool71_part_0486
    gPool5p71_pool71_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0489 : BasePool := (.node gPool5p71_pool71_part_0485
    gPool5p71_pool71_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0490 : BasePool := (.node gPool5p71_pool71_part_0482
    gPool5p71_pool71_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0491 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0492 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0493 : BasePool := (.node gPool5p71_pool71_part_0491
    gPool5p71_pool71_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0494 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0495 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0496 : BasePool := (.node gPool5p71_pool71_part_0494
    gPool5p71_pool71_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0497 : BasePool := (.node gPool5p71_pool71_part_0493
    gPool5p71_pool71_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0498 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370,
    -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0499 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370,
    -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0500 : BasePool := (.node gPool5p71_pool71_part_0498
    gPool5p71_pool71_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0501 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370,
    4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0502 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370,
    4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0503 : BasePool := (.node gPool5p71_pool71_part_0501
    gPool5p71_pool71_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0504 : BasePool := (.node gPool5p71_pool71_part_0500
    gPool5p71_pool71_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0505 : BasePool := (.node gPool5p71_pool71_part_0497
    gPool5p71_pool71_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0506 : BasePool := (.node gPool5p71_pool71_part_0490
    gPool5p71_pool71_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0507 : BasePool := (.node gPool5p71_pool71_part_0475
    gPool5p71_pool71_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0508 : BasePool := (.node gPool5p71_pool71_part_0444
    gPool5p71_pool71_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0509 : BasePool := (.node gPool5p71_pool71_part_0381
    gPool5p71_pool71_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p71_pool71_part_0510 : BasePool := (.node gPool5p71_pool71_part_0254
    gPool5p71_pool71_part_0509)

/-- Generated certificate root. -/
noncomputable def pool71 : BasePool := gPool5p71_pool71_part_0510

theorem pool71_ok : poolValid 19 23 dirs19 dirs23 pool71 = true := by
  decide +kernel

end Sun273568.Quad.Geo5
