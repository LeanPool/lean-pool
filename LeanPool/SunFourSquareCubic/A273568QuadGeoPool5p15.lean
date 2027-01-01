/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable5

/-! # Quad Geo Pool5p15 -/

@[expose] public section

namespace Sun273568.Quad.Geo5
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool15` for the quad geo pool5p15 case. -/
noncomputable abbrev gPool5p15_pool15Part0000 : BasePool := (.leaf ⟨((-2455, 218, -6074), (5210,
    3449, -1982), (3130, -5570, -1465)), 2, 6, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0001 : BasePool := (.leaf ⟨((6025, -554, 2522), (-1430,
    4615,
    4430), (-2150, -4622, 4121)), 2, 6, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0002 : BasePool := (.node gPool5p15_pool15Part0000
    gPool5p15_pool15Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0003 : BasePool := (.leaf ⟨((3305, -3110, 4730), (4618,
    4649,
    -170), (-3274, 3418, 4535)), 3, 1, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0004 : BasePool := (.leaf ⟨((2695, 1310, 5830), (1138,
    -6391, 910),
    (5866, 638, -2855)), 3, 1, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0005 : BasePool := (.node gPool5p15_pool15Part0003
    gPool5p15_pool15Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0006 : BasePool := (.node gPool5p15_pool15Part0002
    gPool5p15_pool15Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0007 : BasePool := (.leaf ⟨((5335, 1430, -3530), (-2522,
    5879,
    -1430), (2854, 2522, 5335)), 3, 1, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0008 : BasePool := (.leaf ⟨((-4265, 4430, -2270), (2098,
    -1111,
    -6110), (-4514, -4702, -695)), 3, 1, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0009 : BasePool := (.node gPool5p15_pool15Part0007
    gPool5p15_pool15Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0010 : BasePool := (.leaf ⟨((2521, -1822, 5770), (590,
    6295,
    1730), (-6022, -146, 2585)), 3, 1, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0011 : BasePool := (.leaf ⟨((-5735, 3170, -170), (-2302,
    -3911, 4730),
    (2186, 4198, 4535)), 3, 1, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0012 : BasePool := (.node gPool5p15_pool15Part0010
    gPool5p15_pool15Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0013 : BasePool := (.node gPool5p15_pool15Part0009
    gPool5p15_pool15Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0014 : BasePool := (.node gPool5p15_pool15Part0006
    gPool5p15_pool15Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0015 : BasePool := (.leaf ⟨((4087, -2434, 4510),
    (3166, -3337, -4670), (4030, 5090, -905)), 3, 1, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0016 : BasePool := (.leaf ⟨((3767, 4906, -2170), (-5306,
    3017, -2390), (-790, 3130, 5705)), 3, 1, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0017 : BasePool := (.node gPool5p15_pool15Part0015
    gPool5p15_pool15Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0018 : BasePool := (.leaf ⟨((-2665, -1370, -5830),
    (5882, 601, -2830), (1126, -6382, 985)), 3, 1, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0019 : BasePool := (.leaf ⟨((3193, -3526, 4510), (3526,
    -2857, -4730), (4510, 4730, 505)), 3, 1, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0020 : BasePool := (.node gPool5p15_pool15Part0018
    gPool5p15_pool15Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0021 : BasePool := (.node gPool5p15_pool15Part0017
    gPool5p15_pool15Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0022 : BasePool := (.leaf ⟨((1687, 2390, 5866),
    (-1450, 6055, -2050), (-6166, -770, 2087)), 3, 2, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0023 : BasePool := (.leaf ⟨((4055, 4930, 1490), (-1394,
    -775, 6358), (4958, -4250, 569)), 3, 2, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0024 : BasePool := (.node gPool5p15_pool15Part0022
    gPool5p15_pool15Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0025 : BasePool := (.leaf ⟨((-2473, -5150, -3214), (5570,
    -3305, 1010), (-2414, -2350, 5623)), 3, 2, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0026 : BasePool := (.leaf ⟨((1975, -70, 6250), (2374,
    -6055,
    -818), (5782, 2510, -1799)), 3, 2, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0027 : BasePool := (.node gPool5p15_pool15Part0025
    gPool5p15_pool15Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0028 : BasePool := (.node gPool5p15_pool15Part0024
    gPool5p15_pool15Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0029 : BasePool := (.node gPool5p15_pool15Part0021
    gPool5p15_pool15Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0030 : BasePool := (.node gPool5p15_pool15Part0014
    gPool5p15_pool15Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0031 : BasePool := (.leaf ⟨((5033,
    3370, -2506), (-2330, 5495, 2710), (3494, -1190, 5417)), 3, 2, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0032 : BasePool := (.leaf ⟨((6055, -70,
    -2510), (-2374, 1975, -5782), (818, 6250, 1799)), 3, 2, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0033 : BasePool := (.node gPool5p15_pool15Part0031
    gPool5p15_pool15Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0034 : BasePool := (.leaf ⟨((-1399, -530,
    -6382), (-5518, 3415, 926), (3250, 5570, -1175)), 3, 2, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0035 : BasePool := (.leaf ⟨((-2233, -6110, 806),
    (5330, -2345, -3010), (3094, -370, 5767)), 3, 2, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0036 : BasePool := (.node gPool5p15_pool15Part0034
    gPool5p15_pool15Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0037 : BasePool := (.node gPool5p15_pool15Part0033
    gPool5p15_pool15Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0038 : BasePool := (.leaf ⟨((5671,
    -3010, -1322), (3122, 4105, 4046), (-1030, -4130, 4985)), 3, 2, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0039 : BasePool := (.leaf ⟨((-743, -2350,
    -6074), (5630, -3305, 590), (-3274, -5150, 2393)), 3, 2, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0040 : BasePool := (.node gPool5p15_pool15Part0038
    gPool5p15_pool15Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0041 : BasePool := (.leaf ⟨((-4937,
    1910, -3866), (3130, -2455, -5210), (-2966, -5770, 937)), 3, 2, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0042 : BasePool := (.leaf ⟨((-3833,
    -4690, 2506), (350, -3305, -5650), (5306, -3170, 2183)), 3, 2, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0043 : BasePool := (.node gPool5p15_pool15Part0041
    gPool5p15_pool15Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0044 : BasePool := (.node gPool5p15_pool15Part0040
    gPool5p15_pool15Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0045 : BasePool := (.node gPool5p15_pool15Part0037
    gPool5p15_pool15Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0046 : BasePool := (.leaf ⟨((5753, -770, -3046), (-1070,
    5495, -3410), (2954, 3490, 4697)), 3, 2, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0047 : BasePool := (.leaf ⟨((-4937, -4030, 1534), (-3250,
    1945, -5350), (2834, -4790, -3463)), 3, 2, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0048 : BasePool := (.node gPool5p15_pool15Part0046
    gPool5p15_pool15Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0049 : BasePool := (.leaf ⟨((-5945, 2570, -1010), (-2486,
    -6025, -698), (-1202, -250, 6439)), 3, 2, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0050 : BasePool := (.leaf ⟨((-5495, 1070, -3410), (-3566,
    -1225, 5362), (238, 6350, 1609)), 3, 2, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0051 : BasePool := (.node gPool5p15_pool15Part0049
    gPool5p15_pool15Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0052 : BasePool := (.node gPool5p15_pool15Part0048
    gPool5p15_pool15Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0053 : BasePool := (.leaf ⟨((-2407, -6074, 530), (5626,
    -1993, 2710), (-2350, 1450, 5945)), 3, 4,
    2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0054 : BasePool := (.leaf ⟨((-3463, 1534, -5350), (2834,
    -4937, -3250), (-4790, -4030, 1945)), 3, 4, 2,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0055 : BasePool := (.node gPool5p15_pool15Part0053
    gPool5p15_pool15Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0056 : BasePool := (.leaf ⟨((-4519, 742, -4690), (-4550,
    1175, 4570), (1358, 6406, -295)), 3, 4, 3,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0057 : BasePool := (.leaf ⟨((4615, 2330, 4030), (-3802,
    5161, 1370), (-2686, -3302, 4985)), 3, 4, 4,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0058 : BasePool := (.node gPool5p15_pool15Part0056
    gPool5p15_pool15Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0059 : BasePool := (.node gPool5p15_pool15Part0055
    gPool5p15_pool15Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0060 : BasePool := (.node gPool5p15_pool15Part0052
    gPool5p15_pool15Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0061 : BasePool := (.node gPool5p15_pool15Part0045
    gPool5p15_pool15Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0062 : BasePool := (.node gPool5p15_pool15Part0030
    gPool5p15_pool15Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0063 : BasePool := (.leaf ⟨((6185, -2030, 770), (1358,
    5431,
    3410),
    (-1694, -3058, 5545)), 3, 4, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0064 : BasePool := (.leaf ⟨((5095, 3590, -2030), (1238,
    -4409, -4690),
    (-3934, 3262, -4105)), 3, 4, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0065 : BasePool := (.node gPool5p15_pool15Part0063
    gPool5p15_pool15Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0066 : BasePool := (.leaf ⟨((-5353, 3754, 470), (3254,
    4153,
    3890),
    (1930, 3410, -5255)), 3, 4, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0067 : BasePool := (.leaf ⟨((-3577, -4514, -3130), (686,
    -4073, 5090), (-5450,
    2450, 2695)), 3, 4, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0068 : BasePool := (.node gPool5p15_pool15Part0066
    gPool5p15_pool15Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0069 : BasePool := (.node gPool5p15_pool15Part0065
    gPool5p15_pool15Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0070 : BasePool := (.leaf ⟨((-3271, -2822, -4930), (170,
    -5735,
    3170), (-5678, 1454, 2935)), 3, 4, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0071 : BasePool := (.leaf ⟨((2935, -1030, 5770), (-5482,
    1801, 3110),
    (-2074, -6218, -55)), 3, 4, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0072 : BasePool := (.node gPool5p15_pool15Part0070
    gPool5p15_pool15Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0073 : BasePool := (.leaf ⟨((-6185, -2170, 70), (602,
    -1511,
    6350),
    (-2086, 5998, 1625)), 3, 4, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0074 : BasePool := (.leaf ⟨((4823, -1214, -4270), (-286,
    -6377, 1490),
    (-4430, -910, -4745)), 3, 4, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0075 : BasePool := (.node gPool5p15_pool15Part0073
    gPool5p15_pool15Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0076 : BasePool := (.node gPool5p15_pool15Part0072
    gPool5p15_pool15Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0077 : BasePool := (.node gPool5p15_pool15Part0069
    gPool5p15_pool15Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0078 : BasePool := (.leaf ⟨((-1769, -5458, -3170),
    (2350, -3625, 4930), (-5858, 194, 2935)), 3, 4, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0079 : BasePool := (.leaf ⟨((6295, -1510, 1030), (-778,
    1129, 6410), (-1654, -6278, 905)), 3, 4, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0080 : BasePool := (.node gPool5p15_pool15Part0078
    gPool5p15_pool15Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0081 : BasePool := (.leaf ⟨((5255, 2710, -2830), (502,
    -5161, -4010), (-3886, 2998, -4345)), 3, 4, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0082 : BasePool := (.leaf ⟨((-5255, 3590, 1570), (-1958,
    -4681, 4150), (3394, 2858, 4825)), 3, 4, 20, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0083 : BasePool := (.node gPool5p15_pool15Part0081
    gPool5p15_pool15Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0084 : BasePool := (.node gPool5p15_pool15Part0080
    gPool5p15_pool15Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0085 : BasePool := (.leaf ⟨((-6503, 554, 610),
    (-746, -1897, -6230), (-350, -6250, 1945)), 3, 4, 20, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0086 : BasePool := (.leaf ⟨((-2105, -6190, -470),
    (-2290, 313, 6134), (-5770, 2134, -2263)), 3, 5, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0087 : BasePool := (.node gPool5p15_pool15Part0085
    gPool5p15_pool15Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0088 : BasePool := (.leaf ⟨((3815, 2314, 4802),
    (2570, 4375, -4150), (-4670, 4298, 1639)), 3, 5, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0089 : BasePool := (.leaf ⟨((-2345, -370, -6110), (3010,
    -5767, -806), (-5330, -3094, 2233)), 3, 5, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0090 : BasePool := (.node gPool5p15_pool15Part0088
    gPool5p15_pool15Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0091 : BasePool := (.node gPool5p15_pool15Part0087
    gPool5p15_pool15Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0092 : BasePool := (.node gPool5p15_pool15Part0084
    gPool5p15_pool15Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0093 : BasePool := (.node gPool5p15_pool15Part0077
    gPool5p15_pool15Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0094 : BasePool := (.leaf ⟨((3095, 4870, 3110), (310,
    3383,
    -5606), (-5770, 2794, 1367)), 3, 5, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0095 : BasePool := (.leaf ⟨((5495,
    -1190, -3370), (2710, 5417, 2506), (2330, -3494, 5033)), 3, 5, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0096 : BasePool := (.node gPool5p15_pool15Part0094
    gPool5p15_pool15Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0097 : BasePool := (.leaf ⟨((5095, -226, -4118), (-530,
    6455, -1010), (4090, 1118, 4999)), 3, 5, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0098 : BasePool := (.leaf ⟨((4535,
    3682, -2974), (-4670, 4151, -1982), (770, 3490, 5495)), 3, 5, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0099 : BasePool := (.node gPool5p15_pool15Part0097
    gPool5p15_pool15Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0100 : BasePool := (.node gPool5p15_pool15Part0096
    gPool5p15_pool15Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0101 : BasePool := (.leaf ⟨((-5945, -250, -2750), (-1850,
    5207, 3526), (2050, 3974, -4793)), 3, 5, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0102 : BasePool := (.leaf ⟨((-4985, -3514, -2402), (1030,
    -4585, 4570), (-4130, 3098, 4039)), 3, 5, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0103 : BasePool := (.node gPool5p15_pool15Part0101
    gPool5p15_pool15Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0104 : BasePool := (.leaf ⟨((-4055, 50, -5150), (-1490,
    6263, 1234), (4930, 1934, -3863)), 3, 5, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0105 : BasePool := (.leaf ⟨((-5705, -3214, -302), (-2030,
    3095, 5410), (-2510, 4802, -3689)), 3, 5, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0106 : BasePool := (.node gPool5p15_pool15Part0104
    gPool5p15_pool15Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0107 : BasePool := (.node gPool5p15_pool15Part0103
    gPool5p15_pool15Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0108 : BasePool := (.node gPool5p15_pool15Part0100
    gPool5p15_pool15Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0109 : BasePool := (.leaf ⟨((-5705, 3170, 610), (2510,
    3577,
    4886), (2030, 4486, -4327)), 3, 5, 16,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0110 : BasePool := (.leaf ⟨((-5255, 1958, 3394), (3590,
    4681, 2858), (-1570, 4150, -4825)), 3, 5, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0111 : BasePool := (.node gPool5p15_pool15Part0109
    gPool5p15_pool15Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0112 : BasePool := (.leaf ⟨((2695, -1138, 5866), (1310,
    6391, 638), (-5830, 910, 2855)), 3, 5, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0113 : BasePool := (.leaf ⟨((5705, -2030, 2510), (610,
    -4327, -4886), (3170, 4486, -3577)), 3, 5, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0114 : BasePool := (.node gPool5p15_pool15Part0112
    gPool5p15_pool15Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0115 : BasePool := (.node gPool5p15_pool15Part0111
    gPool5p15_pool15Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0116 : BasePool := (.leaf ⟨((3065, 3886, 4298), (4670,
    -4535, 770), (3430, 2702, -4889)), 3, 5, 18,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0117 : BasePool := (.leaf ⟨((5575, -2338, -2534), (-350,
    4409, -4838), (3430, 4250, 3625)), 3, 5, 20, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0118 : BasePool := (.node gPool5p15_pool15Part0116
    gPool5p15_pool15Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0119 : BasePool := (.leaf ⟨((-6055, -2198, 1214), (1910,
    -6089, -1498), (1630, -1030, 6265)), 3, 6, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0120 : BasePool := (.leaf ⟨((6215, 1594, -1342), (-1370,
    -55, -6410), (-1570, 6358, 281)), 3, 6, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0121 : BasePool := (.node gPool5p15_pool15Part0119
    gPool5p15_pool15Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0122 : BasePool := (.node gPool5p15_pool15Part0118
    gPool5p15_pool15Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0123 : BasePool := (.node gPool5p15_pool15Part0115
    gPool5p15_pool15Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0124 : BasePool := (.node gPool5p15_pool15Part0108
    gPool5p15_pool15Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0125 : BasePool := (.node gPool5p15_pool15Part0093
    gPool5p15_pool15Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0126 : BasePool := (.node gPool5p15_pool15Part0062
    gPool5p15_pool15Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0127 : BasePool := (.leaf ⟨((-3305, -5350, -1850),
    (-4730,
    1433, 4306),
    (-3110, 3506, -4583)), 3, 6, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0128 : BasePool := (.leaf ⟨((-3305, 278, -5654), (4310,
    -4121, -2722),
    (-3670, -5090, 1895)), 3, 6, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0129 : BasePool := (.node gPool5p15_pool15Part0127
    gPool5p15_pool15Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0130 : BasePool := (.leaf ⟨((1945, -3250, 5350), (-4030,
    -4937,
    -1534), (4790, -2834, -3463)), 3, 6, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0131 : BasePool := (.leaf ⟨((-3305, -4150, 3850), (4970,
    7,
    4274),
    (-2710, 5074, 3143)), 3, 6, 19, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0132 : BasePool := (.node gPool5p15_pool15Part0130
    gPool5p15_pool15Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0133 : BasePool := (.node gPool5p15_pool15Part0129
    gPool5p15_pool15Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0134 : BasePool := (.leaf ⟨((3065, -1934, 5462), (5630,
    2455, -2290), (-1370, 5762, 2809)), 3, 6, 20, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0135 : BasePool := (.leaf ⟨((5047, -4054, -1030), (-4154,
    -5047, -490), (-490, 1030, -6455)), 4, 1, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0136 : BasePool := (.node gPool5p15_pool15Part0134
    gPool5p15_pool15Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0137 : BasePool := (.leaf ⟨((-4745, 1490, -4270),
    (3998, -1511, -4970), (-2114, -6202, 185)), 4, 1, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0138 : BasePool := (.leaf ⟨((-1639, 2098, -5990),
    (6190, 1895, -1030), (1402, -5914, -2455)), 4, 1, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0139 : BasePool := (.node gPool5p15_pool15Part0137
    gPool5p15_pool15Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0140 : BasePool := (.node gPool5p15_pool15Part0136
    gPool5p15_pool15Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0141 : BasePool := (.node gPool5p15_pool15Part0133
    gPool5p15_pool15Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0142 : BasePool := (.leaf ⟨((1961, 898, 6190), (3890,
    -5255,
    -470), (4898, 3814, -2105)), 4, 1, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0143 : BasePool := (.leaf ⟨((6025,
    -2350, 1070), (-862, -4391, -4790), (2434, 4262, -4345)), 4, 1, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0144 : BasePool := (.node gPool5p15_pool15Part0142
    gPool5p15_pool15Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0145 : BasePool := (.leaf ⟨((-5689, 898, 3130), (-3250,
    -1175, -5570), (-202, -6386, 1465)), 4, 1, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0146 : BasePool := (.leaf ⟨((5545, 3410, 770), (-3058,
    5431,
    -2030), (-1694, 1358, 6185)), 4, 1, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0147 : BasePool := (.node gPool5p15_pool15Part0145
    gPool5p15_pool15Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0148 : BasePool := (.node gPool5p15_pool15Part0144
    gPool5p15_pool15Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0149 : BasePool := (.leaf ⟨((-503, -3754, -5350), (3946,
    4103, -3250), (5210, -3470, 1945)), 4, 1, 12,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0150 : BasePool := (.leaf ⟨((1511, 5998, 2170), (6350,
    -1625, 70), (602, 2086, -6185)), 4, 1, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0151 : BasePool := (.node gPool5p15_pool15Part0149
    gPool5p15_pool15Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0152 : BasePool := (.leaf ⟨((-4601, 2582, 3890), (1510,
    -4345, 4670), (4418, 4174, 2455)), 4, 1, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0153 : BasePool := (.leaf ⟨((-6407, 674, -1210), (926,
    6343,
    -1370), (1030, -1510, -6295)), 4, 1, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0154 : BasePool := (.node gPool5p15_pool15Part0152
    gPool5p15_pool15Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0155 : BasePool := (.node gPool5p15_pool15Part0151
    gPool5p15_pool15Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0156 : BasePool := (.node gPool5p15_pool15Part0148
    gPool5p15_pool15Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0157 : BasePool := (.node gPool5p15_pool15Part0141
    gPool5p15_pool15Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0158 : BasePool := (.leaf ⟨((4873, 4214, -1210), (1414,
    -3223, -5530), (-4150, 3850,
    -3305)), 4, 1, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0159 : BasePool := (.leaf ⟨((-697, -6146, 2170), (-4046,
    -1303, -4990), (5110, -1870,
    -3655)), 4, 1, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0160 : BasePool := (.node gPool5p15_pool15Part0158
    gPool5p15_pool15Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0161 : BasePool := (.leaf ⟨((-601, -6518, -350), (-1190,
    455, -6430), (6418,
    -526, -1225)), 4, 1, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0162 : BasePool := (.leaf ⟨((-5815, 2830, -1070), (-706,
    985, 6442), (2942, 5830,
    -569)), 4, 2, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0163 : BasePool := (.node gPool5p15_pool15Part0161
    gPool5p15_pool15Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0164 : BasePool := (.node gPool5p15_pool15Part0160
    gPool5p15_pool15Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0165 : BasePool := (.leaf ⟨((-6265, 1870, -470), (-686,
    -3655, -5398),
    (-1802, -5110, 3689)), 4, 2, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0166 : BasePool := (.leaf ⟨((4471, -3190, 3578), (-778,
    4345, 4846), (-4730,
    -3730, 2585)), 4, 2, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0167 : BasePool := (.node gPool5p15_pool15Part0165
    gPool5p15_pool15Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0168 : BasePool := (.leaf ⟨((5417, -1850, -3194), (-3670,
    -3305, -4310),
    (-394, 5350, -3767)), 4, 2, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0169 : BasePool := (.leaf ⟨((6169, -2050, 842), (-1742,
    -6025, -1906), (1370,
    1570, -6215)), 4, 2, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0170 : BasePool := (.node gPool5p15_pool15Part0168
    gPool5p15_pool15Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0171 : BasePool := (.node gPool5p15_pool15Part0167
    gPool5p15_pool15Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0172 : BasePool := (.node gPool5p15_pool15Part0164
    gPool5p15_pool15Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0173 : BasePool := (.leaf ⟨((5945, -530, 2710), (-734,
    -6505, 338), (2662, -610, -5959)), 4, 2, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0174 : BasePool := (.leaf ⟨((-2087, 770, -6166), (2050,
    -6055,
    -1450), (-5866, -2390, 1687)), 4, 2, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0175 : BasePool := (.node gPool5p15_pool15Part0173
    gPool5p15_pool15Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0176 : BasePool := (.leaf ⟨((-4055, -3130, -4090), (1766,
    -5735, 2638), (-4838, 530, 4391)), 4, 2, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0177 : BasePool := (.leaf ⟨((-503, -5350, -3754), (5210,
    1945,
    -3470), (3946, -3250, 4103)), 4, 2, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0178 : BasePool := (.node gPool5p15_pool15Part0176
    gPool5p15_pool15Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0179 : BasePool := (.node gPool5p15_pool15Part0175
    gPool5p15_pool15Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0180 : BasePool := (.leaf ⟨((-1655, -4270, -4690),
    (-2786, -3865, 4502), (-5698, 3130, -839)), 4, 2, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0181 : BasePool := (.leaf ⟨((3415, 530, 5570), (-2434,
    -5735, 2038), (5038, -3130, -2791)), 4, 2, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0182 : BasePool := (.node gPool5p15_pool15Part0180
    gPool5p15_pool15Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0183 : BasePool := (.leaf ⟨((-5753, 3110, 446), (3050,
    5305, 2350), (754, 2270, -6103)), 4, 2, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0184 : BasePool := (.leaf ⟨((5159, -2390, 3262), (-1562,
    -6055,
    -1966), (3730, 770, -5335)), 4, 2, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0185 : BasePool := (.node gPool5p15_pool15Part0183
    gPool5p15_pool15Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0186 : BasePool := (.node gPool5p15_pool15Part0182
    gPool5p15_pool15Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0187 : BasePool := (.node gPool5p15_pool15Part0179
    gPool5p15_pool15Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0188 : BasePool := (.node gPool5p15_pool15Part0172
    gPool5p15_pool15Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0189 : BasePool := (.node gPool5p15_pool15Part0157
    gPool5p15_pool15Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0190 : BasePool := (.leaf ⟨((-4249, -1730, -4682), (3682,
    3065, -4474), (3370, -5530, -1015)), 4, 2, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0191 : BasePool := (.leaf ⟨((-3113, -5230, -2434), (3250,
    695, -5650), (4766, -3890, 2263)), 4, 2, 19, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0192 : BasePool := (.node gPool5p15_pool15Part0190
    gPool5p15_pool15Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0193 : BasePool := (.leaf ⟨((4135, 4730, -1870), (4906,
    -4345, -142), (-1342, -1310, -6281)), 4, 2, 19, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0194 : BasePool := (.leaf ⟨((6361, -1030, 1202), (-202,
    -5465, -3614), (1570, 3470, -5335)), 4, 3, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0195 : BasePool := (.node gPool5p15_pool15Part0193
    gPool5p15_pool15Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0196 : BasePool := (.node gPool5p15_pool15Part0192
    gPool5p15_pool15Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0197 : BasePool := (.leaf ⟨((3529, 3890, -3922), (-3778,
    5095, 1654), (4030, 1370, 4985)), 4, 3, 1,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0198 : BasePool := (.leaf ⟨((5335, -2170, -3130), (1834,
    6185, -1162), (3338, 70, 5641)), 4, 3, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0199 : BasePool := (.node gPool5p15_pool15Part0197
    gPool5p15_pool15Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0200 : BasePool := (.leaf ⟨((3655, -1570, 5210), (-5294,
    425, 3842), (-1258, -6350, -1031)), 4, 3, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0201 : BasePool := (.leaf ⟨((3337, 4670, -3166), (5090,
    -905, 4030), (2434, -4510, -4087)), 4, 3, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0202 : BasePool := (.node gPool5p15_pool15Part0200
    gPool5p15_pool15Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0203 : BasePool := (.node gPool5p15_pool15Part0199
    gPool5p15_pool15Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0204 : BasePool := (.node gPool5p15_pool15Part0196
    gPool5p15_pool15Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0205 : BasePool := (.leaf ⟨((6263, -1790, -734), (1730,
    6295, -590), (866, 370, 6487)), 4,
    3, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0206 : BasePool := (.leaf ⟨((4583, -1850, 4306), (-3110,
    3305, 4730), (-3506, -5350, 1433)), 4, 3, 9,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0207 : BasePool := (.node gPool5p15_pool15Part0205
    gPool5p15_pool15Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0208 : BasePool := (.leaf ⟨((-4151, -4150, 2918), (1018,
    -4375, -4774), (4970, -2570, 3415)), 4, 3,
    9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0209 : BasePool := (.leaf ⟨((-5881, 1930, 2158), (842,
    5815,
    -2906), (-2770, -2330, -5465)), 4, 3, 12,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0210 : BasePool := (.node gPool5p15_pool15Part0208
    gPool5p15_pool15Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0211 : BasePool := (.node gPool5p15_pool15Part0207
    gPool5p15_pool15Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0212 : BasePool := (.leaf ⟨((4999, -4090, 1118), (4118,
    5095, 226), (-1010, 530, 6455)), 4,
    3, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0213 : BasePool := (.leaf ⟨((6439, 1010, 698), (-1202,
    5945,
    2486), (-250, -2570, 6025)), 4, 3, 14,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0214 : BasePool := (.node gPool5p15_pool15Part0212
    gPool5p15_pool15Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0215 : BasePool := (.leaf ⟨((-4937, -4030, -1534),
    (-3250,
    1945, 5350), (-2834, 4790, -3463)), 4, 3,
    17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0216 : BasePool := (.leaf ⟨((5705, -3170, 610), (-1246,
    -3305, -5522), (2978, 4690, -3479)), 4, 3, 17,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0217 : BasePool := (.node gPool5p15_pool15Part0215
    gPool5p15_pool15Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0218 : BasePool := (.node gPool5p15_pool15Part0214
    gPool5p15_pool15Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0219 : BasePool := (.node gPool5p15_pool15Part0211
    gPool5p15_pool15Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0220 : BasePool := (.node gPool5p15_pool15Part0204
    gPool5p15_pool15Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0221 : BasePool := (.leaf ⟨((-377, 1430, 6386), (3190,
    -5545, 1430), (5714,
    3190, -377)), 4, 3, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0222 : BasePool := (.leaf ⟨((2423, 3886, 4690), (3886,
    -4873, 2030), (4690, 2030,
    -4105)), 4, 4, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0223 : BasePool := (.node gPool5p15_pool15Part0221
    gPool5p15_pool15Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0224 : BasePool := (.leaf ⟨((-2681, -4942, -3370), (5090,
    55, -4130), (3142, -4306,
    3815)), 4, 4, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0225 : BasePool := (.leaf ⟨((4871, -1478, -4130), (-1190,
    5495, -3370), (4222, 3254,
    3815)), 4, 4, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0226 : BasePool := (.node gPool5p15_pool15Part0224
    gPool5p15_pool15Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0227 : BasePool := (.node gPool5p15_pool15Part0223
    gPool5p15_pool15Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0228 : BasePool := (.leaf ⟨((-5495, 3410, 1070), (238,
    -1609, 6350), (3566,
    5362, 1225)), 4, 4, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0229 : BasePool := (.leaf ⟨((-6505, 790, -170), (-58,
    919,
    6490), (806, 6442, -905)),
    4, 4, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0230 : BasePool := (.node gPool5p15_pool15Part0228
    gPool5p15_pool15Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0231 : BasePool := (.leaf ⟨((-6281, -1342, 1310), (-1870,
    4135, -4730), (142, -4906,
    -4345)), 4, 4, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0232 : BasePool := (.leaf ⟨((5591, 2662, -2150), (3190,
    -5545, 1430), (-1238, -2266,
    -6025)), 4, 4, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0233 : BasePool := (.node gPool5p15_pool15Part0231
    gPool5p15_pool15Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0234 : BasePool := (.node gPool5p15_pool15Part0230
    gPool5p15_pool15Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0235 : BasePool := (.node gPool5p15_pool15Part0227
    gPool5p15_pool15Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0236 : BasePool := (.leaf ⟨((-697, -2954, -5810), (-6454,
    -503,
    1030), (-910, 5830, -2855)), 4, 4, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0237 : BasePool := (.leaf ⟨((2695, 2450, 5450), (-4430,
    -3193, 3626),
    (4010, -5174, 343)), 4, 5, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0238 : BasePool := (.node gPool5p15_pool15Part0236
    gPool5p15_pool15Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0239 : BasePool := (.leaf ⟨((-5095, 3934, -1238), (-2030,
    -4105,
    -4690), (-3590, -3262, 4409)), 4, 5, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0240 : BasePool := (.leaf ⟨((-775, 442, -6494), (-4250,
    4919, 842),
    (4930, 4310, -295)), 4, 5, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0241 : BasePool := (.node gPool5p15_pool15Part0239
    gPool5p15_pool15Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0242 : BasePool := (.node gPool5p15_pool15Part0238
    gPool5p15_pool15Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0243 : BasePool := (.leaf ⟨((-3305, -4858, 2906), (-1210,
    -2681, -5858), (5530, -3490, 455)), 4, 5, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0244 : BasePool := (.leaf ⟨((-2585, 146, -6022), (1730,
    6295,
    -590), (5770, -1822, -2521)), 4, 5, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0245 : BasePool := (.node gPool5p15_pool15Part0243
    gPool5p15_pool15Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0246 : BasePool := (.leaf ⟨((-1625, -6298, -814), (-3050,
    1511, -5602), (5570, -1010, -3305)), 4, 5, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0247 : BasePool := (.leaf ⟨((-3655, -5294, 1258), (-1570,
    -425, -6350), (5210, -3842, -1031)), 4, 5, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0248 : BasePool := (.node gPool5p15_pool15Part0246
    gPool5p15_pool15Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0249 : BasePool := (.node gPool5p15_pool15Part0245
    gPool5p15_pool15Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0250 : BasePool := (.node gPool5p15_pool15Part0242
    gPool5p15_pool15Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0251 : BasePool := (.node gPool5p15_pool15Part0235
    gPool5p15_pool15Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0252 : BasePool := (.node gPool5p15_pool15Part0220
    gPool5p15_pool15Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0253 : BasePool := (.node gPool5p15_pool15Part0189
    gPool5p15_pool15Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0254 : BasePool := (.node gPool5p15_pool15Part0126
    gPool5p15_pool15Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0255 : BasePool := (.leaf ⟨((-4745, -3682, -2626), (910,
    2951, -5782), (4430, -4550, -1625)), 4, 5,
    11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0256 : BasePool := (.leaf ⟨((1225, 3578, 5354), (5450,
    -3479, 1078), (3430, 4250, -3625)), 4, 5, 13,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0257 : BasePool := (.node gPool5p15_pool15Part0255
    gPool5p15_pool15Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0258 : BasePool := (.leaf ⟨((5495, -1982, 2974), (3490,
    4151, -3682), (-770, 4670, 4535)), 4, 5, 14,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0259 : BasePool := (.leaf ⟨((-5255, -3394, 1958), (1570,
    -4825, -4150), (3590, -2858, 4681)), 4, 5, 14,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0260 : BasePool := (.node gPool5p15_pool15Part0258
    gPool5p15_pool15Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0261 : BasePool := (.node gPool5p15_pool15Part0257
    gPool5p15_pool15Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0262 : BasePool := (.leaf ⟨((1655, 4690, 4270), (4270,
    -4087, 2834), (4690, 2066, -4087)),
    4, 5, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0263 : BasePool := (.leaf ⟨((5255, 1570, -3590), (-2830,
    -2633, -5294), (-2710, 5794, -1433)), 4,
    5, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0264 : BasePool := (.node gPool5p15_pool15Part0262
    gPool5p15_pool15Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0265 : BasePool := (.leaf ⟨((-5945, -250, 2750), (-1450,
    -5273, -3614), (2350, -3886, 4727)),
    4, 5, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0266 : BasePool := (.leaf ⟨((3575, 5494, 58), (4570,
    -2935,
    -3670), (-3050, 2042, -5431)), 4, 6,
    1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0267 : BasePool := (.node gPool5p15_pool15Part0265
    gPool5p15_pool15Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0268 : BasePool := (.node gPool5p15_pool15Part0264
    gPool5p15_pool15Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0269 : BasePool := (.node gPool5p15_pool15Part0261
    gPool5p15_pool15Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0270 : BasePool := (.leaf ⟨((-5945, 1850, -2050), (250,
    5207, 3974), (2750, 3526,
    -4793)), 4, 6, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0271 : BasePool := (.leaf ⟨((-6505, -734, -338), (-530,
    5945, -2710), (610, -2662, -5959)),
    4, 6, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0272 : BasePool := (.node gPool5p15_pool15Part0270
    gPool5p15_pool15Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0273 : BasePool := (.leaf ⟨((2455, 4670, 3890), (-5410,
    -233, 3694), (2770, -4594, 3767)),
    4, 6, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0274 : BasePool := (.leaf ⟨((1895, 6274, 118), (-5570,
    1625,
    3050), (2890, -982, 5801)), 4, 6, 9,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0275 : BasePool := (.node gPool5p15_pool15Part0273
    gPool5p15_pool15Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0276 : BasePool := (.node gPool5p15_pool15Part0272
    gPool5p15_pool15Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0277 : BasePool := (.leaf ⟨((-3305, -5602, -814), (1010,
    -1511, 6298), (-5570, 3050, 1625)),
    4, 6, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0278 : BasePool := (.leaf ⟨((-5815, -2942, 706), (-1070,
    569, -6442), (2830, -5830, -985)), 4, 6,
    12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0279 : BasePool := (.node gPool5p15_pool15Part0277
    gPool5p15_pool15Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0280 : BasePool := (.leaf ⟨((-215, -4906, -4342), (1030,
    4265, -4870), (6470, -842, 631)), 4, 6,
    13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0281 : BasePool := (.leaf ⟨((5465, -2906, 2158), (-2330,
    -5815, -1930), (2770, 842, -5881)), 4, 6, 14,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0282 : BasePool := (.node gPool5p15_pool15Part0280
    gPool5p15_pool15Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0283 : BasePool := (.node gPool5p15_pool15Part0279
    gPool5p15_pool15Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0284 : BasePool := (.node gPool5p15_pool15Part0276
    gPool5p15_pool15Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0285 : BasePool := (.node gPool5p15_pool15Part0269
    gPool5p15_pool15Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0286 : BasePool := (.leaf ⟨((-905, -6490, 170), (-1030,
    313,
    6466), (-6410,
    866, -1063)), 4, 6, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0287 : BasePool := (.leaf ⟨((-3305, -5650, 350), (-3170,
    2183, 5306), (-4690, 2506,
    -3833)), 4, 6, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0288 : BasePool := (.node gPool5p15_pool15Part0286
    gPool5p15_pool15Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0289 : BasePool := (.leaf ⟨((-5495, -3490, 770), (3410,
    -4697, 3046), (-1070,
    2954, 5753)), 4, 6, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0290 : BasePool := (.leaf ⟨((3933, 0, -5244), (0, -6555,
    0),
    (-5244, 0, -3933)), 0,
    3, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0291 : BasePool := (.node gPool5p15_pool15Part0289
    gPool5p15_pool15Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0292 : BasePool := (.node gPool5p15_pool15Part0288
    gPool5p15_pool15Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0293 : BasePool := (.leaf ⟨((5175, 3450, 2070), (2070,
    -5175, 3450), (3450, -2070,
    -5175)), 0, 0, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0294 : BasePool := (.leaf ⟨((-4807, -874, -4370), (-4370,
    2185, 4370), (874, 6118,
    -2185)), 2, 4, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0295 : BasePool := (.node gPool5p15_pool15Part0293
    gPool5p15_pool15Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0296 : BasePool := (.leaf ⟨((-4807, -874, 4370), (-4370,
    2185, -4370), (-874,
    -6118, -2185)), 1, 4, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0297 : BasePool := (.leaf ⟨((2875, 3680, 4600), (3680,
    2875,
    -4600), (-4600, 4600,
    -805)), 3, 0, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0298 : BasePool := (.node gPool5p15_pool15Part0296
    gPool5p15_pool15Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0299 : BasePool := (.node gPool5p15_pool15Part0295
    gPool5p15_pool15Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0300 : BasePool := (.node gPool5p15_pool15Part0292
    gPool5p15_pool15Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0301 : BasePool := (.leaf ⟨((5635, -920, 3220), (-920,
    5635,
    3220),
    (-3220, -3220, 4715)), 1, 0, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0302 : BasePool := (.leaf ⟨((-5405, 460, 3680), (3220,
    -2645, 5060), (1840,
    5980, 1955)), 2, 0, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0303 : BasePool := (.node gPool5p15_pool15Part0301
    gPool5p15_pool15Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0304 : BasePool := (.leaf ⟨((2645, -460, 5980), (-3220,
    5405, 1840), (-5060,
    -3680, 1955)), 2, 0, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0305 : BasePool := (.leaf ⟨((1449, 3450, 5382), (1518,
    5175,
    -3726), (-6210, 2070,
    345)), 0, 2, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0306 : BasePool := (.node gPool5p15_pool15Part0304
    gPool5p15_pool15Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0307 : BasePool := (.node gPool5p15_pool15Part0303
    gPool5p15_pool15Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0308 : BasePool := (.leaf ⟨((5405, 1840, 3220), (3680,
    -1955, -5060), (-460,
    5980, -2645)), 4, 0, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0309 : BasePool := (.leaf ⟨((4761, -4002, 2070), (3450,
    5175, 2070), (-2898, -414,
    5865)), 0, 1, 19, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0310 : BasePool := (.node gPool5p15_pool15Part0308
    gPool5p15_pool15Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0311 : BasePool := (.leaf ⟨((3705, 5130, 1710), (-5130,
    2679, 3078), (1710, -3078,
    5529)), 0, 6, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0312 : BasePool := (.leaf ⟨((-5405, -3220, -1840), (460,
    2645, -5980), (3680, -5060,
    -1955)), 4, 0, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0313 : BasePool := (.node gPool5p15_pool15Part0311
    gPool5p15_pool15Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0314 : BasePool := (.node gPool5p15_pool15Part0310
    gPool5p15_pool15Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0315 : BasePool := (.node gPool5p15_pool15Part0307
    gPool5p15_pool15Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0316 : BasePool := (.node gPool5p15_pool15Part0300
    gPool5p15_pool15Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0317 : BasePool := (.node gPool5p15_pool15Part0285
    gPool5p15_pool15Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0318 : BasePool := (.leaf ⟨((3705, -3078, -4446),
    (-5130, -3705, -1710), (-1710, 4446, -4503)), 0, 6, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0319 : BasePool := (.leaf ⟨((3515, 1520, 5320),
    (-1520, -5795, 2660), (5320, -2660, -2755)), 2, 0, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0320 : BasePool := (.node gPool5p15_pool15Part0318
    gPool5p15_pool15Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0321 : BasePool := (.leaf ⟨((6365, 1520, 380),
    (-1520, 5605, 3040), (380, -3040, 5795)), 1, 0, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0322 : BasePool := (.leaf ⟨((-5795, -2660, -1520), (2660,
    -2755, -5320), (1520, -5320, 3515)), 1, 0, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0323 : BasePool := (.node gPool5p15_pool15Part0321
    gPool5p15_pool15Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0324 : BasePool := (.node gPool5p15_pool15Part0320
    gPool5p15_pool15Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0325 : BasePool := (.leaf ⟨((3705, -1710,
    5130), (1710, -5529, -3078), (5130, 3078, -2679)), 0, 6, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0326 : BasePool := (.leaf ⟨((-6327, 114, 1710),
    (-1710, -855, -6270), (114, -6498, 855)), 0, 1, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0327 : BasePool := (.node gPool5p15_pool15Part0325
    gPool5p15_pool15Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0328 : BasePool := (.leaf ⟨((3705, 3078, -4446),
    (5130, -3705, 1710), (-1710, -4446, -4503)), 0, 5, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0329 : BasePool := (.leaf ⟨((-5795, 1520, 2660),
    (-1520, 3515, -5320), (-2660, -5320, -2755)), 4, 0, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0330 : BasePool := (.node gPool5p15_pool15Part0328
    gPool5p15_pool15Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0331 : BasePool := (.node gPool5p15_pool15Part0327
    gPool5p15_pool15Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0332 : BasePool := (.node gPool5p15_pool15Part0324
    gPool5p15_pool15Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0333 : BasePool := (.leaf ⟨((855, 6498, 114), (-6270,
    855,
    -1710), (-1710, 114, 6327)), 0, 5, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0334 : BasePool := (.leaf ⟨((3325,
    -3800, 4180), (-5320, -475, 3800), (-1900, -5320, -3325)), 1, 0, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0335 : BasePool := (.node gPool5p15_pool15Part0333
    gPool5p15_pool15Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0336 : BasePool := (.leaf ⟨((-5529, 3078, 1710), (-3078,
    -2679, -5130), (-1710, -5130, 3705)), 0, 1, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0337 : BasePool := (.leaf ⟨((4503, 4446, -1710), (-1710,
    3705, 5130), (4446, -3078, 3705)), 0, 4, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0338 : BasePool := (.node gPool5p15_pool15Part0336
    gPool5p15_pool15Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0339 : BasePool := (.node gPool5p15_pool15Part0335
    gPool5p15_pool15Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0340 : BasePool := (.leaf ⟨((3325, 4180, 3800), (-1900,
    -3325, 5320), (5320, -3800, -475)), 2, 0, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0341 : BasePool := (.leaf ⟨((-3705, -1710, 5130), (4446,
    -4503, 1710), (3078, 4446, 3705)), 0, 4, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0342 : BasePool := (.node gPool5p15_pool15Part0340
    gPool5p15_pool15Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0343 : BasePool := (.leaf ⟨((2679, 3078, -5130), (-3078,
    5529, 1710), (5130, 1710, 3705)), 0, 4, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0344 : BasePool := (.leaf ⟨((-4163, -184, -5060), (4600,
    -2875, -3680), (-2116, -5888, 1955)), 3, 1, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0345 : BasePool := (.node gPool5p15_pool15Part0343
    gPool5p15_pool15Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0346 : BasePool := (.node gPool5p15_pool15Part0342
    gPool5p15_pool15Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0347 : BasePool := (.node gPool5p15_pool15Part0339
    gPool5p15_pool15Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0348 : BasePool := (.node gPool5p15_pool15Part0332
    gPool5p15_pool15Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0349 : BasePool := (.leaf ⟨((-3611, -1840, 5152), (1840,
    5405, 3220), (-5152, 3220, -2461)),
    3, 2, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0350 : BasePool := (.leaf ⟨((-5635, -1196, -3128),
    (-3220,
    253, 5704), (-920, 6440, -805)), 4, 5,
    17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0351 : BasePool := (.node gPool5p15_pool15Part0349
    gPool5p15_pool15Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0352 : BasePool := (.leaf ⟨((-4761, 2898, -3450), (2070,
    5865, 2070), (4002, 414, -5175)), 0, 4,
    5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0353 : BasePool := (.leaf ⟨((-299, 5980, 2668), (-460,
    2645,
    -5980), (-6532, -460, 299)), 1, 2, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0354 : BasePool := (.node gPool5p15_pool15Part0352
    gPool5p15_pool15Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0355 : BasePool := (.node gPool5p15_pool15Part0351
    gPool5p15_pool15Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0356 : BasePool := (.leaf ⟨((5635, -920, -3220), (3128,
    -805, 5704), (-1196, -6440, -253)), 2, 2,
    1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0357 : BasePool := (.leaf ⟨((5957, -1840, -2024), (-2576,
    -5405, -2668), (-920, 3220, -5635)), 2, 2, 6,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0358 : BasePool := (.node gPool5p15_pool15Part0356
    gPool5p15_pool15Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0359 : BasePool := (.leaf ⟨((805, 6440, 920), (4600,
    -1219,
    4508), (4600, 92, -4669)), 4, 5, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0360 : BasePool := (.leaf ⟨((345, -6210, -2070), (5382,
    1449, -3450), (3726, -1518, 5175)), 0, 4, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0361 : BasePool := (.node gPool5p15_pool15Part0359
    gPool5p15_pool15Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0362 : BasePool := (.node gPool5p15_pool15Part0358
    gPool5p15_pool15Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0363 : BasePool := (.node gPool5p15_pool15Part0355
    gPool5p15_pool15Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0364 : BasePool := (.leaf ⟨((4515, 1980, -4320), (-3780,
    -2115, -4920), (-2880, 5880,
    -315)), 0, 0, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0365 : BasePool := (.leaf ⟨((6165, 1020, -1980), (-2220,
    3285, -5220), (180, 5580, 3435)),
    0, 0, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0366 : BasePool := (.node gPool5p15_pool15Part0364
    gPool5p15_pool15Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0367 : BasePool := (.leaf ⟨((2147, -3040, 5396), (-1520,
    -5795, -2660), (6004, -380,
    -2603)), 1, 2, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0368 : BasePool := (.leaf ⟨((-3325, -1064, -5548),
    (-5320,
    2755, 2660), (1900, 5852,
    -2261)), 3, 6, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0369 : BasePool := (.node gPool5p15_pool15Part0367
    gPool5p15_pool15Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0370 : BasePool := (.node gPool5p15_pool15Part0366
    gPool5p15_pool15Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0371 : BasePool := (.leaf ⟨((-5445, -2520, -2640),
    (-3240,
    1155, 5580),
    (-1680, 5940, -2205)), 0, 0, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0372 : BasePool := (.leaf ⟨((3971, -1672, 4940), (3800,
    -3325, -4180),
    (3572, 5396, -1045)), 1, 1, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0373 : BasePool := (.node gPool5p15_pool15Part0371
    gPool5p15_pool15Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0374 : BasePool := (.leaf ⟨((931, 6308, -1520), (-6460,
    1045, 380),
    (608, 1444, 6365)), 3, 1, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0375 : BasePool := (.leaf ⟨((-5795, -2128, -2204), (3040,
    -4579, -3572), (-380,
    -4180, 5035)), 3, 5, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0376 : BasePool := (.node gPool5p15_pool15Part0374
    gPool5p15_pool15Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0377 : BasePool := (.node gPool5p15_pool15Part0373
    gPool5p15_pool15Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0378 : BasePool := (.node gPool5p15_pool15Part0370
    gPool5p15_pool15Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0379 : BasePool := (.node gPool5p15_pool15Part0363
    gPool5p15_pool15Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0380 : BasePool := (.node gPool5p15_pool15Part0348
    gPool5p15_pool15Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0381 : BasePool := (.node gPool5p15_pool15Part0317
    gPool5p15_pool15Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0382 : BasePool := (.leaf ⟨((4579,
    3572, -3040), (-4180, 5035, -380), (2128, 2204, 5795)), 4, 1, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0383 : BasePool := (.leaf ⟨((5085, -3780,
    1680), (-3780, -3165, 4320), (-1680, -4320, -4635)), 0, 0, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0384 : BasePool := (.node gPool5p15_pool15Part0382
    gPool5p15_pool15Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0385 : BasePool := (.leaf ⟨((4669,
    4600, 92), (920, -805, -6440), (-4508, 4600, -1219)), 2, 2, 19, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0386 : BasePool := (.leaf ⟨((2755, 2660,
    5320), (-2660, -4693, 3724), (5320, -3724, -893)), 3, 6, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0387 : BasePool := (.node gPool5p15_pool15Part0385
    gPool5p15_pool15Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0388 : BasePool := (.node gPool5p15_pool15Part0384
    gPool5p15_pool15Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0389 : BasePool := (.leaf ⟨((5035, 3572, 2204), (4180,
    -4579, -2128), (380, 3040, -5795)), 4, 6, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0390 : BasePool := (.leaf ⟨((3645,
    1080, -5340), (-3240, 5595, -1080), (4380, 3240, 3645)), 0, 0, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0391 : BasePool := (.node gPool5p15_pool15Part0389
    gPool5p15_pool15Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0392 : BasePool := (.leaf ⟨((4395,
    3060, 3780), (3780, -5355, -60), (3060, 2220, -5355)), 0, 0, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0393 : BasePool := (.leaf ⟨((4395, 180,
    4860), (4860, -405, -4380), (180, 6540, -405)), 0, 0, 19, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0394 : BasePool := (.node gPool5p15_pool15Part0392
    gPool5p15_pool15Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0395 : BasePool := (.node gPool5p15_pool15Part0391
    gPool5p15_pool15Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0396 : BasePool := (.node gPool5p15_pool15Part0388
    gPool5p15_pool15Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0397 : BasePool := (.leaf ⟨((-3515, 5320, -1520), (-1976,
    475, 6232), (5168, 3800, 1349)), 1, 2, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0398 : BasePool := (.leaf ⟨((5795,
    1520, 2660), (1216, -6365, 988), (2812, -380, -5909)), 1, 2, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0399 : BasePool := (.node gPool5p15_pool15Part0397
    gPool5p15_pool15Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0400 : BasePool := (.leaf ⟨((5339,
    -3800, 152), (152, 475, 6536), (-3800, -5320, 475)), 3, 2, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0401 : BasePool := (.leaf ⟨((-3515, 1520,
    -5320), (5168, -1349, -3800), (-1976, -6232, -475)), 4, 4, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0402 : BasePool := (.node gPool5p15_pool15Part0400
    gPool5p15_pool15Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0403 : BasePool := (.node gPool5p15_pool15Part0399
    gPool5p15_pool15Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0404 : BasePool := (.leaf ⟨((-4541, -2812, 3800), (380,
    5035, 4180), (-4712, 3116, -3325)), 4, 4, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0405 : BasePool := (.leaf ⟨((-5355, 60, -3780), (-2220,
    -5355, 3060), (-3060, 3780, 4395)), 0, 0, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0406 : BasePool := (.node gPool5p15_pool15Part0404
    gPool5p15_pool15Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0407 : BasePool := (.leaf ⟨((-3045, 2880, -5040), (5760,
    2205, -2220), (720, -5460, -3555)), 0, 0, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0408 : BasePool := (.leaf ⟨((5445, 3240, 1680), (-2520,
    1155, 5940), (2640, -5580, 2205)), 0, 0, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0409 : BasePool := (.node gPool5p15_pool15Part0407
    gPool5p15_pool15Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0410 : BasePool := (.node gPool5p15_pool15Part0406
    gPool5p15_pool15Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0411 : BasePool := (.node gPool5p15_pool15Part0403
    gPool5p15_pool15Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0412 : BasePool := (.node gPool5p15_pool15Part0396
    gPool5p15_pool15Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0413 : BasePool := (.leaf ⟨((5475, 180, 3600), (180,
    6525,
    -600), (-3600, 600, 5445)), 0, 0,
    9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0414 : BasePool := (.leaf ⟨((-5605, -3040, -1520), (608,
    -3781, 5320), (-3344, 4408, 3515)), 2, 1, 0,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0415 : BasePool := (.node gPool5p15_pool15Part0413
    gPool5p15_pool15Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0416 : BasePool := (.leaf ⟨((-1349, -1520, -6232), (5168,
    3515, -1976), (3800, -5320, 475)), 2, 2,
    0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0417 : BasePool := (.leaf ⟨((-2261, -2660, -5548), (5852,
    -2755, -1064), (-1900, -5320, 3325)), 2, 2, 0,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0418 : BasePool := (.node gPool5p15_pool15Part0416
    gPool5p15_pool15Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0419 : BasePool := (.node gPool5p15_pool15Part0415
    gPool5p15_pool15Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0420 : BasePool := (.leaf ⟨((5035, 380, 4180), (2204,
    -5795,
    -2128), (3572, 3040, -4579)),
    3, 2, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0421 : BasePool := (.leaf ⟨((5339, -152, -3800), (-3800,
    -475, -5320), (-152, 6536, -475)), 4, 4, 0,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0422 : BasePool := (.node gPool5p15_pool15Part0420
    gPool5p15_pool15Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0423 : BasePool := (.leaf ⟨((5795, 1216, 2812), (1520,
    -6365, -380), (2660, 988, -5909)), 4, 6, 0,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0424 : BasePool := (.leaf ⟨((-5355, -3060, -2220),
    (-3780,
    4395, 3060), (60, 3780, -5355)), 0, 0, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0425 : BasePool := (.node gPool5p15_pool15Part0423
    gPool5p15_pool15Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0426 : BasePool := (.node gPool5p15_pool15Part0422
    gPool5p15_pool15Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0427 : BasePool := (.node gPool5p15_pool15Part0419
    gPool5p15_pool15Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0428 : BasePool := (.leaf ⟨((5595, 1080, 3240), (-3240,
    3645, 4380), (-1080, -5340, 3645)),
    0, 0, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0429 : BasePool := (.leaf ⟨((765, -1080, 6420), (6120,
    -2085, -1080), (2220, 6120, 765)), 0, 0, 16,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0430 : BasePool := (.node gPool5p15_pool15Part0428
    gPool5p15_pool15Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0431 : BasePool := (.leaf ⟨((1755, -4920, 3960), (-1560,
    3645, 5220), (-6120, -2340, -195)), 0, 0,
    19, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0432 : BasePool := (.leaf ⟨((-3165, 3780, -4320), (-3780,
    -5085, -1680), (-4320, 1680, 4635)), 0, 0, 20,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0433 : BasePool := (.node gPool5p15_pool15Part0431
    gPool5p15_pool15Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0434 : BasePool := (.node gPool5p15_pool15Part0430
    gPool5p15_pool15Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0435 : BasePool := (.leaf ⟨((3325, -1900, -5320), (-5548,
    -2261, -2660), (-1064, 5852,
    -2755)), 4, 4, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0436 : BasePool := (.leaf ⟨((-5735, -3170, -170), (3130,
    -5705, 790), (-530, 610, 6505)),
    1, 0, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0437 : BasePool := (.node gPool5p15_pool15Part0435
    gPool5p15_pool15Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0438 : BasePool := (.leaf ⟨((-3815, -4670, 2570), (1030,
    2455, 5990), (-5230, 3890, -695)),
    2, 0, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0439 : BasePool := (.leaf ⟨((-3305, -1210, -5530), (-590,
    -6295, 1730), (-5630, 1370, 3065)), 4, 0,
    6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0440 : BasePool := (.node gPool5p15_pool15Part0438
    gPool5p15_pool15Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0441 : BasePool := (.node gPool5p15_pool15Part0437
    gPool5p15_pool15Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0442 : BasePool := (.node gPool5p15_pool15Part0434
    gPool5p15_pool15Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0443 : BasePool := (.node gPool5p15_pool15Part0427
    gPool5p15_pool15Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0444 : BasePool := (.node gPool5p15_pool15Part0412
    gPool5p15_pool15Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0445 : BasePool := (.leaf ⟨((3515, 5320, -1520), (-4408,
    3781,
    3040), (3344, -608, 5605)), 4, 1, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0446 : BasePool := (.leaf ⟨((1015, 6430, -770), (5530,
    -455,
    3490),
    (3370, -1190, -5495)), 1, 0, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0447 : BasePool := (.node gPool5p15_pool15Part0445
    gPool5p15_pool15Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0448 : BasePool := (.leaf ⟨((-3305, 5530, 1210), (5630,
    3065, 1370),
    (590, 1730, -6295)), 1, 0, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0449 : BasePool := (.leaf ⟨((5815, 2830, -1070), (-1930,
    5255, 3410), (2330,
    -2710, 5495)), 1, 0, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0450 : BasePool := (.node gPool5p15_pool15Part0448
    gPool5p15_pool15Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0451 : BasePool := (.node gPool5p15_pool15Part0447
    gPool5p15_pool15Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0452 : BasePool := (.leaf ⟨((-3095, 5770, 310), (2030,
    1415,
    -6070),
    (-5410, -2770, -2455)), 1, 0, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0453 : BasePool := (.leaf ⟨((1625, 6050, -1930), (-70,
    -1975, -6250),
    (-6350, 1570, -425)), 1, 0, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0454 : BasePool := (.node gPool5p15_pool15Part0452
    gPool5p15_pool15Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0455 : BasePool := (.leaf ⟨((-6025, -2350, 1070), (1430,
    -775, 6350),
    (-2150, 6070, 1225)), 1, 0, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0456 : BasePool := (.leaf ⟨((5945, 2750, -250), (250, 55,
    6550), (2750,
    -5950, -55)), 1, 0, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0457 : BasePool := (.node gPool5p15_pool15Part0455
    gPool5p15_pool15Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0458 : BasePool := (.node gPool5p15_pool15Part0454
    gPool5p15_pool15Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0459 : BasePool := (.node gPool5p15_pool15Part0451
    gPool5p15_pool15Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0460 : BasePool := (.leaf ⟨((5945, 1010, 2570), (-2710,
    3305,
    4970), (-530, -5570, 3415)), 1, 0, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0461 : BasePool := (.leaf ⟨((5495, 3410, 1070), (-2710,
    5255, -2830),
    (-2330, 1930, 5815)), 1, 0, 20, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0462 : BasePool := (.node gPool5p15_pool15Part0460
    gPool5p15_pool15Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0463 : BasePool := (.leaf ⟨((1225, 6430, 350), (-5450,
    1225,
    -3430),
    (-3430, 350, 5575)), 2, 0, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0464 : BasePool := (.leaf ⟨((2455, 2290, 5630), (1910,
    -6055, 1630), (5770,
    1030, -2935)), 2, 0, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0465 : BasePool := (.node gPool5p15_pool15Part0463
    gPool5p15_pool15Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0466 : BasePool := (.node gPool5p15_pool15Part0462
    gPool5p15_pool15Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0467 : BasePool := (.leaf ⟨((3655, -4990, 2170), (-5210,
    -2455,
    3130), (-1570, -3470, -5335)), 3, 0, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0468 : BasePool := (.leaf ⟨((2695, 2450, -5450), (-550,
    6055, 2450),
    (5950, -550, 2695)), 3, 0, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0469 : BasePool := (.node gPool5p15_pool15Part0467
    gPool5p15_pool15Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0470 : BasePool := (.leaf ⟨((-6025, 1570, 2050), (-250,
    4825, -4430),
    (-2570, -4150, -4375)), 4, 0, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0471 : BasePool := (.leaf ⟨((5945, 1450, 2350), (2050,
    -6055, -1450),
    (1850, 2050, -5945)), 4, 0, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0472 : BasePool := (.node gPool5p15_pool15Part0470
    gPool5p15_pool15Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0473 : BasePool := (.node gPool5p15_pool15Part0469
    gPool5p15_pool15Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0474 : BasePool := (.node gPool5p15_pool15Part0466
    gPool5p15_pool15Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0475 : BasePool := (.node gPool5p15_pool15Part0459
    gPool5p15_pool15Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0476 : BasePool := (.leaf ⟨((6237, -384,
    -1980), (-720, -6435, -1020), (-1884, 1188, -6165)), 0, 1, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0477 : BasePool := (.leaf ⟨((-5973, 2700, 36),
    (1836, 4125, -4752), (-1980, -4320, -4515)), 0, 2, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0478 : BasePool := (.node gPool5p15_pool15Part0476
    gPool5p15_pool15Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0479 : BasePool := (.leaf ⟨((-3645, 5112,
    -1884), (4920, 2115, -3780), (-2340, -3516, -5013)), 0, 5, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0480 : BasePool := (.leaf ⟨((-3645, -3624,
    4068), (3240, 2493, 5124), (-4380, 4860, 405)), 0, 5, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0481 : BasePool := (.node gPool5p15_pool15Part0479
    gPool5p15_pool15Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0482 : BasePool := (.node gPool5p15_pool15Part0478
    gPool5p15_pool15Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0483 : BasePool := (.leaf ⟨((-4395,
    3060, -3780), (-180, 4989, 4248), (4860, 2952, -3261)), 0, 6, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0484 : BasePool := (.leaf ⟨((-4635, -3936,
    2448), (-4320, 4923, -264), (-1680, -1800, -6075)), 0, 6, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0485 : BasePool := (.node gPool5p15_pool15Part0483
    gPool5p15_pool15Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0486 : BasePool := (.leaf ⟨((-3285,
    -5076, -2532), (-2220, 3843, -4824), (5220, -1560, -3645)), 0, 6, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0487 : BasePool := (.leaf ⟨((-3555,
    -2700, -4800), (-2700, -4125, 4320), (-4800, 4320, 1125)), 0, 0, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0488 : BasePool := (.node gPool5p15_pool15Part0486
    gPool5p15_pool15Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0489 : BasePool := (.node gPool5p15_pool15Part0485
    gPool5p15_pool15Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0490 : BasePool := (.node gPool5p15_pool15Part0482
    gPool5p15_pool15Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0491 : BasePool := (.leaf ⟨((-5355, -60, -3780), (2220,
    -5355, -3060), (-3060, -3780, 4395)), 0, 0, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0492 : BasePool := (.leaf ⟨((2205, 5460, 2880), (2220,
    -3555, 5040), (5760, -720, -3045)), 0, 0, 20, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0493 : BasePool := (.node gPool5p15_pool15Part0491
    gPool5p15_pool15Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0494 : BasePool := (.leaf ⟨((-6185, -770, -2030), (-70,
    -6055, 2510), (-2170, 2390, 5705)), 1, 0, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0495 : BasePool := (.leaf ⟨((2345, -6070, -790), (-370,
    -985, 6470), (-6110, -2270, -695)), 1, 0, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0496 : BasePool := (.node gPool5p15_pool15Part0494
    gPool5p15_pool15Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0497 : BasePool := (.node gPool5p15_pool15Part0493
    gPool5p15_pool15Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0498 : BasePool := (.leaf ⟨((3815, -3370, 4130), (5330,
    2345, -3010), (70, 5110, 4105)), 1, 0, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0499 : BasePool := (.leaf ⟨((-2935, -1630, 5630), (1030,
    6055, 2290), (-5770, 1910, -2455)), 1, 0, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0500 : BasePool := (.node gPool5p15_pool15Part0498
    gPool5p15_pool15Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0501 : BasePool := (.leaf ⟨((-5495, -770, 3490), (3370,
    1015, 5530), (-1190, 6430, -455)), 1, 0, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0502 : BasePool := (.leaf ⟨((-5255, 2830, 2710), (-1930,
    -5815, 2330), (3410, 1070, 5495)), 1, 0, 20,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0503 : BasePool := (.node gPool5p15_pool15Part0501
    gPool5p15_pool15Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0504 : BasePool := (.node gPool5p15_pool15Part0500
    gPool5p15_pool15Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0505 : BasePool := (.node gPool5p15_pool15Part0497
    gPool5p15_pool15Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0506 : BasePool := (.node gPool5p15_pool15Part0490
    gPool5p15_pool15Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0507 : BasePool := (.node gPool5p15_pool15Part0475
    gPool5p15_pool15Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0508 : BasePool := (.node gPool5p15_pool15Part0444
    gPool5p15_pool15Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0509 : BasePool := (.node gPool5p15_pool15Part0381
    gPool5p15_pool15Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p15_pool15Part0510 : BasePool := (.node gPool5p15_pool15Part0254
    gPool5p15_pool15Part0509)

/-- Generated certificate root. -/
noncomputable def pool15 : BasePool := gPool5p15_pool15Part0510

theorem pool15_ok : poolValid 19 23 dirs19 dirs23 pool15 = true := by
  decide +kernel

end Sun273568.Quad.Geo5
