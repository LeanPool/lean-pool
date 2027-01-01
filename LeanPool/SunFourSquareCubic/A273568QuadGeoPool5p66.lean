/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable5

/-! # Quad Geo Pool5p66 -/

@[expose] public section

namespace Sun273568.Quad.Geo5
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool66` for the quad geo pool5p66 case. -/
noncomputable abbrev gPool5p66_pool66_part_0000 : BasePool := (.leaf ⟨((-2329, 5822, -1910), (-1730,
    -2585, -5770), (-5878, -1546, 2455)), 2, 4, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0001 : BasePool := (.leaf ⟨((-2119, 3842, 4870), (4430,
    -2665, 4030), (4342, 4594, -1735)), 2, 4, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0002 : BasePool := (.node gPool5p66_pool66_part_0000
    gPool5p66_pool66_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0003 : BasePool := (.leaf ⟨((-985, -1234, -6362),
    (-4430, 4825, -250), (4730, 4262, -1559)), 2, 5, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0004 : BasePool := (.leaf ⟨((-5305, -3586, 1402), (2270,
    -985, 6070), (-3110, 5398, 2039)), 2, 5, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0005 : BasePool := (.node gPool5p66_pool66_part_0003
    gPool5p66_pool66_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0006 : BasePool := (.node gPool5p66_pool66_part_0002
    gPool5p66_pool66_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0007 : BasePool := (.leaf ⟨((-1225, 1922, -6146),
    (-6350, 679, 1478), (1070, 6230, 1735)), 2, 6, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0008 : BasePool := (.leaf ⟨((5945, 1202, -2486), (-1010,
    6439, 698), (2570, -250, 6025)), 2, 6, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0009 : BasePool := (.node gPool5p66_pool66_part_0007
    gPool5p66_pool66_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0010 : BasePool := (.leaf ⟨((-4055, -4958, 1394), (1490,
    569, 6358), (-4930, 4250, 775)), 2, 6, 20, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0011 : BasePool := (.leaf ⟨((887, -5090, 4034), (6190,
    1895,
    1030), (-1966, 3670, 5063)), 3, 3, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0012 : BasePool := (.node gPool5p66_pool66_part_0010
    gPool5p66_pool66_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0013 : BasePool := (.node gPool5p66_pool66_part_0009
    gPool5p66_pool66_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0014 : BasePool := (.node gPool5p66_pool66_part_0006
    gPool5p66_pool66_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0015 : BasePool := (.leaf ⟨((2695, 1310, 5830),
    (5950, -1177, -2486), (550, 6314, -1673)), 3, 5, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0016 : BasePool := (.leaf ⟨((-2935, -194, 5858), (4930,
    -3625, 2350), (3170, 5458, 1769)), 3, 5, 19, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0017 : BasePool := (.node gPool5p66_pool66_part_0015
    gPool5p66_pool66_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0018 : BasePool := (.leaf ⟨((-2455, 2290, 5630),
    (-3470, 4457, -3326), (-4990, -4226, -457)), 3, 6, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0019 : BasePool := (.leaf ⟨((1175, -926, -6382),
    (-5570, -3415, -530), (-3250, 5518, -1399)), 3, 6, 19, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0020 : BasePool := (.node gPool5p66_pool66_part_0018
    gPool5p66_pool66_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0021 : BasePool := (.node gPool5p66_pool66_part_0017
    gPool5p66_pool66_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0022 : BasePool := (.leaf ⟨((3481,
    -4510, 3242), (-3758, 905, 5294), (-4090, -4670, -2105)), 4, 3, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0023 : BasePool := (.leaf ⟨((-1433, 3590,
    5294), (-2710, -5255, 2830), (5794, -1570, 2633)), 4, 3, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0024 : BasePool := (.node gPool5p66_pool66_part_0022
    gPool5p66_pool66_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0025 : BasePool := (.leaf ⟨((-121,
    -1622, -6350), (-3530, -5335, 1430), (-5522, 3446, -775)), 4, 4, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0026 : BasePool := (.leaf ⟨((233, 106,
    6550), (6406, 1367, -250), (-1370, 6410, -55)), 4, 4, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0027 : BasePool := (.node gPool5p66_pool66_part_0025
    gPool5p66_pool66_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0028 : BasePool := (.node gPool5p66_pool66_part_0024
    gPool5p66_pool66_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0029 : BasePool := (.node gPool5p66_pool66_part_0021
    gPool5p66_pool66_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0030 : BasePool := (.node gPool5p66_pool66_part_0014
    gPool5p66_pool66_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0031 : BasePool := (.leaf ⟨((-2281, 658, -6110), (-6110,
    455, 2330), (658, 6506, 455)), 4, 4, 20, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0032 : BasePool := (.leaf ⟨((-2695, -5090, 3130), (5918,
    -1799, 2170), (-826, 3718, 5335)), 4, 4, 20, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0033 : BasePool := (.node gPool5p66_pool66_part_0031
    gPool5p66_pool66_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0034 : BasePool := (.leaf ⟨((3815, -3962, -3566), (2570,
    5209, -3038), (4670, 370, 4585)), 4, 5, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0035 : BasePool := (.leaf ⟨((1625, -902, 6286), (-4550,
    4361, 1802), (-4430, -4810, 455)), 4, 6, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0036 : BasePool := (.node gPool5p66_pool66_part_0034
    gPool5p66_pool66_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0037 : BasePool := (.node gPool5p66_pool66_part_0033
    gPool5p66_pool66_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0038 : BasePool := (.leaf ⟨((985, 4178, -4954), (-2270,
    -4471, -4222), (-6070, 2350, 775)), 4, 6, 20, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0039 : BasePool := (.leaf ⟨((6361, 1202, 1030), (-1570,
    5335, 3470), (-202, -3614, 5465)), 3, 4, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0040 : BasePool := (.node gPool5p66_pool66_part_0038
    gPool5p66_pool66_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0041 : BasePool := (.leaf ⟨((-1437, 4320, 4716), (5616,
    3165, -1188), (-3060, 3780, -4395)), 0, 3, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0042 : BasePool := (.leaf ⟨((-2455, 4418, -4174), (3890,
    4601, 2582), (4670, -1510, -4345)), 1, 6, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0043 : BasePool := (.node gPool5p66_pool66_part_0041
    gPool5p66_pool66_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0044 : BasePool := (.node gPool5p66_pool66_part_0040
    gPool5p66_pool66_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0045 : BasePool := (.node gPool5p66_pool66_part_0037
    gPool5p66_pool66_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0046 : BasePool := (.leaf ⟨((5335, 2170, -3130), (-3718,
    1799, -5090), (-826, 5918, 2695)), 2, 4,
    7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0047 : BasePool := (.leaf ⟨((-4697, 3046, 3410), (-2954,
    -5753, 1070), (3490, -770, 5495)), 2, 4, 14,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0048 : BasePool := (.node gPool5p66_pool66_part_0046
    gPool5p66_pool66_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0049 : BasePool := (.leaf ⟨((-185, -6538, 434), (6230,
    -41,
    2038), (-2030, 470, 6215)), 4, 6, 15,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0050 : BasePool := (.leaf ⟨((-4409, -3590, 3262), (-1238,
    5095, 3934), (-4690, 2030, -4105)), 1, 3, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0051 : BasePool := (.node gPool5p66_pool66_part_0049
    gPool5p66_pool66_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0052 : BasePool := (.node gPool5p66_pool66_part_0048
    gPool5p66_pool66_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0053 : BasePool := (.leaf ⟨((-3095, -3214, -4802), (2030,
    -5705, 2510), (-5410, -302, 3689)), 3, 5,
    14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0054 : BasePool := (.leaf ⟨((3095, -434, 5762), (-4430,
    -4375, 2050), (3710, -4862, -2359)), 3, 6, 18,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0055 : BasePool := (.node gPool5p66_pool66_part_0053
    gPool5p66_pool66_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0056 : BasePool := (.leaf ⟨((5255, -3814, 898), (470,
    2105,
    6190), (-3890, -4898, 1961)), 2, 5, 12,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0057 : BasePool := (.leaf ⟨((1801, -6218, -1030), (-3110,
    55, -5770), (5482, 2074, -2935)), 2, 4, 5,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0058 : BasePool := (.node gPool5p66_pool66_part_0056
    gPool5p66_pool66_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0059 : BasePool := (.node gPool5p66_pool66_part_0055
    gPool5p66_pool66_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0060 : BasePool := (.node gPool5p66_pool66_part_0052
    gPool5p66_pool66_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0061 : BasePool := (.node gPool5p66_pool66_part_0045
    gPool5p66_pool66_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0062 : BasePool := (.node gPool5p66_pool66_part_0030
    gPool5p66_pool66_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0063 : BasePool := (.leaf ⟨((4279, 3730, 3278), (-2078,
    -2585,
    5654), (4510, -4730, -505)), 2, 3, 19, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0064 : BasePool := (.leaf ⟨((-1465, 5570, 3130), (-1982,
    -3449,
    5210), (6074, 218, 2455)), 2, 4, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0065 : BasePool := (.node gPool5p66_pool66_part_0063
    gPool5p66_pool66_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0066 : BasePool := (.leaf ⟨((4825, 2378, -3746), (-250,
    5671,
    3278), (4430, -2270, 4265)), 3, 5, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0067 : BasePool := (.leaf ⟨((-3065, -5530, 1730), (-2282,
    2951,
    5390), (-5326, 1918, -3305)), 4, 4, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0068 : BasePool := (.node gPool5p66_pool66_part_0066
    gPool5p66_pool66_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0069 : BasePool := (.node gPool5p66_pool66_part_0065
    gPool5p66_pool66_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0070 : BasePool := (.leaf ⟨((-2263, 2134, 5770),
    (-6134, -313, -2290), (-470, -6190, 2105)), 4, 4, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0071 : BasePool := (.leaf ⟨((4745, 1930, 4090),
    (-1370, 6263, -1366), (-4310, 134, 4937)), 4, 5, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0072 : BasePool := (.node gPool5p66_pool66_part_0070
    gPool5p66_pool66_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0073 : BasePool := (.leaf ⟨((-3625, 1078, 5354),
    (-4250, 3479, -3578), (-3430, -5450, -1225)), 3, 5, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0074 : BasePool := (.leaf ⟨((4541, 380, 4712), (-2812,
    -5035, 3116), (3800, -4180, -3325)), 1, 3, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0075 : BasePool := (.node gPool5p66_pool66_part_0073
    gPool5p66_pool66_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0076 : BasePool := (.node gPool5p66_pool66_part_0072
    gPool5p66_pool66_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0077 : BasePool := (.node gPool5p66_pool66_part_0069
    gPool5p66_pool66_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0078 : BasePool := (.leaf ⟨((-2281,
    -658, 6110), (6110, 455, 2330), (-658, 6506, 455)), 1, 1, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0079 : BasePool := (.leaf ⟨((-4999, 4118,
    1010), (-4090, -5095, 530), (1118, -226, 6455)), 1, 1, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0080 : BasePool := (.node gPool5p66_pool66_part_0078
    gPool5p66_pool66_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0081 : BasePool := (.leaf ⟨((2521, -590,
    6022), (1822, 6295, -146), (-5770, 1730, 2585)), 1, 3, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0082 : BasePool := (.leaf ⟨((1175, 926, -6382),
    (5570, -3415, 530), (-3250, -5518, -1399)), 1, 5, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0083 : BasePool := (.node gPool5p66_pool66_part_0081
    gPool5p66_pool66_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0084 : BasePool := (.node gPool5p66_pool66_part_0080
    gPool5p66_pool66_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0085 : BasePool := (.leaf ⟨((-4745,
    -1370, -4310), (1930, -6263, -134), (-4090, -1366, 4937)), 1, 5, 19, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0086 : BasePool := (.leaf ⟨((2935,
    2638, -5234), (5630, 359, 3338), (1630, -5990, -2105)), 1, 6, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0087 : BasePool := (.node gPool5p66_pool66_part_0085
    gPool5p66_pool66_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0088 : BasePool := (.leaf ⟨((2585,
    -5770, -1730), (-6022, -2521, -590), (-146, 1822, -6295)), 2, 1, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0089 : BasePool := (.leaf ⟨((-1433,
    -3590, 5294), (2710, -5255, -2830), (5794, 1570, 2633)), 2, 3, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0090 : BasePool := (.node gPool5p66_pool66_part_0088
    gPool5p66_pool66_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0091 : BasePool := (.node gPool5p66_pool66_part_0087
    gPool5p66_pool66_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0092 : BasePool := (.node gPool5p66_pool66_part_0084
    gPool5p66_pool66_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0093 : BasePool := (.node gPool5p66_pool66_part_0077
    gPool5p66_pool66_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0094 : BasePool := (.leaf ⟨((3863, -4930, -1934), (5150,
    4055, -50), (1234, -1490, 6263)), 2, 3,
    18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0095 : BasePool := (.leaf ⟨((3305, 1850, 5350), (3110,
    4583,
    -3506), (-4730, 4306, 1433)), 2, 5, 17,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0096 : BasePool := (.node gPool5p66_pool66_part_0094
    gPool5p66_pool66_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0097 : BasePool := (.leaf ⟨((-3305, 5150, 2350), (-5570,
    -2473, -2414), (-1010, -3214, 5623)), 3, 5,
    1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0098 : BasePool := (.leaf ⟨((2473, 2414, 5570), (-3214,
    5623, -1010), (-5150, -2350, 3305)), 4, 1, 3,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0099 : BasePool := (.node gPool5p66_pool66_part_0097
    gPool5p66_pool66_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0100 : BasePool := (.node gPool5p66_pool66_part_0096
    gPool5p66_pool66_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0101 : BasePool := (.leaf ⟨((-3193, -5174, -2450), (3626,
    343, -5450), (4430, -4010, 2695)),
    4, 1, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0102 : BasePool := (.leaf ⟨((-3319, 4858, 2890), (1030,
    3815, -5230), (-5558, -2194, -2695)), 4, 1,
    7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0103 : BasePool := (.node gPool5p66_pool66_part_0101
    gPool5p66_pool66_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0104 : BasePool := (.leaf ⟨((5735, -3170, -170), (2302,
    3911, 4730), (-2186, -4198, 4535)), 4, 1,
    8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0105 : BasePool := (.leaf ⟨((-4937, -1366, -4090), (-134,
    6263, -1930), (4310, -1370, -4745)), 4, 1, 20,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0106 : BasePool := (.node gPool5p66_pool66_part_0104
    gPool5p66_pool66_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0107 : BasePool := (.node gPool5p66_pool66_part_0103
    gPool5p66_pool66_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0108 : BasePool := (.node gPool5p66_pool66_part_0100
    gPool5p66_pool66_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0109 : BasePool := (.leaf ⟨((1895, 1030, 6190), (-5914,
    2455, 1402), (-2098, -5990,
    1639)), 4, 3, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0110 : BasePool := (.leaf ⟨((4055, -4958, -1394), (-1490,
    569, -6358), (4930, 4250, -775)),
    4, 5, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0111 : BasePool := (.node gPool5p66_pool66_part_0109
    gPool5p66_pool66_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0112 : BasePool := (.leaf ⟨((5945, -1202, -2486), (1010,
    6439, -698), (2570, 250, 6025)),
    4, 5, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0113 : BasePool := (.leaf ⟨((185, -6538, -434), (6230,
    41,
    2038), (-2030, -470, 6215)), 2, 5, 18,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0114 : BasePool := (.node gPool5p66_pool66_part_0112
    gPool5p66_pool66_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0115 : BasePool := (.node gPool5p66_pool66_part_0111
    gPool5p66_pool66_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0116 : BasePool := (.leaf ⟨((-55, 974, -6482), (3730,
    5335,
    770), (5390, -3682, -599)), 2, 6,
    17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0117 : BasePool := (.leaf ⟨((-3577, 3170, 4486), (2510,
    5705, -2030), (-4886, 610, -4327)), 2, 3, 16,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0118 : BasePool := (.node gPool5p66_pool66_part_0116
    gPool5p66_pool66_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0119 : BasePool := (.leaf ⟨((-5945, 1850, 2050), (250,
    5207,
    -3974), (-2750, -3526, -4793)), 3, 5, 4,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0120 : BasePool := (.leaf ⟨((-5159, -1562, 3730), (2390,
    -6055, 770), (3262, 1966, 5335)), 1, 1, 18,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0121 : BasePool := (.node gPool5p66_pool66_part_0119
    gPool5p66_pool66_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0122 : BasePool := (.node gPool5p66_pool66_part_0118
    gPool5p66_pool66_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0123 : BasePool := (.node gPool5p66_pool66_part_0115
    gPool5p66_pool66_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0124 : BasePool := (.node gPool5p66_pool66_part_0108
    gPool5p66_pool66_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0125 : BasePool := (.node gPool5p66_pool66_part_0093
    gPool5p66_pool66_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0126 : BasePool := (.node gPool5p66_pool66_part_0062
    gPool5p66_pool66_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0127 : BasePool := (.leaf ⟨((985, -5398, 3586), (-6070,
    -2039, -1402), (2270, -3110, -5305)), 3, 5, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0128 : BasePool := (.leaf ⟨((-505, -4730, 4510), (-4730,
    -2857, -3526), (4510, -3526, -3193)), 4, 5, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0129 : BasePool := (.node gPool5p66_pool66_part_0127
    gPool5p66_pool66_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0130 : BasePool := (.leaf ⟨((-1175, 6406, 742),
    (4570, 295, 4690), (4550, 1358, -4519)), 1, 6, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0131 : BasePool := (.leaf ⟨((3095, -5762, 434), (-3710,
    -2359, -4862), (4430, 2050, -4375)), 3, 5, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0132 : BasePool := (.node gPool5p66_pool66_part_0130
    gPool5p66_pool66_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0133 : BasePool := (.node gPool5p66_pool66_part_0129
    gPool5p66_pool66_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0134 : BasePool := (.leaf ⟨((553, -146,
    -6530), (4546, -4697, 490), (-4690, -4570, -295)), 1, 1, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0135 : BasePool := (.leaf ⟨((569, 5042, -4150),
    (6050, -1975, -1570), (-2458, -3694, -4825)), 1, 1, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0136 : BasePool := (.node gPool5p66_pool66_part_0134
    gPool5p66_pool66_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0137 : BasePool := (.leaf ⟨((4999, -1118,
    4090), (-1010, -6455, -530), (4118, -226, -5095)), 1, 1, 19, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0138 : BasePool := (.leaf ⟨((-4649, -170,
    4618), (3418, -4535, 3274), (3110, 4730, 3305)), 1, 2, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0139 : BasePool := (.node gPool5p66_pool66_part_0137
    gPool5p66_pool66_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0140 : BasePool := (.node gPool5p66_pool66_part_0136
    gPool5p66_pool66_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0141 : BasePool := (.node gPool5p66_pool66_part_0133
    gPool5p66_pool66_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0142 : BasePool := (.leaf ⟨((-185, 1414, -6398), (-6230,
    1945, 610), (2030, 6098, 1289)), 1, 5, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0143 : BasePool := (.leaf ⟨((-4345,
    2582, -4174), (1510, -4601, -4418), (-4670, -3890, 2455)), 1, 5, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0144 : BasePool := (.node gPool5p66_pool66_part_0142
    gPool5p66_pool66_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0145 : BasePool := (.leaf ⟨((-185, -2114, 6202), (-4270,
    4745, 1490), (-4970, -3998, -1511)), 1, 6, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0146 : BasePool := (.leaf ⟨((4151, -3682, 3490), (-4670,
    -4535, 770), (1982, -2974, -5495)), 2, 1, 19, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0147 : BasePool := (.node gPool5p66_pool66_part_0145
    gPool5p66_pool66_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0148 : BasePool := (.node gPool5p66_pool66_part_0144
    gPool5p66_pool66_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0149 : BasePool := (.leaf ⟨((-697, -910, 6454), (-5810,
    -2855, -1030), (2954, -5830, -503)), 2, 2, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0150 : BasePool := (.leaf ⟨((4727, 2750, -3614), (-2350,
    5945, 1450), (3886, 250, 5273)), 2, 2, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0151 : BasePool := (.node gPool5p66_pool66_part_0149
    gPool5p66_pool66_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0152 : BasePool := (.leaf ⟨((1751, 4310, 4618), (-4118,
    -2855, 4226), (4790, -4030, 1945)), 2, 2, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0153 : BasePool := (.leaf ⟨((-985, -5830, 2830), (1126,
    2665, 5882), (-6382, 1370, 601)), 2, 3, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0154 : BasePool := (.node gPool5p66_pool66_part_0152
    gPool5p66_pool66_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0155 : BasePool := (.node gPool5p66_pool66_part_0151
    gPool5p66_pool66_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0156 : BasePool := (.node gPool5p66_pool66_part_0148
    gPool5p66_pool66_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0157 : BasePool := (.node gPool5p66_pool66_part_0141
    gPool5p66_pool66_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0158 : BasePool := (.leaf ⟨((55, -6482, 974), (-5390,
    -599,
    -3682), (3730, -770, -5335)), 2, 5, 15,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0159 : BasePool := (.leaf ⟨((3305, -5326, 1918), (-1730,
    -3065, -5530), (5390, 2282, -2951)), 2, 6, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0160 : BasePool := (.node gPool5p66_pool66_part_0158
    gPool5p66_pool66_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0161 : BasePool := (.leaf ⟨((-2585, -3578, -4846), (4730,
    -4471, 778), (-3730, -3190, 4345)), 2, 6, 5,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0162 : BasePool := (.leaf ⟨((985, 3586, -5398), (2270,
    -5305, -3110), (-6070, -1402, -2039)), 2, 6, 18,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0163 : BasePool := (.node gPool5p66_pool66_part_0161
    gPool5p66_pool66_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0164 : BasePool := (.node gPool5p66_pool66_part_0160
    gPool5p66_pool66_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0165 : BasePool := (.leaf ⟨((4471, 3578, 3190), (-4730,
    2585, 3730), (778, -4846, 4345)), 3,
    1, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0166 : BasePool := (.leaf ⟨((1625, -4430, 4550), (2626,
    4745, 3682), (-5782, 910, 2951)), 3, 3, 4,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0167 : BasePool := (.node gPool5p66_pool66_part_0165
    gPool5p66_pool66_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0168 : BasePool := (.leaf ⟨((2345, 3010, -5330), (-5762,
    -841, -3010), (-2066, 5762, 2345)), 4, 1,
    1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0169 : BasePool := (.leaf ⟨((-4375, 4150, -2570), (4298,
    1639, -4670), (-2314, -4802, -3815)), 4, 1, 5,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0170 : BasePool := (.node gPool5p66_pool66_part_0168
    gPool5p66_pool66_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0171 : BasePool := (.node gPool5p66_pool66_part_0167
    gPool5p66_pool66_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0172 : BasePool := (.node gPool5p66_pool66_part_0164
    gPool5p66_pool66_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0173 : BasePool := (.leaf ⟨((1415, 2770, 5770), (5266,
    2855,
    -2662), (-3638, 5210,
    -1609)), 4, 2, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0174 : BasePool := (.leaf ⟨((-2455, 4174, -4418), (-4670,
    -4345, -1510), (-3890, 2582,
    4601)), 4, 5, 19, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0175 : BasePool := (.node gPool5p66_pool66_part_0173
    gPool5p66_pool66_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0176 : BasePool := (.leaf ⟨((-1289, 5110, -3898), (-1498,
    -4105, -4886), (-6250,
    -70, 1975)), 2, 3, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0177 : BasePool := (.leaf ⟨((-1511, -3998, -4970),
    (-1490,
    -4745, 4270), (-6202, 2114,
    185)), 1, 1, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0178 : BasePool := (.node gPool5p66_pool66_part_0176
    gPool5p66_pool66_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0179 : BasePool := (.node gPool5p66_pool66_part_0175
    gPool5p66_pool66_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0180 : BasePool := (.leaf ⟨((-4039, 2402, -4570), (4130,
    4985, -1030),
    (3098, -3514, -4585)), 1, 4, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0181 : BasePool := (.leaf ⟨((3305, -3850, -4150), (-5530,
    -3223, -1414),
    (-1210, 4214, -4873)), 1, 5, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0182 : BasePool := (.node gPool5p66_pool66_part_0180
    gPool5p66_pool66_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0183 : BasePool := (.leaf ⟨((-2633, 1570, -5794), (-2830,
    5255,
    2710), (5294, 3590, -1433)), 2, 2, 19, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0184 : BasePool := (.leaf ⟨((5431, 1358, -3410), (-2030,
    6185, -770),
    (3058, 1694, 5545)), 3, 1, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0185 : BasePool := (.node gPool5p66_pool66_part_0183
    gPool5p66_pool66_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0186 : BasePool := (.node gPool5p66_pool66_part_0182
    gPool5p66_pool66_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0187 : BasePool := (.node gPool5p66_pool66_part_0179
    gPool5p66_pool66_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0188 : BasePool := (.node gPool5p66_pool66_part_0172
    gPool5p66_pool66_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0189 : BasePool := (.node gPool5p66_pool66_part_0157
    gPool5p66_pool66_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0190 : BasePool := (.leaf ⟨((-4087,
    -2066, -4690), (-2834, -4087, 4270), (-4270, 4690, 1655)), 3, 1, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0191 : BasePool := (.leaf ⟨((1961,
    -4898, 3890), (-6190, -2105, 470), (898, -3814, -5255)), 3, 4, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0192 : BasePool := (.node gPool5p66_pool66_part_0190
    gPool5p66_pool66_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0193 : BasePool := (.leaf ⟨((4039,
    -790, 5102), (-2902, -5705, 1414), (4270, -3130, -3865)), 4, 2, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0194 : BasePool := (.leaf ⟨((1655, -1190,
    6230), (6230, 1513, -1366), (-1190, 6266, 1513)), 3, 5, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0195 : BasePool := (.node gPool5p66_pool66_part_0193
    gPool5p66_pool66_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0196 : BasePool := (.node gPool5p66_pool66_part_0192
    gPool5p66_pool66_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0197 : BasePool := (.leaf ⟨((4375,
    4298, 2314), (4150, -1639, -4802), (-2570, 4670, -3815)), 3, 5, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0198 : BasePool := (.leaf ⟨((4265,
    -4870, -1030), (842, -631, 6470), (-4906, -4342, 215)), 1, 4, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0199 : BasePool := (.node gPool5p66_pool66_part_0197
    gPool5p66_pool66_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0200 : BasePool := (.leaf ⟨((-4105, 5110, -70), (-5110,
    -4103, 146), (70, 146, 6553)), 3, 5, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0201 : BasePool := (.leaf ⟨((5495,
    1478, 3254), (1190, 4871, -4222), (-3370, 4130, 3815)), 1, 5, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0202 : BasePool := (.node gPool5p66_pool66_part_0200
    gPool5p66_pool66_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0203 : BasePool := (.node gPool5p66_pool66_part_0199
    gPool5p66_pool66_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0204 : BasePool := (.node gPool5p66_pool66_part_0196
    gPool5p66_pool66_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0205 : BasePool := (.leaf ⟨((1639, -4298, 4670), (-4150,
    -4375, -2570), (4802, -2314, -3815)), 2, 1, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0206 : BasePool := (.leaf ⟨((-3943, 3410, 3974), (-1070,
    4345, -4790), (-5126, -3530, -2057)), 1, 3, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0207 : BasePool := (.node gPool5p66_pool66_part_0205
    gPool5p66_pool66_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0208 : BasePool := (.leaf ⟨((4039, 790, -5102), (2902,
    -5705, 1414), (-4270, -3130, -3865)), 1, 3, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0209 : BasePool := (.leaf ⟨((-2105, -470, 6190), (3814,
    -5255, 898), (4898, 3890, 1961)), 1, 3, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0210 : BasePool := (.node gPool5p66_pool66_part_0208
    gPool5p66_pool66_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0211 : BasePool := (.node gPool5p66_pool66_part_0207
    gPool5p66_pool66_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0212 : BasePool := (.leaf ⟨((1063, 6466, -170), (866,
    -313,
    -6490), (-6410, 1030, -905)), 1, 4, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0213 : BasePool := (.leaf ⟨((2473, -2414, -5570), (3214,
    5623, -1010), (5150, -2350, 3305)), 1, 4, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0214 : BasePool := (.node gPool5p66_pool66_part_0212
    gPool5p66_pool66_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0215 : BasePool := (.leaf ⟨((1415, -5770, -2770), (3638,
    -1609, 5210), (-5266, -2662, 2855)), 1, 4, 20,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0216 : BasePool := (.leaf ⟨((775, -5522, -3446), (6350,
    -121, 1622), (-1430, -3530, 5335)), 1, 5, 10,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0217 : BasePool := (.node gPool5p66_pool66_part_0215
    gPool5p66_pool66_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0218 : BasePool := (.node gPool5p66_pool66_part_0214
    gPool5p66_pool66_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0219 : BasePool := (.node gPool5p66_pool66_part_0211
    gPool5p66_pool66_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0220 : BasePool := (.node gPool5p66_pool66_part_0204
    gPool5p66_pool66_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0221 : BasePool := (.leaf ⟨((3383, -706, -5570), (-5294,
    -2567, -2890),
    (-1870, 5990, -1895)), 2, 1, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0222 : BasePool := (.leaf ⟨((-3929, 2578, -4570), (-5230,
    -1465, 3670),
    (422, 5846, 2935)), 2, 1, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0223 : BasePool := (.node gPool5p66_pool66_part_0221
    gPool5p66_pool66_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0224 : BasePool := (.leaf ⟨((-839, 4690, 4502), (5698,
    -1655, 2786),
    (3130, 4270, -3865)), 2, 3, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0225 : BasePool := (.leaf ⟨((-233, 4594, 4670), (-3694,
    3767, -3890), (-5410,
    -2770, 2455)), 2, 4, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0226 : BasePool := (.node gPool5p66_pool66_part_0224
    gPool5p66_pool66_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0227 : BasePool := (.node gPool5p66_pool66_part_0223
    gPool5p66_pool66_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0228 : BasePool := (.leaf ⟨((887, -4034, 5090), (1966,
    5063,
    3670),
    (-6190, 1030, 1895)), 3, 1, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0229 : BasePool := (.leaf ⟨((-1961, -898, 6190), (3890,
    -5255, 470), (4898,
    3814, 2105)), 3, 1, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0230 : BasePool := (.node gPool5p66_pool66_part_0228
    gPool5p66_pool66_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0231 : BasePool := (.leaf ⟨((569, 6442, 1070), (-5830,
    985,
    -2830), (-2942,
    -706, 5815)), 3, 1, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0232 : BasePool := (.leaf ⟨((3863, 4930, 1934), (-5150,
    4055, -50), (-1234, -1490,
    6263)), 3, 2, 19, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0233 : BasePool := (.node gPool5p66_pool66_part_0231
    gPool5p66_pool66_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0234 : BasePool := (.node gPool5p66_pool66_part_0230
    gPool5p66_pool66_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0235 : BasePool := (.node gPool5p66_pool66_part_0227
    gPool5p66_pool66_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0236 : BasePool := (.leaf ⟨((-185, 2114, 6202), (4270,
    4745,
    -1490), (-4970, 3998, -1511)), 3, 5, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0237 : BasePool := (.leaf ⟨((-3655, 1258, 5294), (5210,
    -1031, 3842),
    (1570, 6350, -425)), 3, 5, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0238 : BasePool := (.node gPool5p66_pool66_part_0236
    gPool5p66_pool66_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0239 : BasePool := (.leaf ⟨((-1655, 2786, 5698), (4270,
    -3865, 3130),
    (4690, 4502, -839)), 3, 5, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0240 : BasePool := (.leaf ⟨((-4585, 1918, 4274), (-4670,
    -1399, -4382), (-370,
    -6110, 2345)), 3, 5, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0241 : BasePool := (.node gPool5p66_pool66_part_0239
    gPool5p66_pool66_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0242 : BasePool := (.node gPool5p66_pool66_part_0238
    gPool5p66_pool66_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0243 : BasePool := (.leaf ⟨((695, -6470, -790), (6250,
    887,
    -1766),
    (1850, -566, 6263)), 3, 6, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0244 : BasePool := (.leaf ⟨((5305, 3050, 2350), (3050,
    -887,
    -5734), (-2350,
    5734, -2137)), 3, 6, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0245 : BasePool := (.node gPool5p66_pool66_part_0243
    gPool5p66_pool66_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0246 : BasePool := (.leaf ⟨((4073, -1790, -4814), (2830,
    -4345, 4010),
    (-4286, -4570, -1927)), 4, 3, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0247 : BasePool := (.leaf ⟨((-985, 5830, 2830), (-1126,
    2665, -5882),
    (-6382, -1370, 601)), 4, 3, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0248 : BasePool := (.node gPool5p66_pool66_part_0246
    gPool5p66_pool66_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0249 : BasePool := (.node gPool5p66_pool66_part_0245
    gPool5p66_pool66_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0250 : BasePool := (.node gPool5p66_pool66_part_0242
    gPool5p66_pool66_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0251 : BasePool := (.node gPool5p66_pool66_part_0235
    gPool5p66_pool66_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0252 : BasePool := (.node gPool5p66_pool66_part_0220
    gPool5p66_pool66_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0253 : BasePool := (.node gPool5p66_pool66_part_0189
    gPool5p66_pool66_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0254 : BasePool := (.node gPool5p66_pool66_part_0126
    gPool5p66_pool66_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0255 : BasePool := (.leaf ⟨((5095, 3590, 2030), (3430,
    -1897, -5254), (-2290, 5146, -3353)), 4, 6, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0256 : BasePool := (.leaf ⟨((2455, 5410, 2770), (5042,
    -3481, 2330), (3394, 1258, -5465)), 1, 4, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0257 : BasePool := (.node gPool5p66_pool66_part_0255
    gPool5p66_pool66_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0258 : BasePool := (.leaf ⟨((2105, 4670, 4090), (5294,
    905,
    -3758), (-3242, 4510, -3481)), 2, 2, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0259 : BasePool := (.leaf ⟨((-2087, 5530, 2834), (4810,
    -455, 4430), (3934, 3490, -3913)), 2, 2, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0260 : BasePool := (.node gPool5p66_pool66_part_0258
    gPool5p66_pool66_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0261 : BasePool := (.node gPool5p66_pool66_part_0257
    gPool5p66_pool66_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0262 : BasePool := (.leaf ⟨((3031, 158, -5810), (2290,
    -6055, 1030), (-5342, -2506, -2855)), 3, 1, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0263 : BasePool := (.leaf ⟨((-1097, -4150, 4954), (3130,
    4055, 4090), (-5654, 3050, 1303)), 3, 2, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0264 : BasePool := (.node gPool5p66_pool66_part_0262
    gPool5p66_pool66_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0265 : BasePool := (.leaf ⟨((919, -1342, -6350), (2050,
    -6025, 1570), (-6158, -2206, -425)), 3, 4, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0266 : BasePool := (.leaf ⟨((-4265, -1030, -4870), (4906,
    215, -4342), (842, -6470, 631)), 4, 2, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0267 : BasePool := (.node gPool5p66_pool66_part_0265
    gPool5p66_pool66_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0268 : BasePool := (.node gPool5p66_pool66_part_0264
    gPool5p66_pool66_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0269 : BasePool := (.node gPool5p66_pool66_part_0261
    gPool5p66_pool66_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0270 : BasePool := (.leaf ⟨((3383, 5294, -1870), (706,
    -2567, -5990), (-5570, 2890, -1895)), 1, 1,
    16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0271 : BasePool := (.leaf ⟨((-4889, 4298, 770), (3430,
    3065,
    4670), (2702, 3886, -4535)), 4, 1, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0272 : BasePool := (.node gPool5p66_pool66_part_0270
    gPool5p66_pool66_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0273 : BasePool := (.leaf ⟨((-2105, 4898, 3814), (6190,
    1961, 898), (-470, 3890, -5255)), 3, 5, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0274 : BasePool := (.leaf ⟨((-3625, -2350, -4930), (1342,
    -6119, 1930), (-5294, 58, 3865)), 1, 1, 19, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0275 : BasePool := (.node gPool5p66_pool66_part_0273
    gPool5p66_pool66_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0276 : BasePool := (.node gPool5p66_pool66_part_0272
    gPool5p66_pool66_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0277 : BasePool := (.leaf ⟨((2455, -3130, 5210), (-6074,
    -1465, 1982), (218, -5570, -3449)), 4, 3,
    5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0278 : BasePool := (.leaf ⟨((6455, -182, 1126), (490,
    -5401,
    -3682), (1030, 3710, -5305)), 4, 6, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0279 : BasePool := (.node gPool5p66_pool66_part_0277
    gPool5p66_pool66_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0280 : BasePool := (.leaf ⟨((4779, -2340, 3828), (-4380,
    -3645, 3240), (972, -4920, -4221)), 0, 3, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0281 : BasePool := (.leaf ⟨((4871, -4222, 1190), (-4130,
    -3815, 3370), (-1478, -3254, -5495)), 1, 1, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0282 : BasePool := (.node gPool5p66_pool66_part_0280
    gPool5p66_pool66_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0283 : BasePool := (.node gPool5p66_pool66_part_0279
    gPool5p66_pool66_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0284 : BasePool := (.node gPool5p66_pool66_part_0276
    gPool5p66_pool66_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0285 : BasePool := (.node gPool5p66_pool66_part_0269
    gPool5p66_pool66_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0286 : BasePool := (.leaf ⟨((-6263, 1366, -1370), (134,
    4937, 4310), (1930, 4090,
    -4745)), 1, 1, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0287 : BasePool := (.leaf ⟨((5335, -770, 3730), (-3682,
    599,
    5390), (-974, -6482, 55)),
    1, 1, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0288 : BasePool := (.node gPool5p66_pool66_part_0286
    gPool5p66_pool66_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0289 : BasePool := (.leaf ⟨((-5881, 842, -2770), (1930,
    5815, -2330), (2158, -2906,
    -5465)), 1, 1, 20, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0290 : BasePool := (.leaf ⟨((5735, 530, -3130), (2638,
    -4391, 4090), (-1766, -4838,
    -4055)), 1, 1, 20, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0291 : BasePool := (.node gPool5p66_pool66_part_0289
    gPool5p66_pool66_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0292 : BasePool := (.node gPool5p66_pool66_part_0288
    gPool5p66_pool66_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0293 : BasePool := (.leaf ⟨((-3001, 3470, 4682), (-818,
    -5465, 3526),
    (5770, 1030, 2935)), 1, 2, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0294 : BasePool := (.leaf ⟨((-6025, -1906, 1742), (-1570,
    6215, 1370), (-2050,
    842, -6169)), 1, 5, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0295 : BasePool := (.node gPool5p66_pool66_part_0293
    gPool5p66_pool66_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0296 : BasePool := (.leaf ⟨((-1625, 3754, 5122), (-1930,
    4745, -4090),
    (-6050, -2522, -71)), 1, 5, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0297 : BasePool := (.leaf ⟨((215, -4342, -4906), (-6470,
    631, -842), (1030,
    4870, -4265)), 1, 5, 19, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0298 : BasePool := (.node gPool5p66_pool66_part_0296
    gPool5p66_pool66_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0299 : BasePool := (.node gPool5p66_pool66_part_0295
    gPool5p66_pool66_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0300 : BasePool := (.node gPool5p66_pool66_part_0292
    gPool5p66_pool66_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0301 : BasePool := (.leaf ⟨((3305, 2906, -4858), (-5530,
    455, -3490), (-1210, 5858, 2681)), 1, 6, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0302 : BasePool := (.leaf ⟨((-5465, -3614, 202), (3470,
    -5335,
    -1570), (1030, -1202, 6361)), 1, 6, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0303 : BasePool := (.node gPool5p66_pool66_part_0301
    gPool5p66_pool66_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0304 : BasePool := (.leaf ⟨((-1433, 4306, 4730), (-3506,
    -4583, 3110), (5350, -1850, 3305)), 2, 1, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0305 : BasePool := (.leaf ⟨((1303, -4046, -4990), (-6146,
    697,
    -2170), (1870, 5110, -3655)), 2, 1, 20, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0306 : BasePool := (.node gPool5p66_pool66_part_0304
    gPool5p66_pool66_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0307 : BasePool := (.node gPool5p66_pool66_part_0303
    gPool5p66_pool66_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0308 : BasePool := (.leaf ⟨((-5593, -3370, 574),
    (790, -2345, -6070), (3326, -5110, 2407)), 2, 3, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0309 : BasePool := (.leaf ⟨((-4153, 3410, 3754), (3890,
    5255, -470), (-3254, 1930, -5353)), 2, 3, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0310 : BasePool := (.node gPool5p66_pool66_part_0308
    gPool5p66_pool66_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0311 : BasePool := (.leaf ⟨((-5575, -3430, -350),
    (-2954, 5095, -2878), (1778, -2290, -5879)), 2, 3, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0312 : BasePool := (.leaf ⟨((6119, -2350, 58), (-1342,
    -3625, -5294), (1930, 4930, -3865)), 2, 3, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0313 : BasePool := (.node gPool5p66_pool66_part_0311
    gPool5p66_pool66_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0314 : BasePool := (.node gPool5p66_pool66_part_0310
    gPool5p66_pool66_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0315 : BasePool := (.node gPool5p66_pool66_part_0307
    gPool5p66_pool66_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0316 : BasePool := (.node gPool5p66_pool66_part_0300
    gPool5p66_pool66_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0317 : BasePool := (.node gPool5p66_pool66_part_0285
    gPool5p66_pool66_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0318 : BasePool := (.leaf ⟨((-5977, 1190, -2414), (1190,
    -4105, -4970), (-2414, -4970, 3527)), 2, 3, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0319 : BasePool := (.leaf ⟨((-4265, 4870, -1030), (-4474,
    -4345, -2018), (-2182, -610, 6151)), 2, 3, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0320 : BasePool := (.node gPool5p66_pool66_part_0318
    gPool5p66_pool66_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0321 : BasePool := (.leaf ⟨((-4265, 2098, 4514), (-4430,
    1111, -4702), (-2270, -6110, 695)), 2, 5, 11,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0322 : BasePool := (.leaf ⟨((5945, 2486, -1202), (-2570,
    6025, -250), (1010, 698, 6439)), 2, 5, 19, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0323 : BasePool := (.node gPool5p66_pool66_part_0321
    gPool5p66_pool66_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0324 : BasePool := (.node gPool5p66_pool66_part_0320
    gPool5p66_pool66_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0325 : BasePool := (.leaf ⟨((-3767, 3194, -4310), (394,
    5417, 3670), (5350, 1850, -3305)), 3, 1,
    15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0326 : BasePool := (.leaf ⟨((5881, -1930, 2158), (842,
    5815,
    2906), (-2770, -2330, 5465)), 3, 2, 11,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0327 : BasePool := (.node gPool5p66_pool66_part_0325
    gPool5p66_pool66_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0328 : BasePool := (.leaf ⟨((-4087, 4510, -2434), (-4030,
    -905, 5090), (3166, 4670, 3337)), 3, 3, 5,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0329 : BasePool := (.leaf ⟨((5945, 250, 2750), (-1450,
    -5273, 3614), (2350, -3886, -4727)), 3, 6, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0330 : BasePool := (.node gPool5p66_pool66_part_0328
    gPool5p66_pool66_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0331 : BasePool := (.node gPool5p66_pool66_part_0327
    gPool5p66_pool66_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0332 : BasePool := (.node gPool5p66_pool66_part_0324
    gPool5p66_pool66_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0333 : BasePool := (.leaf ⟨((2695, -5866, 1138), (5830,
    2855, 910), (-1310, 638, 6391)), 3,
    6, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0334 : BasePool := (.leaf ⟨((4535, 2974, -3682), (-770,
    5495, 3490), (4670, -1982, 4151)), 3, 6, 19,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0335 : BasePool := (.node gPool5p66_pool66_part_0333
    gPool5p66_pool66_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0336 : BasePool := (.leaf ⟨((-3911, -4198, 3170), (4730,
    -4535, -170), (2302, 2186, 5735)), 4, 1, 4,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0337 : BasePool := (.leaf ⟨((2455, -5410, -2770), (-5042,
    -3481, 2330), (-3394, 1258, -5465)), 4, 1, 5,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0338 : BasePool := (.node gPool5p66_pool66_part_0336
    gPool5p66_pool66_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0339 : BasePool := (.node gPool5p66_pool66_part_0335
    gPool5p66_pool66_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0340 : BasePool := (.leaf ⟨((-5993, -2374, 1190), (-1274,
    -7, -6430), (2330, -6110, -455)),
    4, 1, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0341 : BasePool := (.leaf ⟨((5815, 1070, -2830), (-146,
    -6025, -2578), (-3022, 2350, -5321)), 4,
    2, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0342 : BasePool := (.node gPool5p66_pool66_part_0340
    gPool5p66_pool66_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0343 : BasePool := (.leaf ⟨((4585, -2506, -3958), (-4570,
    -1175, -4550), (1030, 5942, -2569)),
    4, 5, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0344 : BasePool := (.leaf ⟨((4519, -1358, -4550), (4690,
    295, 4570), (-742, -6406, 1175)), 1, 1, 9,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0345 : BasePool := (.node gPool5p66_pool66_part_0343
    gPool5p66_pool66_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0346 : BasePool := (.node gPool5p66_pool66_part_0342
    gPool5p66_pool66_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0347 : BasePool := (.node gPool5p66_pool66_part_0339
    gPool5p66_pool66_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0348 : BasePool := (.node gPool5p66_pool66_part_0332
    gPool5p66_pool66_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0349 : BasePool := (.leaf ⟨((-3865, -4270, -3130),
    (-5102,
    4039, 790),
    (1414, 2902, -5705)), 1, 1, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0350 : BasePool := (.leaf ⟨((-313, -2290, 6134), (-6190,
    2105, 470), (-2134,
    -5770, -2263)), 1, 3, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0351 : BasePool := (.node gPool5p66_pool66_part_0349
    gPool5p66_pool66_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0352 : BasePool := (.leaf ⟨((4105, 3934, 3262), (-2030,
    5095, -3590),
    (-4690, 1238, 4409)), 1, 5, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0353 : BasePool := (.leaf ⟨((4135, 1342, 4906), (-1870,
    6281, -142), (-4730,
    -1310, 4345)), 1, 5, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0354 : BasePool := (.node gPool5p66_pool66_part_0352
    gPool5p66_pool66_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0355 : BasePool := (.node gPool5p66_pool66_part_0351
    gPool5p66_pool66_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0356 : BasePool := (.leaf ⟨((6505, -338, -734), (610,
    5959,
    2662),
    (530, -2710, 5945)), 1, 5, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0357 : BasePool := (.leaf ⟨((-2855, 2662, 5266), (5210,
    -1609, 3638), (2770,
    5770, -1415)), 1, 5, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0358 : BasePool := (.node gPool5p66_pool66_part_0356
    gPool5p66_pool66_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0359 : BasePool := (.leaf ⟨((-5945, -1850, -2050), (-250,
    5207, -3974),
    (2750, -3526, -4793)), 2, 5, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0360 : BasePool := (.leaf ⟨((-4825, -3746, 2378), (-4430,
    4265, -2270),
    (-250, -3278, -5671)), 3, 6, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0361 : BasePool := (.node gPool5p66_pool66_part_0359
    gPool5p66_pool66_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0362 : BasePool := (.node gPool5p66_pool66_part_0358
    gPool5p66_pool66_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0363 : BasePool := (.node gPool5p66_pool66_part_0355
    gPool5p66_pool66_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0364 : BasePool := (.leaf ⟨((-4105, -2030, 4690),
    (3934, -5095, 1238), (3262, 3590, 4409)), 4, 3, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0365 : BasePool := (.leaf ⟨((-4745, -4090, -1930),
    (-4310, 4937, 134), (1370, 1366, -6263)), 4, 6, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0366 : BasePool := (.node gPool5p66_pool66_part_0364
    gPool5p66_pool66_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0367 : BasePool := (.leaf ⟨((-2857, 5074, -3010),
    (5074, 407, -4130), (-3010, -4130, -4105)), 3, 1, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0368 : BasePool := (.leaf ⟨((-4585, -3098, -3514),
    (4570, -4039, -2402), (-1030, -4130, 4985)), 3, 5, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0369 : BasePool := (.node gPool5p66_pool66_part_0367
    gPool5p66_pool66_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0370 : BasePool := (.node gPool5p66_pool66_part_0366
    gPool5p66_pool66_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0371 : BasePool := (.leaf ⟨((-6089,
    1498, -1910), (-1030, -6265, -1630), (-2198, -1214, 6055)), 1, 1, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0372 : BasePool := (.leaf ⟨((4345,
    1510, -4670), (4730, -2953, 3446), (-1310, -5654, -3047)), 1, 5, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0373 : BasePool := (.node gPool5p66_pool66_part_0371
    gPool5p66_pool66_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0374 : BasePool := (.leaf ⟨((-2345, -3370, -5110), (-790,
    5593, -3326), (6070, -574, -2407)), 4, 5, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0375 : BasePool := (.leaf ⟨((1945, 6098, -1414), (-610,
    -1289, -6398), (-6230, 2030, 185)), 4, 6, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0376 : BasePool := (.node gPool5p66_pool66_part_0374
    gPool5p66_pool66_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0377 : BasePool := (.node gPool5p66_pool66_part_0373
    gPool5p66_pool66_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0378 : BasePool := (.node gPool5p66_pool66_part_0370
    gPool5p66_pool66_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0379 : BasePool := (.node gPool5p66_pool66_part_0363
    gPool5p66_pool66_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0380 : BasePool := (.node gPool5p66_pool66_part_0348
    gPool5p66_pool66_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0381 : BasePool := (.node gPool5p66_pool66_part_0317
    gPool5p66_pool66_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0382 : BasePool := (.leaf ⟨((6365, -1520, -380), (-1216,
    -5795, 2812), (-988,
    -2660, -5909)), 4, 2, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0383 : BasePool := (.leaf ⟨((-985, 370, -6470), (6070,
    2345,
    -790), (2270, -6110,
    -695)), 4, 0, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0384 : BasePool := (.node gPool5p66_pool66_part_0382
    gPool5p66_pool66_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0385 : BasePool := (.leaf ⟨((695, 2270, 6110), (-4514,
    -4265, 2098), (4702, -4430,
    1111)), 1, 2, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0386 : BasePool := (.leaf ⟨((-5977, -1190, 2414), (-1190,
    -4105, -4970), (2414, -4970,
    3527)), 3, 2, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0387 : BasePool := (.node gPool5p66_pool66_part_0385
    gPool5p66_pool66_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0388 : BasePool := (.node gPool5p66_pool66_part_0384
    gPool5p66_pool66_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0389 : BasePool := (.leaf ⟨((-5305, 2350, 3050), (-2350,
    2137, -5734),
    (-3050, -5734, -887)), 3, 5, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0390 : BasePool := (.leaf ⟨((-455, -6430, -1190), (-6110,
    -7, 2374),
    (-2330, 1274, -5993)), 3, 5, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0391 : BasePool := (.node gPool5p66_pool66_part_0389
    gPool5p66_pool66_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0392 : BasePool := (.leaf ⟨((1399, 6110, -1918), (-4382,
    2345,
    4274), (4670, 370, 4585)), 4, 2, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0393 : BasePool := (.leaf ⟨((2695, -550, -5950), (-2890,
    5593, -1826),
    (5230, 3374, 2057)), 4, 5, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0394 : BasePool := (.node gPool5p66_pool66_part_0392
    gPool5p66_pool66_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0395 : BasePool := (.node gPool5p66_pool66_part_0391
    gPool5p66_pool66_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0396 : BasePool := (.node gPool5p66_pool66_part_0388
    gPool5p66_pool66_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0397 : BasePool := (.leaf ⟨((-953, -4310, -4846),
    (-6470, 295, 1010), (-446, 4930, -4297)), 2, 3, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0398 : BasePool := (.leaf ⟨((5255, 502, -3886), (-2710,
    5161, -2998), (2830, 4010, 4345)), 3, 6, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0399 : BasePool := (.node gPool5p66_pool66_part_0397
    gPool5p66_pool66_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0400 : BasePool := (.leaf ⟨((-2695, -5918, 826), (-5090,
    1799, -3718), (3130, -2170, -5335)), 4, 5, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0401 : BasePool := (.leaf ⟨((2537, -6034, 350), (1666,
    1063,
    6250), (-5810, -2330, 1945)), 1, 1, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0402 : BasePool := (.node gPool5p66_pool66_part_0400
    gPool5p66_pool66_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0403 : BasePool := (.node gPool5p66_pool66_part_0399
    gPool5p66_pool66_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0404 : BasePool := (.leaf ⟨((5945, 250, -2750),
    (-1850, 5207, -3526), (2050, 3974, 4793)), 4, 6, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0405 : BasePool := (.leaf ⟨((-5595, 1080, 3240), (1080,
    6459, -288), (-3240, 288, -5691)), 0, 5, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0406 : BasePool := (.node gPool5p66_pool66_part_0404
    gPool5p66_pool66_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0407 : BasePool := (.leaf ⟨((5355, -60, -3780), (3780,
    189, 5352), (60, -6552, 189)), 0, 5, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0408 : BasePool := (.leaf ⟨((3367, 4906, -2750), (-1606,
    -2233,
    -5950), (-5390, 3730, 55)), 1, 1, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0409 : BasePool := (.node gPool5p66_pool66_part_0407
    gPool5p66_pool66_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0410 : BasePool := (.node gPool5p66_pool66_part_0406
    gPool5p66_pool66_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0411 : BasePool := (.node gPool5p66_pool66_part_0403
    gPool5p66_pool66_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0412 : BasePool := (.node gPool5p66_pool66_part_0396
    gPool5p66_pool66_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0413 : BasePool := (.leaf ⟨((-4535,
    -4730, -170), (-4198, 3911, 3170), (-2186, 2302, -5735)), 1, 1, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0414 : BasePool := (.leaf ⟨((-6377, 910,
    -1214), (1490, 4745, -4270), (286, -4430, -4823)), 1, 3, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0415 : BasePool := (.node gPool5p66_pool66_part_0413
    gPool5p66_pool66_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0416 : BasePool := (.leaf ⟨((-905,
    -6410, 1030), (6278, -1129, -1510), (1654, 778, 6295)), 1, 4, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0417 : BasePool := (.leaf ⟨((-5945, 1450,
    2350), (-250, 5273, -3886), (-2750, -3614, -4727)), 1, 5, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0418 : BasePool := (.node gPool5p66_pool66_part_0416
    gPool5p66_pool66_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0419 : BasePool := (.node gPool5p66_pool66_part_0415
    gPool5p66_pool66_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0420 : BasePool := (.leaf ⟨((-4745, 4090, 1930), (4310,
    4937, 134), (-1370, 1366, -6263)), 1, 6, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0421 : BasePool := (.leaf ⟨((6263,
    -1366, -1370), (-134, -4937, 4310), (-1930, -4090, -4745)), 2, 1, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0422 : BasePool := (.node gPool5p66_pool66_part_0420
    gPool5p66_pool66_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0423 : BasePool := (.leaf ⟨((-5881, 842, 2770), (1930,
    5815,
    2330), (-2158, 2906, -5465)), 2, 1, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0424 : BasePool := (.leaf ⟨((553,
    4690, -4546), (6530, -295, 490), (146, -4570, -4697)), 2, 2, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0425 : BasePool := (.node gPool5p66_pool66_part_0423
    gPool5p66_pool66_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0426 : BasePool := (.node gPool5p66_pool66_part_0422
    gPool5p66_pool66_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0427 : BasePool := (.node gPool5p66_pool66_part_0419
    gPool5p66_pool66_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0428 : BasePool := (.leaf ⟨((4873, 4150, -1414), (-1210,
    3305, 5530), (4214, -3850, 3223)), 2, 3, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0429 : BasePool := (.leaf ⟨((-2137, -5734, 2350), (5734,
    -887, 3050), (-2350, 3050, 5305)), 2, 4, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0430 : BasePool := (.node gPool5p66_pool66_part_0428
    gPool5p66_pool66_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0431 : BasePool := (.leaf ⟨((3095, 5762, -434), (3710,
    -2359, -4862), (-4430, 2050, -4375)), 2, 5, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0432 : BasePool := (.leaf ⟨((5255, 1570, 3590), (-3394,
    4825, 2858), (-1958, -4150, 4681)), 3, 2, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0433 : BasePool := (.node gPool5p66_pool66_part_0431
    gPool5p66_pool66_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0434 : BasePool := (.node gPool5p66_pool66_part_0430
    gPool5p66_pool66_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0435 : BasePool := (.leaf ⟨((-4889, -3430, -2702),
    (-4298,
    3065, 3886), (-770, 4670, -4535)), 3, 2,
    18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0436 : BasePool := (.leaf ⟨((-5623, 2350, 2414), (-1010,
    3305, -5570), (-3214, -5150, -2473)), 3, 3, 3,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0437 : BasePool := (.node gPool5p66_pool66_part_0435
    gPool5p66_pool66_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0438 : BasePool := (.leaf ⟨((5465, 2770, 2330), (-3394,
    2455, 5042), (1258, -5410, 3481)), 3, 3, 5,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0439 : BasePool := (.leaf ⟨((6439, 1070, -602), (-302,
    -1735, -6314), (-1190, 6230, -1655)), 3, 3, 12,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0440 : BasePool := (.node gPool5p66_pool66_part_0438
    gPool5p66_pool66_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0441 : BasePool := (.node gPool5p66_pool66_part_0437
    gPool5p66_pool66_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0442 : BasePool := (.node gPool5p66_pool66_part_0434
    gPool5p66_pool66_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0443 : BasePool := (.node gPool5p66_pool66_part_0427
    gPool5p66_pool66_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0444 : BasePool := (.node gPool5p66_pool66_part_0412
    gPool5p66_pool66_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0445 : BasePool := (.leaf ⟨((-5095, 3934, 1238), (-2030,
    -4105,
    4690), (3590, 3262, 4409)), 3, 6, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0446 : BasePool := (.leaf ⟨((-6455, 1118, 226), (-1010,
    -4999, -4118),
    (-530, -4090, 5095)), 3, 6, 20, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0447 : BasePool := (.node gPool5p66_pool66_part_0445
    gPool5p66_pool66_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0448 : BasePool := (.leaf ⟨((-3415, -4970, -2570),
    (-2918,
    4151,
    -4150), (4774, -1018, -4375)), 4, 1, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0449 : BasePool := (.leaf ⟨((-4087, 2434, 4510), (-3166,
    3337,
    -4670), (-4030, -5090, -905)), 4, 1, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0450 : BasePool := (.node gPool5p66_pool66_part_0448
    gPool5p66_pool66_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0451 : BasePool := (.node gPool5p66_pool66_part_0447
    gPool5p66_pool66_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0452 : BasePool := (.leaf ⟨((-3193, -3626, -4430),
    (-5174, -343, 4010), (-2450, 5450, -2695)), 4, 4, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0453 : BasePool := (.leaf ⟨((6343, 926, 1370), (674,
    -6407, 1210), (1510, -1030, -6295)), 4, 4, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0454 : BasePool := (.node gPool5p66_pool66_part_0452
    gPool5p66_pool66_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0455 : BasePool := (.leaf ⟨((-5095, -3890, -1370),
    (3778, -3529, -4030), (1654, -3922, 4985)), 4, 4, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0456 : BasePool := (.leaf ⟨((-6185, 1694, 1358),
    (-770, -5545, 3410), (2030, 3058, 5431)), 4, 6, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0457 : BasePool := (.node gPool5p66_pool66_part_0455
    gPool5p66_pool66_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0458 : BasePool := (.node gPool5p66_pool66_part_0454
    gPool5p66_pool66_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0459 : BasePool := (.node gPool5p66_pool66_part_0451
    gPool5p66_pool66_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0460 : BasePool := (.leaf ⟨((5705, -2030, -2510), (610,
    -4327, 4886), (-3170, -4486, -3577)), 4, 6, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0461 : BasePool := (.leaf ⟨((4055, -50, -5150), (-1490,
    6263, -1234), (4930, 1934, 3863)), 4, 6, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0462 : BasePool := (.node gPool5p66_pool66_part_0460
    gPool5p66_pool66_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0463 : BasePool := (.leaf ⟨((2935, -5234, 2638), (1630,
    -2105, -5990), (5630, 3338, 359)), 1, 5, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0464 : BasePool := (.leaf ⟨((4999,
    4030, -1318), (2882, -1735, 5626), (3110, -4870, -3095)), 2, 2, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0465 : BasePool := (.node gPool5p66_pool66_part_0463
    gPool5p66_pool66_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0466 : BasePool := (.node gPool5p66_pool66_part_0462
    gPool5p66_pool66_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0467 : BasePool := (.leaf ⟨((-359, -5990, -2638), (-3338,
    -2105, 5234), (-5630, 1630, -2935)), 2, 3, 20, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0468 : BasePool := (.leaf ⟨((5401, 182, 3710), (490,
    6455,
    -1030), (-3682, 1126, 5305)), 4, 4, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0469 : BasePool := (.node gPool5p66_pool66_part_0467
    gPool5p66_pool66_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0470 : BasePool := (.leaf ⟨((1511, 6202, -1490), (4970,
    -185, 4270), (3998, -2114, -4745)), 4, 4, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0471 : BasePool := (.leaf ⟨((215,
    -6470, 1030), (-4342, 631, 4870), (-4906, -842, -4265)), 4, 4, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0472 : BasePool := (.node gPool5p66_pool66_part_0470
    gPool5p66_pool66_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0473 : BasePool := (.node gPool5p66_pool66_part_0469
    gPool5p66_pool66_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0474 : BasePool := (.node gPool5p66_pool66_part_0466
    gPool5p66_pool66_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0475 : BasePool := (.node gPool5p66_pool66_part_0459
    gPool5p66_pool66_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0476 : BasePool := (.leaf ⟨((-6505, -530, 610), (-530,
    -937,
    -6466), (610, -6466, 887)), 4, 5, 12,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0477 : BasePool := (.leaf ⟨((-3305, 350, -5650), (-4690,
    -3833, 2506), (-3170, 5306, 2183)), 4, 5, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0478 : BasePool := (.node gPool5p66_pool66_part_0476
    gPool5p66_pool66_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0479 : BasePool := (.leaf ⟨((2519, -2458, -5530), (5110,
    -2345, 3370), (-3242, -5606, 1015)), 1, 1, 14,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0480 : BasePool := (.leaf ⟨((233, -3694, -5410), (-4594,
    3767, -2770), (4670, 3890, -2455)), 1, 4, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0481 : BasePool := (.node gPool5p66_pool66_part_0479
    gPool5p66_pool66_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0482 : BasePool := (.node gPool5p66_pool66_part_0478
    gPool5p66_pool66_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0483 : BasePool := (.leaf ⟨((-1241, 1538, -6250), (4930,
    -3865, -1930), (-4138, -5066, -425)), 4,
    4, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0484 : BasePool := (.leaf ⟨((-5977, -2414, -1190), (2414,
    -3527, -4970), (1190, -4970, 4105)), 4, 4,
    13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0485 : BasePool := (.node gPool5p66_pool66_part_0483
    gPool5p66_pool66_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0486 : BasePool := (.leaf ⟨((-5705, -2170, 2390), (-790,
    -3767, -5306), (3130, -4906, 3017)), 4,
    5, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0487 : BasePool := (.leaf ⟨((6391, 1138, -910), (1310,
    -2695, 5830), (638, -5866, -2855)), 2, 1, 11,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0488 : BasePool := (.node gPool5p66_pool66_part_0486
    gPool5p66_pool66_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0489 : BasePool := (.node gPool5p66_pool66_part_0485
    gPool5p66_pool66_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0490 : BasePool := (.node gPool5p66_pool66_part_0482
    gPool5p66_pool66_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0491 : BasePool := (.leaf ⟨((6553, -146, -70), (146,
    4103,
    5110), (-70, -5110,
    4105)), 2, 1, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0492 : BasePool := (.leaf ⟨((2695, -3130, 5090), (826,
    -5335, -3718), (5918, 2170,
    -1799)), 4, 3, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0493 : BasePool := (.node gPool5p66_pool66_part_0491
    gPool5p66_pool66_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0494 : BasePool := (.leaf ⟨((-1895, -2722, 5654), (5090,
    -4121, -278), (3670,
    4310, 3305)), 4, 5, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0495 : BasePool := (.leaf ⟨((215, 4342, 4906), (6470,
    631,
    -842), (-1030, 4870,
    -4265)), 4, 5, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0496 : BasePool := (.node gPool5p66_pool66_part_0494
    gPool5p66_pool66_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0497 : BasePool := (.node gPool5p66_pool66_part_0493
    gPool5p66_pool66_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0498 : BasePool := (.leaf ⟨((-41, 4730, -4538), (-2662,
    4135, 4334),
    (5990, 1870, 1895)), 3, 2, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0499 : BasePool := (.leaf ⟨((-1225, -6350, -1070),
    (-1922,
    -679, 6230),
    (-6146, 1478, -1735)), 4, 4, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0500 : BasePool := (.node gPool5p66_pool66_part_0498
    gPool5p66_pool66_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0501 : BasePool := (.leaf ⟨((-6377, -286, 1490), (-1214,
    4823,
    -4270), (-910, -4430, -4745)), 4, 1, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0502 : BasePool := (.leaf ⟨((-121, 5522, 3530), (-6350,
    775,
    -1430), (-1622, -3446, 5335)), 1, 1, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0503 : BasePool := (.node gPool5p66_pool66_part_0501
    gPool5p66_pool66_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0504 : BasePool := (.node gPool5p66_pool66_part_0500
    gPool5p66_pool66_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0505 : BasePool := (.node gPool5p66_pool66_part_0497
    gPool5p66_pool66_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0506 : BasePool := (.node gPool5p66_pool66_part_0490
    gPool5p66_pool66_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0507 : BasePool := (.node gPool5p66_pool66_part_0475
    gPool5p66_pool66_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0508 : BasePool := (.node gPool5p66_pool66_part_0444
    gPool5p66_pool66_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0509 : BasePool := (.node gPool5p66_pool66_part_0381
    gPool5p66_pool66_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p66_pool66_part_0510 : BasePool := (.node gPool5p66_pool66_part_0254
    gPool5p66_pool66_part_0509)

/-- Generated certificate root. -/
noncomputable def pool66 : BasePool := gPool5p66_pool66_part_0510

theorem pool66_ok : poolValid 19 23 dirs19 dirs23 pool66 = true := by
  decide +kernel

end Sun273568.Quad.Geo5
