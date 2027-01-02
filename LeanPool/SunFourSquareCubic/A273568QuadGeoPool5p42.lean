/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable5

/-! # Quad Geo Pool5p42 -/

@[expose] public section

namespace Sun273568.Quad.Geo5
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool42` for the quad geo pool5p42 case. -/
noncomputable abbrev gPool5p42_pool42Part0000 : BasePool := (.leaf ⟨((4615, 2686, 3802), (-4030,
    4985, 1370), (-2330, -3302, 5161)), 1, 6, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0001 : BasePool := (.leaf ⟨((-3575, -4430, -3250),
    (-3050,
    -1625, 5570), (-4570, 4550, -1175)), 2, 0, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0002 : BasePool := (.node gPool5p42_pool42Part0000
    gPool5p42_pool42Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0003 : BasePool := (.leaf ⟨((-905, -1030, 6410),
    (4030, 4985, 1370), (-5090, 4130, -55)), 4, 0, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0004 : BasePool := (.leaf ⟨((985, -4430, 4730), (-5830,
    -2695, -1310), (2830, -4010, -4345)), 2, 0, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0005 : BasePool := (.node gPool5p42_pool42Part0003
    gPool5p42_pool42Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0006 : BasePool := (.node gPool5p42_pool42Part0002
    gPool5p42_pool42Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0007 : BasePool := (.leaf ⟨((-55, 5090,
    -4130), (6410, 905, 1030), (1370, -4030, -4985)), 2, 0, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0008 : BasePool := (.leaf ⟨((357, -5040, -4176),
    (4176, -3045, 4032), (-5040, -2880, 3045)), 0, 3, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0009 : BasePool := (.node gPool5p42_pool42Part0007
    gPool5p42_pool42Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0010 : BasePool := (.leaf ⟨((-6525, 600, -180),
    (-216, -387, 6540), (588, 6516, 405)), 0, 4, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0011 : BasePool := (.leaf ⟨((-5445, -600, 3600), (3240,
    -3771, 4272), (1680, 5328, 3429)), 0, 5, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0012 : BasePool := (.node gPool5p42_pool42Part0010
    gPool5p42_pool42Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0013 : BasePool := (.node gPool5p42_pool42Part0009
    gPool5p42_pool42Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0014 : BasePool := (.node gPool5p42_pool42Part0006
    gPool5p42_pool42Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0015 : BasePool := (.leaf ⟨((2205, -972,
    -6096), (2220, 6165, -180), (5760, -2004, 2403)), 0, 5, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0016 : BasePool := (.leaf ⟨((-6169, 842, -2050),
    (1370, 6215, -1570), (1742, -1906, -6025)), 1, 4, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0017 : BasePool := (.node gPool5p42_pool42Part0015
    gPool5p42_pool42Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0018 : BasePool := (.leaf ⟨((-3655, 2690, 4730),
    (1570, 5977, -2186), (-5210, -86, -3977)), 1, 6, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0019 : BasePool := (.leaf ⟨((-3065, 4702, -3386), (5630,
    1511, -2998), (-1370, -4310, -4745)), 1, 6, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0020 : BasePool := (.node gPool5p42_pool42Part0018
    gPool5p42_pool42Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0021 : BasePool := (.node gPool5p42_pool42Part0017
    gPool5p42_pool42Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0022 : BasePool := (.leaf ⟨((-4697, 490,
    -4546), (-4570, -295, 4690), (146, 6530, 553)), 2, 2, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0023 : BasePool := (.leaf ⟨((-457, 5630, -3326),
    (-4990, -2455, -3470), (-4226, 2290, 4457)), 2, 2, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0024 : BasePool := (.node gPool5p42_pool42Part0022
    gPool5p42_pool42Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0025 : BasePool := (.leaf ⟨((3193, 4510,
    -3526), (4510, 505, 4730), (3526, -4730, -2857)), 2, 2, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0026 : BasePool := (.leaf ⟨((5047, -2510, -3346),
    (-2050, -6055, 1450), (-3646, -70, -5447)), 2, 3, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0027 : BasePool := (.node gPool5p42_pool42Part0025
    gPool5p42_pool42Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0028 : BasePool := (.node gPool5p42_pool42Part0024
    gPool5p42_pool42Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0029 : BasePool := (.node gPool5p42_pool42Part0021
    gPool5p42_pool42Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0030 : BasePool := (.node gPool5p42_pool42Part0014
    gPool5p42_pool42Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0031 : BasePool := (.leaf ⟨((-3415, 2570, -4970), (-4138,
    2759, 4270), (3766, 5362, 185)), 2, 4, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0032 : BasePool := (.leaf ⟨((-185, -4970, -4270), (-6202,
    1511, -1490), (2114, 3998, -4745)), 2, 4, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0033 : BasePool := (.node gPool5p42_pool42Part0031
    gPool5p42_pool42Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0034 : BasePool := (.leaf ⟨((3575, -3250, -4430), (302,
    -5161, 4030), (-5486, -2402, -2665)), 2, 4, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0035 : BasePool := (.leaf ⟨((5945, -2710, -530), (-2662,
    -5959, 610), (-734, -338, -6505)), 2, 4, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0036 : BasePool := (.node gPool5p42_pool42Part0034
    gPool5p42_pool42Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0037 : BasePool := (.node gPool5p42_pool42Part0033
    gPool5p42_pool42Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0038 : BasePool := (.leaf ⟨((-4937, -2834, -3250),
    (-1534,
    -3463, 5350), (-4030, 4790, 1945)), 2, 4, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0039 : BasePool := (.leaf ⟨((-3479, -3578, 4250), (5450,
    -1225, 3430), (-1078, 5354, 3625)), 2, 4, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0040 : BasePool := (.node gPool5p42_pool42Part0038
    gPool5p42_pool42Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0041 : BasePool := (.leaf ⟨((5465, -2330, 2770), (-1258,
    3481, 5410), (-3394, -5042, 2455)), 4, 1, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0042 : BasePool := (.leaf ⟨((2695, -2890, -5230), (-5558,
    -3319, -1030), (-2194, 4858, -3815)), 4, 1, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0043 : BasePool := (.node gPool5p42_pool42Part0041
    gPool5p42_pool42Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0044 : BasePool := (.node gPool5p42_pool42Part0040
    gPool5p42_pool42Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0045 : BasePool := (.node gPool5p42_pool42Part0037
    gPool5p42_pool42Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0046 : BasePool := (.leaf ⟨((-1511, 602, 6350), (-2170,
    -6185, 70), (5998, -2086, 1625)), 4, 1, 16,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0047 : BasePool := (.leaf ⟨((-4697, -3490, 2954), (3410,
    -5495, -1070), (3046, 770, 5753)), 4, 2, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0048 : BasePool := (.node gPool5p42_pool42Part0046
    gPool5p42_pool42Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0049 : BasePool := (.leaf ⟨((3575, 4570, -3050), (1594,
    -4345, -4642), (-5258, 1790, -3481)), 4, 3, 11,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0050 : BasePool := (.leaf ⟨((-6215, 2030, 470), (-434,
    185,
    -6538), (-2038, -6230, -41)), 4, 3, 19, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0051 : BasePool := (.node gPool5p42_pool42Part0049
    gPool5p42_pool42Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0052 : BasePool := (.node gPool5p42_pool42Part0048
    gPool5p42_pool42Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0053 : BasePool := (.leaf ⟨((3575, -302, -5486), (-3250,
    5161, -2402), (4430, 4030, 2665)), 4, 5,
    13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0054 : BasePool := (.leaf ⟨((1945, -3250, -5350), (-4030,
    -4937, 1534), (-4790, 2834, -3463)), 4, 5, 14,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0055 : BasePool := (.node gPool5p42_pool42Part0053
    gPool5p42_pool42Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0056 : BasePool := (.leaf ⟨((-4615, -554, -4622), (1430,
    6025, -2150), (4430, -2522, -4121)), 4, 5,
    18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0057 : BasePool := (.leaf ⟨((4055, -4090, 3130), (-1490,
    -4745, -4270), (4930, 1930, -3865)), 2, 0, 12,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0058 : BasePool := (.node gPool5p42_pool42Part0056
    gPool5p42_pool42Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0059 : BasePool := (.node gPool5p42_pool42Part0055
    gPool5p42_pool42Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0060 : BasePool := (.node gPool5p42_pool42Part0052
    gPool5p42_pool42Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0061 : BasePool := (.node gPool5p42_pool42Part0045
    gPool5p42_pool42Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0062 : BasePool := (.node gPool5p42_pool42Part0030
    gPool5p42_pool42Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0063 : BasePool := (.leaf ⟨((5495, 770, -3490), (-1070,
    -5753,
    -2954), (-3410, 3046, -4697)), 1, 5, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0064 : BasePool := (.leaf ⟨((-5161, 4010, 502), (-2998,
    -4345,
    3886), (2710, 2830, 5255)), 2, 2, 19, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0065 : BasePool := (.node gPool5p42_pool42Part0063
    gPool5p42_pool42Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0066 : BasePool := (.leaf ⟨((-3943, -1070, -5126), (3410,
    4345,
    -3530), (3974, -4790, -2057)), 4, 3, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0067 : BasePool := (.leaf ⟨((2695, 5230, 2890), (3130,
    1465,
    -5570),
    (-5090, 3670, -1895)), 1, 0, 19, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0068 : BasePool := (.node gPool5p42_pool42Part0066
    gPool5p42_pool42Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0069 : BasePool := (.node gPool5p42_pool42Part0065
    gPool5p42_pool42Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0070 : BasePool := (.leaf ⟨((1655, 6230, 1190), (-1190,
    1513, -6266), (-6230, 1366, 1513)), 1, 5, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0071 : BasePool := (.leaf ⟨((6025, 2582, 26), (250, -649,
    6518),
    (2570, -5990, -695)), 4, 5, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0072 : BasePool := (.node gPool5p42_pool42Part0070
    gPool5p42_pool42Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0073 : BasePool := (.leaf ⟨((2695, 5450, 2450), (4010,
    343,
    -5174),
    (-4430, 3626, -3193)), 4, 6, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0074 : BasePool := (.leaf ⟨((-1895, 4810, -4030), (6110,
    455, -2330), (-1430,
    -4430, -4615)), 2, 0, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0075 : BasePool := (.node gPool5p42_pool42Part0073
    gPool5p42_pool42Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0076 : BasePool := (.node gPool5p42_pool42Part0072
    gPool5p42_pool42Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0077 : BasePool := (.node gPool5p42_pool42Part0069
    gPool5p42_pool42Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0078 : BasePool := (.leaf ⟨((-2935, 5630, 1630), (-5770,
    -2455, -1910), (-1030, -2290, 6055)), 2, 0, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0079 : BasePool := (.leaf ⟨((1049, -82, 6470), (-1790,
    6295,
    370), (-6218, -1826, 985)), 1, 4, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0080 : BasePool := (.node gPool5p42_pool42Part0078
    gPool5p42_pool42Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0081 : BasePool := (.leaf ⟨((-3305, -4730, 3110), (3274,
    -4535, -3418), (4618, -170, 4649)), 2, 2, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0082 : BasePool := (.leaf ⟨((-3325, -5320, -1900),
    (-5624,
    3325, 532), (532, 1900, -6251)), 1, 3, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0083 : BasePool := (.node gPool5p42_pool42Part0081
    gPool5p42_pool42Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0084 : BasePool := (.node gPool5p42_pool42Part0080
    gPool5p42_pool42Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0085 : BasePool := (.leaf ⟨((-1955, -5888, 2116),
    (3680, -2875, -4600), (5060, -184, 4163)), 1, 5, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0086 : BasePool := (.leaf ⟨((-3747, 4860, 2304), (3996,
    4395, -2772), (-3600, -180, -5475)), 0, 2, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0087 : BasePool := (.node gPool5p42_pool42Part0085
    gPool5p42_pool42Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0088 : BasePool := (.leaf ⟨((-2235, 3096, 5328),
    (-6120, -453, -2304), (-720, -5760, 3045)), 0, 5, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0089 : BasePool := (.leaf ⟨((-4793, 2050, -3974),
    (2750, 5945, -250), (3526, -1850, -5207)), 1, 2, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0090 : BasePool := (.node gPool5p42_pool42Part0088
    gPool5p42_pool42Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0091 : BasePool := (.node gPool5p42_pool42Part0087
    gPool5p42_pool42Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0092 : BasePool := (.node gPool5p42_pool42Part0084
    gPool5p42_pool42Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0093 : BasePool := (.node gPool5p42_pool42Part0077
    gPool5p42_pool42Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0094 : BasePool := (.leaf ⟨((5495, 3410, 1070), (-3490,
    4697, 2954), (770, -3046, 5753)), 1, 6, 20, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0095 : BasePool := (.leaf ⟨((-6391, -1310, -638), (1138,
    -2695, -5866), (910, -5830, 2855)), 4, 2, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0096 : BasePool := (.node gPool5p42_pool42Part0094
    gPool5p42_pool42Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0097 : BasePool := (.leaf ⟨((-1219, -4600, 4508), (-6440,
    805, -920), (92, -4600, -4669)), 1, 2, 20, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0098 : BasePool := (.leaf ⟨((5949, -2532, -1080), (-2268,
    -3051, -5340), (1560, 5220, -3645)), 0, 4, 20, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0099 : BasePool := (.node gPool5p42_pool42Part0097
    gPool5p42_pool42Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0100 : BasePool := (.node gPool5p42_pool42Part0096
    gPool5p42_pool42Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0101 : BasePool := (.leaf ⟨((3575, -3050, 4570), (-4430,
    1625, 4550), (-3250, -5570, -1175)), 4, 0, 10,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0102 : BasePool := (.leaf ⟨((-1749, 468, -6300), (-5868,
    2301, 1800), (2340, 6120, -195)), 0, 1, 20, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0103 : BasePool := (.node gPool5p42_pool42Part0101
    gPool5p42_pool42Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0104 : BasePool := (.leaf ⟨((3435, -1980, 5220), (4356,
    -2883, -3960), (3492, 5544, -195)), 0, 4, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0105 : BasePool := (.leaf ⟨((-4989, 2952, 3060), (4248,
    3261, 3780), (180, 4860, -4395)), 0, 4, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0106 : BasePool := (.node gPool5p42_pool42Part0104
    gPool5p42_pool42Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0107 : BasePool := (.node gPool5p42_pool42Part0103
    gPool5p42_pool42Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0108 : BasePool := (.node gPool5p42_pool42Part0100
    gPool5p42_pool42Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0109 : BasePool := (.leaf ⟨((-3017, 2194, -5390), (1394,
    6167, 1730), (5650, -350, -3305)),
    1, 1, 20, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0110 : BasePool := (.leaf ⟨((-2633, 4090, -4394), (-5990,
    -2105, 1630), (-394, 4670, 4583)), 1, 2,
    10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0111 : BasePool := (.node gPool5p42_pool42Part0109
    gPool5p42_pool42Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0112 : BasePool := (.leaf ⟨((-6455, -530, -1010), (-226,
    -5095, 4118), (-1118, 4090, 4999)), 1,
    3, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0113 : BasePool := (.leaf ⟨((-1415, -3638, 5266), (5770,
    1609, 2662), (-2770, 5210, 2855)), 1, 5, 2,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0114 : BasePool := (.node gPool5p42_pool42Part0112
    gPool5p42_pool42Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0115 : BasePool := (.node gPool5p42_pool42Part0111
    gPool5p42_pool42Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0116 : BasePool := (.leaf ⟨((-3815, 4306, 3142), (4130,
    -55,
    5090), (3370, 4942, -2681)), 1,
    6, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0117 : BasePool := (.leaf ⟨((5447, -1450, 3346), (-70,
    -6055, -2510), (3646, 2050, -5047)), 2, 2, 2,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0118 : BasePool := (.node gPool5p42_pool42Part0116
    gPool5p42_pool42Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0119 : BasePool := (.leaf ⟨((-167, 6550, 194), (-5770,
    -55,
    -3110), (-3106, -250, 5767)), 2, 2, 3,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0120 : BasePool := (.leaf ⟨((-5977, 2690, -86), (1570,
    3655,
    5210), (2186, 4730, -3977)), 2, 2, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0121 : BasePool := (.node gPool5p42_pool42Part0119
    gPool5p42_pool42Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0122 : BasePool := (.node gPool5p42_pool42Part0118
    gPool5p42_pool42Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0123 : BasePool := (.node gPool5p42_pool42Part0115
    gPool5p42_pool42Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0124 : BasePool := (.node gPool5p42_pool42Part0108
    gPool5p42_pool42Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0125 : BasePool := (.node gPool5p42_pool42Part0093
    gPool5p42_pool42Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0126 : BasePool := (.node gPool5p42_pool42Part0062
    gPool5p42_pool42Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0127 : BasePool := (.leaf ⟨((-6119, 1342, -1930), (-2350,
    -3625, 4930),
    (-58, 5294, 3865)), 2, 4, 20, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0128 : BasePool := (.leaf ⟨((-5545, -3190, -1430),
    (-2662,
    5591, -2150),
    (2266, -1238, -6025)), 2, 4, 20, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0129 : BasePool := (.node gPool5p42_pool42Part0127
    gPool5p42_pool42Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0130 : BasePool := (.leaf ⟨((-4615, 2330, -4030), (-4430,
    -455,
    4810), (1430, 6110, 1895)), 1, 0, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0131 : BasePool := (.leaf ⟨((2407, -3326, 5110), (574,
    5593,
    3370),
    (-6070, -790, 2345)), 1, 4, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0132 : BasePool := (.node gPool5p42_pool42Part0130
    gPool5p42_pool42Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0133 : BasePool := (.node gPool5p42_pool42Part0129
    gPool5p42_pool42Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0134 : BasePool := (.leaf ⟨((-5095, -4090, 530), (-2290,
    2105, -5770), (3430, -4670, -3065)), 1, 0, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0135 : BasePool := (.leaf ⟨((-5095, 530, 4090), (3430,
    -3065,
    4670), (2290, 5770, 2105)), 2, 0, 20, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0136 : BasePool := (.node gPool5p42_pool42Part0134
    gPool5p42_pool42Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0137 : BasePool := (.leaf ⟨((4131, -1692, 4800), (-708,
    5931,
    2700), (-5040, -2220, 3555)), 0, 1, 20, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0138 : BasePool := (.leaf ⟨((-747, 1980, 6204), (6204,
    2115,
    72),
    (-1980, 5880, -2115)), 0, 2, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0139 : BasePool := (.node gPool5p42_pool42Part0137
    gPool5p42_pool42Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0140 : BasePool := (.node gPool5p42_pool42Part0136
    gPool5p42_pool42Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0141 : BasePool := (.node gPool5p42_pool42Part0133
    gPool5p42_pool42Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0142 : BasePool := (.leaf ⟨((2787, 2016, -5580),
    (3600, -5475, -180), (-4716, -2988, -3435)), 0, 1, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0143 : BasePool := (.leaf ⟨((-217, 3410, 5594), (770,
    -5545, 3410), (6506, 770, -217)), 1, 2, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0144 : BasePool := (.node gPool5p42_pool42Part0142
    gPool5p42_pool42Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0145 : BasePool := (.leaf ⟨((-2057, 5230, -3374), (-5950,
    -2695, -550), (-1826, 2890, 5593)), 1, 3, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0146 : BasePool := (.leaf ⟨((-503, 1030, 6454), (5830,
    -2855,
    910), (2954, 5810, -697)), 1, 3, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0147 : BasePool := (.node gPool5p42_pool42Part0145
    gPool5p42_pool42Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0148 : BasePool := (.node gPool5p42_pool42Part0144
    gPool5p42_pool42Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0149 : BasePool := (.leaf ⟨((6487, -866, 370), (734,
    6263, 1790), (-590, -1730, 6295)), 1, 4, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0150 : BasePool := (.leaf ⟨((-3193, 2450, -5174), (-4430,
    2695,
    4010), (3626, 5450, 343)), 2, 2, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0151 : BasePool := (.node gPool5p42_pool42Part0149
    gPool5p42_pool42Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0152 : BasePool := (.leaf ⟨((5095, -2030, 3590), (3934,
    4105,
    -3262), (-1238, 4690, 4409)), 2, 3, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0153 : BasePool := (.leaf ⟨((-6185, 1246, -1778), (-2030,
    -1415,
    6070), (770, 6278, 1721)), 1, 6, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0154 : BasePool := (.node gPool5p42_pool42Part0152
    gPool5p42_pool42Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0155 : BasePool := (.node gPool5p42_pool42Part0151
    gPool5p42_pool42Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0156 : BasePool := (.node gPool5p42_pool42Part0148
    gPool5p42_pool42Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0157 : BasePool := (.node gPool5p42_pool42Part0141
    gPool5p42_pool42Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0158 : BasePool := (.leaf ⟨((55, -5770,
    3110), (6550, 167, 194), (-250, 3106, 5767)), 4, 6, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0159 : BasePool := (.leaf ⟨((-5085, -3612, 2016),
    (3780, -5355, -60), (1680, 1116, 6237)), 0, 6, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0160 : BasePool := (.node gPool5p42_pool42Part0158
    gPool5p42_pool42Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0161 : BasePool := (.leaf ⟨((2345, 5330, -3010),
    (2066, 2345, 5762), (5762, -3010, -841)), 1, 3, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0162 : BasePool := (.leaf ⟨((-5945, -530, -2710), (-734,
    6505, 338), (2662, 610, -5959)), 2, 2, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0163 : BasePool := (.node gPool5p42_pool42Part0161
    gPool5p42_pool42Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0164 : BasePool := (.node gPool5p42_pool42Part0160
    gPool5p42_pool42Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0165 : BasePool := (.leaf ⟨((-775, 2350, -6070),
    (-1430, -6025, -2150), (-6350, 1070, 1225)), 3, 0, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0166 : BasePool := (.leaf ⟨((-3305, 1850, 5350),
    (-5650, -695, -3250), (-350, -6250, 1945)), 3, 0, 20, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0167 : BasePool := (.node gPool5p42_pool42Part0165
    gPool5p42_pool42Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0168 : BasePool := (.leaf ⟨((-4345, -4730,
    -1310), (-2830, 985, 5830), (-4010, 4430, -2695)), 4, 0, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0169 : BasePool := (.leaf ⟨((6147, 504, 2220),
    (600, -6525, -180), (2196, 372, -6165)), 0, 4, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0170 : BasePool := (.node gPool5p42_pool42Part0168
    gPool5p42_pool42Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0171 : BasePool := (.node gPool5p42_pool42Part0167
    gPool5p42_pool42Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0172 : BasePool := (.node gPool5p42_pool42Part0164
    gPool5p42_pool42Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0173 : BasePool := (.leaf ⟨((-5085,
    -924, -4032), (3780, 1557, -5124), (1680, -6300, -675)), 0, 5, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0174 : BasePool := (.leaf ⟨((-1125, 576,
    -6432), (4800, -4293, -1224), (-4320, -4920, 315)), 0, 5, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0175 : BasePool := (.node gPool5p42_pool42Part0173
    gPool5p42_pool42Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0176 : BasePool := (.leaf ⟨((3435,
    180, 5580), (5364, -1923, -3240), (1548, 6264, -1155)), 0, 1, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0177 : BasePool := (.leaf ⟨((-3645, -1080,
    -5340), (5448, -765, -3564), (-36, -6420, 1323)), 0, 3, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0178 : BasePool := (.node gPool5p42_pool42Part0176
    gPool5p42_pool42Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0179 : BasePool := (.node gPool5p42_pool42Part0175
    gPool5p42_pool42Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0180 : BasePool := (.leaf ⟨((4131, 4800, 1692), (-5040,
    3555, 2220), (708, -2700, 5931)), 0, 3, 19, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0181 : BasePool := (.leaf ⟨((-3031,
    -2290, 5342), (-158, 6055, 2506), (-5810, 1030, -2855)), 1, 2, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0182 : BasePool := (.node gPool5p42_pool42Part0180
    gPool5p42_pool42Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0183 : BasePool := (.leaf ⟨((-3913, -3490, -3934), (4430,
    455, -4810), (2834, -5530, 2087)), 1, 2, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0184 : BasePool := (.leaf ⟨((4999, -1010, -4118), (-1118,
    -6455, 226), (-4090, 530, -5095)), 1, 2, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0185 : BasePool := (.node gPool5p42_pool42Part0183
    gPool5p42_pool42Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0186 : BasePool := (.node gPool5p42_pool42Part0182
    gPool5p42_pool42Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0187 : BasePool := (.node gPool5p42_pool42Part0179
    gPool5p42_pool42Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0188 : BasePool := (.node gPool5p42_pool42Part0172
    gPool5p42_pool42Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0189 : BasePool := (.node gPool5p42_pool42Part0157
    gPool5p42_pool42Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0190 : BasePool := (.leaf ⟨((-2759, 310, 5938), (5462,
    -2455, 2666), (2350, 6070,
    775)), 1, 2, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0191 : BasePool := (.leaf ⟨((2441, -1210, -5962), (1738,
    6295, -566), (5830, -1370, 2665)),
    1, 2, 20, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0192 : BasePool := (.node gPool5p42_pool42Part0190
    gPool5p42_pool42Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0193 : BasePool := (.leaf ⟨((-295, -4570, -4690), (6406,
    -1175, 742), (-1358, -4550,
    4519)), 1, 3, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0194 : BasePool := (.leaf ⟨((-6025, -1570, -2050), (2206,
    -425, -6158), (1342, -6350,
    919)), 1, 3, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0195 : BasePool := (.node gPool5p42_pool42Part0193
    gPool5p42_pool42Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0196 : BasePool := (.node gPool5p42_pool42Part0192
    gPool5p42_pool42Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0197 : BasePool := (.leaf ⟨((-4535, -4730, -170), (3274,
    -3305, 4618),
    (-3418, 3110, 4649)), 1, 3, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0198 : BasePool := (.leaf ⟨((2039, -6070, -1402), (-5398,
    -985, -3586),
    (3110, 2270, -5305)), 1, 3, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0199 : BasePool := (.node gPool5p42_pool42Part0197
    gPool5p42_pool42Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0200 : BasePool := (.leaf ⟨((-5545, 1430, -3190), (-2266,
    -6025,
    1238), (-2662, 2150, 5591)), 1, 3, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0201 : BasePool := (.leaf ⟨((-3655, -5110, -1870), (5398,
    -3689,
    -470), (-686, -1802, 6265)), 1, 4, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0202 : BasePool := (.node gPool5p42_pool42Part0200
    gPool5p42_pool42Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0203 : BasePool := (.node gPool5p42_pool42Part0199
    gPool5p42_pool42Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0204 : BasePool := (.node gPool5p42_pool42Part0196
    gPool5p42_pool42Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0205 : BasePool := (.leaf ⟨((1655, -4690,
    -4270), (-5698, 839, -3130), (2786, 4502, -3865)), 1, 4, 19, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0206 : BasePool := (.leaf ⟨((4615, -1826, 4282),
    (4430, 3575, -3250), (-1430, 5182, 3751)), 1, 5, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0207 : BasePool := (.node gPool5p42_pool42Part0205
    gPool5p42_pool42Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0208 : BasePool := (.leaf ⟨((-2585, -3578,
    4846), (4730, -4471, -778), (3730, 3190, 4345)), 1, 5, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0209 : BasePool := (.leaf ⟨((5735, -2638, 1766),
    (530, 4391, 4838), (-3130, -4090, 4055)), 1, 5, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0210 : BasePool := (.node gPool5p42_pool42Part0208
    gPool5p42_pool42Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0211 : BasePool := (.node gPool5p42_pool42Part0207
    gPool5p42_pool42Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0212 : BasePool := (.leaf ⟨((-985, -6382,
    -1126), (2830, 601, -5882), (5830, -1370, 2665)), 1, 5, 20, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0213 : BasePool := (.leaf ⟨((3929, 422, 5230),
    (4570, 2935, -3670), (-2578, 5846, 1465)), 2, 1, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0214 : BasePool := (.node gPool5p42_pool42Part0212
    gPool5p42_pool42Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0215 : BasePool := (.leaf ⟨((2423, -3886, 4690),
    (-3886, -4873, -2030), (4690, -2030, -4105)), 2, 1, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0216 : BasePool := (.leaf ⟨((-3193, 3626, -4430),
    (5174, -343, -4010), (-2450, -5450, -2695)), 2, 1, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0217 : BasePool := (.node gPool5p42_pool42Part0215
    gPool5p42_pool42Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0218 : BasePool := (.node gPool5p42_pool42Part0214
    gPool5p42_pool42Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0219 : BasePool := (.node gPool5p42_pool42Part0211
    gPool5p42_pool42Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0220 : BasePool := (.node gPool5p42_pool42Part0204
    gPool5p42_pool42Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0221 : BasePool := (.leaf ⟨((-775, -4930, -4250), (-1394,
    -4055, 4958), (-6358, 1490, -569)), 2, 2, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0222 : BasePool := (.leaf ⟨((-2665, 4430, 4030), (-5486,
    -3575, 302), (2402, -3250, 5161)), 2, 2, 20, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0223 : BasePool := (.node gPool5p42_pool42Part0221
    gPool5p42_pool42Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0224 : BasePool := (.leaf ⟨((2167, 5950, 1694), (4130,
    -55,
    -5090), (-4606, 2750, -3767)), 2, 3, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0225 : BasePool := (.leaf ⟨((-3305, -4970, -2710), (2534,
    -4105, 4438), (-5062, 1190, 3991)), 2, 3, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0226 : BasePool := (.node gPool5p42_pool42Part0224
    gPool5p42_pool42Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0227 : BasePool := (.node gPool5p42_pool42Part0223
    gPool5p42_pool42Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0228 : BasePool := (.leaf ⟨((-1895, -5570, -2890),
    (-6274,
    1625, 982), (-118, 3050, -5801)), 2, 3, 20,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0229 : BasePool := (.leaf ⟨((1799, -5782, -2510), (6250,
    1975, -70), (818, -2374, 6055)), 2, 4, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0230 : BasePool := (.node gPool5p42_pool42Part0228
    gPool5p42_pool42Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0231 : BasePool := (.leaf ⟨((4345, 2434, 4262), (-1070,
    6025, -2350), (-4790, 862, 4391)), 2, 5, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0232 : BasePool := (.leaf ⟨((-5575, 2954, -1778), (3430,
    5095, -2290), (350, -2878, -5879)), 2, 5, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0233 : BasePool := (.node gPool5p42_pool42Part0231
    gPool5p42_pool42Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0234 : BasePool := (.node gPool5p42_pool42Part0230
    gPool5p42_pool42Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0235 : BasePool := (.node gPool5p42_pool42Part0227
    gPool5p42_pool42Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0236 : BasePool := (.leaf ⟨((-1415, 5266, 3638), (-2770,
    2855, -5210), (-5770, -2662,
    1609)), 2, 5, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0237 : BasePool := (.leaf ⟨((2935, -3998, 4286), (1630,
    5161, 3698), (-5630, -590, 3305)),
    2, 5, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0238 : BasePool := (.node gPool5p42_pool42Part0236
    gPool5p42_pool42Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0239 : BasePool := (.leaf ⟨((2585, 5822, 1546), (1730,
    -2329, 5878), (5770, -1910, -2455)),
    2, 5, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0240 : BasePool := (.leaf ⟨((6185, 602, 2086), (2170,
    -1511,
    -5998), (-70, 6350, -1625)), 2, 5, 20,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0241 : BasePool := (.node gPool5p42_pool42Part0239
    gPool5p42_pool42Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0242 : BasePool := (.node gPool5p42_pool42Part0238
    gPool5p42_pool42Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0243 : BasePool := (.leaf ⟨((-4745, -2522, -3754),
    (-4090,
    71, 5122), (-1930, 6050, -1625)),
    2, 6, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0244 : BasePool := (.leaf ⟨((5305, 1030, 3710), (3850,
    -1337, -5134), (-50, 6334, -1687)), 2, 6, 2,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0245 : BasePool := (.node gPool5p42_pool42Part0243
    gPool5p42_pool42Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0246 : BasePool := (.leaf ⟨((-5705, 1414, -2902), (-3130,
    -3865, 4270), (-790, 5102, 4039)), 2, 6, 6,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0247 : BasePool := (.leaf ⟨((-2455, -1546, 5878), (5770,
    -2585, 1730), (1910, 5822, 2329)), 2, 6, 11,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0248 : BasePool := (.node gPool5p42_pool42Part0246
    gPool5p42_pool42Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0249 : BasePool := (.node gPool5p42_pool42Part0245
    gPool5p42_pool42Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0250 : BasePool := (.node gPool5p42_pool42Part0242
    gPool5p42_pool42Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0251 : BasePool := (.node gPool5p42_pool42Part0235
    gPool5p42_pool42Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0252 : BasePool := (.node gPool5p42_pool42Part0220
    gPool5p42_pool42Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0253 : BasePool := (.node gPool5p42_pool42Part0189
    gPool5p42_pool42Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0254 : BasePool := (.node gPool5p42_pool42Part0126
    gPool5p42_pool42Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0255 : BasePool := (.leaf ⟨((-5335, 1622, -3446),
    (3530, -121, -5522), (-1430, -6350, -775)), 2, 6, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0256 : BasePool := (.leaf ⟨((2665, -566, -5962),
    (-1370, 6295, -1210), (5830, 1738, 2441)), 2, 6, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0257 : BasePool := (.node gPool5p42_pool42Part0255
    gPool5p42_pool42Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0258 : BasePool := (.leaf ⟨((-1945, 4790, 4030),
    (-5350, -3463, 1534), (3250, -2834, 4937)), 2, 6, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0259 : BasePool := (.leaf ⟨((3815, -1282, -5174),
    (-5330, -1001, -3682), (-70, 6350, -1625)), 2, 6, 20, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0260 : BasePool := (.node gPool5p42_pool42Part0258
    gPool5p42_pool42Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0261 : BasePool := (.node gPool5p42_pool42Part0257
    gPool5p42_pool42Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0262 : BasePool := (.leaf ⟨((455, 1190,
    6430), (-2330, -5993, 1274), (6110, -2374, 7)), 2, 6, 20, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0263 : BasePool := (.leaf ⟨((1897, 746, -6230),
    (554, -6503, -610), (-6250, -350, -1945)), 3, 1, 19, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0264 : BasePool := (.node gPool5p42_pool42Part0262
    gPool5p42_pool42Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0265 : BasePool := (.leaf ⟨((-5753, 446,
    -3110), (754, -6103, -2270), (-3050, -2350, 5305)), 3, 1, 20, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0266 : BasePool := (.leaf ⟨((-5993, -2374,
    -1190), (-1274, -7, 6430), (-2330, 6110, -455)), 3, 1, 20, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0267 : BasePool := (.node gPool5p42_pool42Part0265
    gPool5p42_pool42Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0268 : BasePool := (.node gPool5p42_pool42Part0264
    gPool5p42_pool42Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0269 : BasePool := (.node gPool5p42_pool42Part0261
    gPool5p42_pool42Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0270 : BasePool := (.leaf ⟨((-3353, -2290, 5146), (2030,
    5095, 3590), (-5254, 3430, -1897)), 3, 2, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0271 : BasePool := (.leaf ⟨((2455, -2770, 5410), (-3394,
    -5465, -1258), (5042, -2330, -3481)), 3, 3, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0272 : BasePool := (.node gPool5p42_pool42Part0270
    gPool5p42_pool42Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0273 : BasePool := (.leaf ⟨((1367, 250, -6406), (-6410,
    -55,
    -1370), (-106, 6550, 233)), 3, 3, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0274 : BasePool := (.leaf ⟨((5335, 3470, 1570), (-3614,
    5465, 202), (-1202, -1030, 6361)), 3, 3, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0275 : BasePool := (.node gPool5p42_pool42Part0273
    gPool5p42_pool42Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0276 : BasePool := (.node gPool5p42_pool42Part0272
    gPool5p42_pool42Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0277 : BasePool := (.leaf ⟨((6263, 790, 1766), (1850,
    -695,
    -6250), (-566, 6470, -887)), 3, 3, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0278 : BasePool := (.leaf ⟨((2585, -4730, -3730), (3578,
    4471, -3190), (4846, -778, 4345)), 3, 4, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0279 : BasePool := (.node gPool5p42_pool42Part0277
    gPool5p42_pool42Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0280 : BasePool := (.leaf ⟨((-121, -1622, 6350), (-3530,
    -5335, -1430), (5522, -3446, -775)), 3, 4, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0281 : BasePool := (.leaf ⟨((-679, 622, -6490), (6430,
    -1015, -770), (-1078, -6446, -505)), 3, 4, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0282 : BasePool := (.node gPool5p42_pool42Part0280
    gPool5p42_pool42Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0283 : BasePool := (.node gPool5p42_pool42Part0279
    gPool5p42_pool42Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0284 : BasePool := (.node gPool5p42_pool42Part0276
    gPool5p42_pool42Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0285 : BasePool := (.node gPool5p42_pool42Part0269
    gPool5p42_pool42Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0286 : BasePool := (.leaf ⟨((6295, 566, 1738), (1370,
    2665,
    -5830), (-1210, 5962,
    2441)), 3, 5, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0287 : BasePool := (.leaf ⟨((-2455, 2770, -5410), (-3890,
    3767, 3694), (4670, 4594, 233)),
    3, 6, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0288 : BasePool := (.node gPool5p42_pool42Part0286
    gPool5p42_pool42Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0289 : BasePool := (.leaf ⟨((-4345, 1594, -4642), (4570,
    3575, -3050), (1790, -5258,
    -3481)), 3, 6, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0290 : BasePool := (.leaf ⟨((-185, -6202, -2114), (4970,
    -1511, 3998), (-4270, -1490,
    4745)), 3, 6, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0291 : BasePool := (.node gPool5p42_pool42Part0289
    gPool5p42_pool42Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0292 : BasePool := (.node gPool5p42_pool42Part0288
    gPool5p42_pool42Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0293 : BasePool := (.leaf ⟨((-4055, 50, -5150), (-5150,
    -103, 4054), (-50,
    6554, 103)), 3, 6, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0294 : BasePool := (.leaf ⟨((5303, 154, 3850), (154,
    -6553,
    50), (3850, 50, -5305)),
    4, 1, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0295 : BasePool := (.node gPool5p42_pool42Part0293
    gPool5p42_pool42Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0296 : BasePool := (.leaf ⟨((-4937, 2834, -3250), (1534,
    -3463, -5350), (-4030, -4790,
    1945)), 4, 1, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0297 : BasePool := (.leaf ⟨((-4105, -1190, -4970), (4438,
    -3991, -2710), (-2534, -5062,
    3305)), 4, 1, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0298 : BasePool := (.node gPool5p42_pool42Part0296
    gPool5p42_pool42Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0299 : BasePool := (.node gPool5p42_pool42Part0295
    gPool5p42_pool42Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0300 : BasePool := (.node gPool5p42_pool42Part0292
    gPool5p42_pool42Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0301 : BasePool := (.leaf ⟨((3047, -5654, -1310), (-3446,
    -2953,
    4730), (-4670, -1510, -4345)), 4, 1, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0302 : BasePool := (.leaf ⟨((-503, -6454, -1030), (-2954,
    -697,
    5810), (-5830, 910, -2855)), 4, 1, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0303 : BasePool := (.node gPool5p42_pool42Part0301
    gPool5p42_pool42Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0304 : BasePool := (.leaf ⟨((599, 3682, -5390), (-770,
    -5335,
    -3730), (-6482, 974, -55)), 4, 1, 19, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0305 : BasePool := (.leaf ⟨((2407, -574, -6070), (-3326,
    -5593, -790),
    (-5110, 3370, -2345)), 4, 1, 20, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0306 : BasePool := (.node gPool5p42_pool42Part0304
    gPool5p42_pool42Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0307 : BasePool := (.node gPool5p42_pool42Part0303
    gPool5p42_pool42Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0308 : BasePool := (.leaf ⟨((-6055, -2390, -770), (-1562,
    5159, -3730), (1966, -3262, -5335)), 4, 1, 20, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0309 : BasePool := (.leaf ⟨((-4345, 3730, 3190), (4846,
    2585,
    3578), (778, 4730, -4471)), 4, 2, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0310 : BasePool := (.node gPool5p42_pool42Part0308
    gPool5p42_pool42Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0311 : BasePool := (.leaf ⟨((2777, -3890, 4486), (-530,
    -5095,
    -4090), (5914, 1370, -2473)), 4, 2, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0312 : BasePool := (.leaf ⟨((-4249, 3370, 3682), (-4682,
    -1015,
    -4474), (-1730, -5530, 3065)), 4, 3, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0313 : BasePool := (.node gPool5p42_pool42Part0311
    gPool5p42_pool42Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0314 : BasePool := (.node gPool5p42_pool42Part0310
    gPool5p42_pool42Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0315 : BasePool := (.node gPool5p42_pool42Part0307
    gPool5p42_pool42Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0316 : BasePool := (.node gPool5p42_pool42Part0300
    gPool5p42_pool42Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0317 : BasePool := (.node gPool5p42_pool42Part0285
    gPool5p42_pool42Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0318 : BasePool := (.leaf ⟨((-4297, -1010, 4846), (4930,
    -295, 4310), (-446, 6470, 953)), 4, 3, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0319 : BasePool := (.leaf ⟨((6167,
    -350, 2194), (-1730, 3305, 5390), (-1394, -5650, 3017)), 4, 3, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0320 : BasePool := (.node gPool5p42_pool42Part0318
    gPool5p42_pool42Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0321 : BasePool := (.leaf ⟨((1367,
    5770, 2794), (-3110, 3095, -4870), (-5606, -310, 3383)), 4, 3, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0322 : BasePool := (.leaf ⟨((-2471, 2150,
    5678), (5722, -1225, 2954), (2030, 6070, -1415)), 4, 3, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0323 : BasePool := (.node gPool5p42_pool42Part0321
    gPool5p42_pool42Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0324 : BasePool := (.node gPool5p42_pool42Part0320
    gPool5p42_pool42Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0325 : BasePool := (.leaf ⟨((-3271, -5090, -2522), (3022,
    905, -5746), (4810, -4030, 1895)), 4, 3, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0326 : BasePool := (.leaf ⟨((-775, 4930, -4250), (6494,
    295,
    -842), (-442, -4310, -4919)), 4, 3, 20, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0327 : BasePool := (.node gPool5p42_pool42Part0325
    gPool5p42_pool42Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0328 : BasePool := (.leaf ⟨((-5321, -3022, -2350),
    (-2830,
    5815, -1070), (2578, 146, -6025)), 4, 4, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0329 : BasePool := (.leaf ⟨((1961, -4898, -3890), (-6190,
    -2105, -470), (-898, 3814, -5255)), 4, 4, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0330 : BasePool := (.node gPool5p42_pool42Part0328
    gPool5p42_pool42Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0331 : BasePool := (.node gPool5p42_pool42Part0327
    gPool5p42_pool42Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0332 : BasePool := (.node gPool5p42_pool42Part0324
    gPool5p42_pool42Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0333 : BasePool := (.leaf ⟨((2473, 86, -6070), (-986,
    6473,
    -310), (5990, 1030, 2455)), 4, 4, 12,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0334 : BasePool := (.leaf ⟨((4007, -3626, -3710), (-4774,
    -743, -4430), (2030, 5410, -3095)), 4, 4, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0335 : BasePool := (.node gPool5p42_pool42Part0333
    gPool5p42_pool42Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0336 : BasePool := (.leaf ⟨((-1063, -866, -6410), (6466,
    -313, -1030), (-170, -6490, 905)), 4, 4, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0337 : BasePool := (.leaf ⟨((1001, 1282, -6350), (-5330,
    3815, -70), (3682, 5174, 1625)), 4, 4, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0338 : BasePool := (.node gPool5p42_pool42Part0336
    gPool5p42_pool42Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0339 : BasePool := (.node gPool5p42_pool42Part0335
    gPool5p42_pool42Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0340 : BasePool := (.leaf ⟨((3479, 1078, -5450), (4250,
    3625, 3430), (3578, -5354, 1225)), 4, 4, 20, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0341 : BasePool := (.leaf ⟨((-3689, 302, -5410), (-2510,
    5705, 2030), (4802, 3214, -3095)), 4, 4, 20, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0342 : BasePool := (.node gPool5p42_pool42Part0340
    gPool5p42_pool42Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0343 : BasePool := (.leaf ⟨((2455, -2290, 5630), (-3470,
    4457, 3326), (-4990, -4226, 457)), 4, 5, 20, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0344 : BasePool := (.leaf ⟨((-4985, -3922, -1654),
    (-4030,
    3529, 3778), (-1370, 3890, -5095)), 4, 6, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0345 : BasePool := (.node gPool5p42_pool42Part0343
    gPool5p42_pool42Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0346 : BasePool := (.node gPool5p42_pool42Part0342
    gPool5p42_pool42Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0347 : BasePool := (.node gPool5p42_pool42Part0339
    gPool5p42_pool42Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0348 : BasePool := (.node gPool5p42_pool42Part0332
    gPool5p42_pool42Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0349 : BasePool := (.leaf ⟨((55, -6550, -250), (-5770,
    -167,
    3106), (-3110, 194,
    -5767)), 4, 6, 20, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0350 : BasePool := (.leaf ⟨((-1349, -5168, 3800), (-1520,
    -3515, -5320), (6232, -1976,
    -475)), 2, 4, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0351 : BasePool := (.node gPool5p42_pool42Part0349
    gPool5p42_pool42Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0352 : BasePool := (.leaf ⟨((-4345, 4010, 2830), (1310,
    -2695, 5830), (4730, 4430,
    985)), 2, 0, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0353 : BasePool := (.leaf ⟨((3325, -3116, 4712), (-4180,
    -5035, -380), (3800, -2812,
    -4541)), 2, 5, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0354 : BasePool := (.node gPool5p42_pool42Part0352
    gPool5p42_pool42Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0355 : BasePool := (.node gPool5p42_pool42Part0351
    gPool5p42_pool42Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0356 : BasePool := (.leaf ⟨((-3065, -3430, 4670), (-530,
    -5095, -4090),
    (5770, -2290, 2105)), 4, 0, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0357 : BasePool := (.leaf ⟨((3655, -1870, -5110), (-4730,
    -4135, -1870),
    (-2690, 4730, -3655)), 4, 0, 20, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0358 : BasePool := (.node gPool5p42_pool42Part0356
    gPool5p42_pool42Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0359 : BasePool := (.leaf ⟨((3645, 1080, -5340), (-5448,
    765,
    -3564), (36, 6420, 1323)), 0, 2, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0360 : BasePool := (.leaf ⟨((-4989, -180, 4248), (-3060,
    -4395, -3780),
    (2952, -4860, 3261)), 0, 2, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0361 : BasePool := (.node gPool5p42_pool42Part0359
    gPool5p42_pool42Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0362 : BasePool := (.node gPool5p42_pool42Part0358
    gPool5p42_pool42Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0363 : BasePool := (.node gPool5p42_pool42Part0355
    gPool5p42_pool42Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0364 : BasePool := (.leaf ⟨((6525, -180, 600), (372,
    6165, -2196), (-504, 2220, 6147)), 0, 3, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0365 : BasePool := (.leaf ⟨((2345, -790, 6070), (-6110,
    -695,
    2270), (370, -6470, -985)), 2, 0, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0366 : BasePool := (.node gPool5p42_pool42Part0364
    gPool5p42_pool42Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0367 : BasePool := (.leaf ⟨((3627, 5460, -36), (-5364,
    3555,
    -1248), (-1020, 720, 6435)), 0, 3, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0368 : BasePool := (.leaf ⟨((-2115, 4920, -3780), (-5112,
    -3645,
    -1884), (-3516, 2340, 5013)), 0, 3, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0369 : BasePool := (.node gPool5p42_pool42Part0367
    gPool5p42_pool42Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0370 : BasePool := (.node gPool5p42_pool42Part0366
    gPool5p42_pool42Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0371 : BasePool := (.leaf ⟨((2087, -4810, -3934),
    (5530, -455, 3490), (-2834, -4430, 3913)), 1, 2, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0372 : BasePool := (.leaf ⟨((2423, -4690, -3886), (4690,
    4105, -2030), (3886, -2030, 4873)), 1, 2, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0373 : BasePool := (.node gPool5p42_pool42Part0371
    gPool5p42_pool42Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0374 : BasePool := (.leaf ⟨((-3865, -1930, -4930),
    (-5066, -425, 4138), (-1538, 6250, -1241)), 1, 3, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0375 : BasePool := (.leaf ⟨((6505, -530, 610), (734,
    5945, -2662), (-338, 2710, 5959)), 1, 3, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0376 : BasePool := (.node gPool5p42_pool42Part0374
    gPool5p42_pool42Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0377 : BasePool := (.node gPool5p42_pool42Part0373
    gPool5p42_pool42Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0378 : BasePool := (.node gPool5p42_pool42Part0370
    gPool5p42_pool42Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0379 : BasePool := (.node gPool5p42_pool42Part0363
    gPool5p42_pool42Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0380 : BasePool := (.node gPool5p42_pool42Part0348
    gPool5p42_pool42Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0381 : BasePool := (.node gPool5p42_pool42Part0317
    gPool5p42_pool42Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0382 : BasePool := (.leaf ⟨((-3913, 2834, 4430), (-3934,
    2087, -4810), (-3490, -5530, 455)), 1, 4, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0383 : BasePool := (.leaf ⟨((5095, -2954, 2878), (-3430,
    -5575, 350), (2290, -1778, -5879)), 1, 5, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0384 : BasePool := (.node gPool5p42_pool42Part0382
    gPool5p42_pool42Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0385 : BasePool := (.leaf ⟨((4345, -1790, 4570), (-2830,
    4073, 4286), (-4010, -4814, 1927)), 1, 6, 20, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0386 : BasePool := (.leaf ⟨((3815, 4130, 3370), (4306,
    55,
    -4942), (-3142, 5090, -2681)), 2, 2, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0387 : BasePool := (.node gPool5p42_pool42Part0385
    gPool5p42_pool42Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0388 : BasePool := (.node gPool5p42_pool42Part0384
    gPool5p42_pool42Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0389 : BasePool := (.leaf ⟨((3047, 1310, -5654), (4670,
    -4345, 1510), (-3446, -4730, -2953)), 2, 2, 14,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0390 : BasePool := (.leaf ⟨((1895, -1030, 6190), (5914,
    2455, -1402), (-2098, 5990, 1639)), 2, 3, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0391 : BasePool := (.node gPool5p42_pool42Part0389
    gPool5p42_pool42Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0392 : BasePool := (.leaf ⟨((-407, -4130, -5074), (4130,
    -4105, 3010), (-5074, -3010, 2857)), 2, 3, 14,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0393 : BasePool := (.leaf ⟨((1177, -2486, -5950), (6314,
    1673, 550), (1310, -5830, 2695)), 2, 4, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0394 : BasePool := (.node gPool5p42_pool42Part0392
    gPool5p42_pool42Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0395 : BasePool := (.node gPool5p42_pool42Part0391
    gPool5p42_pool42Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0396 : BasePool := (.node gPool5p42_pool42Part0388
    gPool5p42_pool42Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0397 : BasePool := (.leaf ⟨((905, 4670, 4510), (-5090,
    3337,
    -2434), (-4030, -3166, 4087)),
    2, 5, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0398 : BasePool := (.leaf ⟨((-3305, -1010, 5570), (2350,
    5623, 2414), (-5150, 3214, -2473)), 2, 5,
    11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0399 : BasePool := (.node gPool5p42_pool42Part0397
    gPool5p42_pool42Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0400 : BasePool := (.leaf ⟨((2855, -2506, -5342), (-1030,
    -6055, 2290), (-5810, -158, -3031)), 2,
    6, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0401 : BasePool := (.leaf ⟨((-2935, -3170, 4930), (1454,
    -5735, -2822), (5678, -170, 3271)), 4, 3, 6,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0402 : BasePool := (.node gPool5p42_pool42Part0400
    gPool5p42_pool42Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0403 : BasePool := (.node gPool5p42_pool42Part0399
    gPool5p42_pool42Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0404 : BasePool := (.leaf ⟨((-3577, -3170, 4486), (-2510,
    5705, 2030), (-4886, -610, -4327)),
    4, 3, 20, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0405 : BasePool := (.leaf ⟨((695, 4702, -4514), (-6110,
    -1111, -2098), (-2270, 4430, 4265)), 4, 5,
    6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0406 : BasePool := (.node gPool5p42_pool42Part0404
    gPool5p42_pool42Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0407 : BasePool := (.leaf ⟨((425, 6022, 2554), (-6250,
    1129,
    -1622), (-1930, -2330, 5815)), 4, 6,
    14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0408 : BasePool := (.leaf ⟨((2455, -310, -6070), (1030,
    6473, 86), (5990, -986, 2473)), 4, 6, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0409 : BasePool := (.node gPool5p42_pool42Part0407
    gPool5p42_pool42Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0410 : BasePool := (.node gPool5p42_pool42Part0406
    gPool5p42_pool42Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0411 : BasePool := (.node gPool5p42_pool42Part0403
    gPool5p42_pool42Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0412 : BasePool := (.node gPool5p42_pool42Part0396
    gPool5p42_pool42Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0413 : BasePool := (.leaf ⟨((-4055, -4150, 3050), (5150,
    -3305, 2350), (50, 3850,
    5305)), 4, 0, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0414 : BasePool := (.leaf ⟨((-4391, 4090, 2638), (-4838,
    -4055, -1766), (530, -3130, 5735)),
    1, 3, 20, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0415 : BasePool := (.node gPool5p42_pool42Part0413
    gPool5p42_pool42Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0416 : BasePool := (.leaf ⟨((2665, 1126, -5882), (-5830,
    -985, -2830), (-1370, 6382,
    601)), 1, 5, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0417 : BasePool := (.leaf ⟨((55, 250, 6550), (3110,
    -5767,
    194), (5770, 3106, -167)), 1, 5,
    14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0418 : BasePool := (.node gPool5p42_pool42Part0416
    gPool5p42_pool42Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0419 : BasePool := (.node gPool5p42_pool42Part0415
    gPool5p42_pool42Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0420 : BasePool := (.leaf ⟨((-1225, -1070, -6350), (6146,
    1735, -1478), (1922, -6230,
    679)), 4, 3, 20, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0421 : BasePool := (.leaf ⟨((931, -1520, -6308), (608,
    6365,
    -1444), (6460, -380, 1045)), 1,
    3, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0422 : BasePool := (.node gPool5p42_pool42Part0420
    gPool5p42_pool42Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0423 : BasePool := (.leaf ⟨((5095, 2290, 3430), (-2878,
    5879, 350), (-2954, -1778, 5575)), 1,
    4, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0424 : BasePool := (.leaf ⟨((3575, -4430, 3250), (-5486,
    -2665, 2402), (-302, -4030, -5161)), 4, 2, 7,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0425 : BasePool := (.node gPool5p42_pool42Part0423
    gPool5p42_pool42Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0426 : BasePool := (.node gPool5p42_pool42Part0422
    gPool5p42_pool42Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0427 : BasePool := (.node gPool5p42_pool42Part0419
    gPool5p42_pool42Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0428 : BasePool := (.leaf ⟨((-1045, -1444, -6308), (-380,
    -6365, 1520), (-6460, 608,
    931)), 2, 6, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0429 : BasePool := (.leaf ⟨((1655, 1190, 6230), (-4690,
    -4105, 2030), (4270, -4970, -185)),
    1, 0, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0430 : BasePool := (.node gPool5p42_pool42Part0428
    gPool5p42_pool42Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0431 : BasePool := (.leaf ⟨((-55, -3730, -5390), (-5770,
    2585, -1730), (3110, 4730,
    -3305)), 2, 0, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0432 : BasePool := (.leaf ⟨((5733, -2880, -1344), (1344,
    -315, 6408), (-2880, -5880,
    315)), 0, 3, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0433 : BasePool := (.node gPool5p42_pool42Part0431
    gPool5p42_pool42Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0434 : BasePool := (.node gPool5p42_pool42Part0430
    gPool5p42_pool42Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0435 : BasePool := (.leaf ⟨((-5207, 250, -3974), (1850,
    5945, -2050), (3526,
    -2750, -4793)), 1, 3, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0436 : BasePool := (.leaf ⟨((-6263, -1370, -1366),
    (-1930,
    4745, 4090), (134,
    4310, -4937)), 2, 3, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0437 : BasePool := (.node gPool5p42_pool42Part0435
    gPool5p42_pool42Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0438 : BasePool := (.leaf ⟨((3625, 3430, 4250), (-2534,
    5575, -2338),
    (-4838, -350, 4409)), 2, 3, 20, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0439 : BasePool := (.leaf ⟨((-1625, -6350, -70), (3682,
    -1001, 5330),
    (-5174, 1282, 3815)), 2, 4, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0440 : BasePool := (.node gPool5p42_pool42Part0438
    gPool5p42_pool42Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0441 : BasePool := (.node gPool5p42_pool42Part0437
    gPool5p42_pool42Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0442 : BasePool := (.node gPool5p42_pool42Part0434
    gPool5p42_pool42Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0443 : BasePool := (.node gPool5p42_pool42Part0427
    gPool5p42_pool42Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0444 : BasePool := (.node gPool5p42_pool42Part0412
    gPool5p42_pool42Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0445 : BasePool := (.leaf ⟨((4615,
    4282, 1826), (-1430, 3751, -5182), (-4430, 3250, 3575)), 2, 5, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0446 : BasePool := (.leaf ⟨((1735, -4030,
    -4870), (4594, -2665, 3842), (-4342, -4430, 2119)), 4, 2, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0447 : BasePool := (.node gPool5p42_pool42Part0445
    gPool5p42_pool42Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0448 : BasePool := (.leaf ⟨((-3815,
    2570, 4670), (-2314, 4375, -4298), (-4802, -4150, -1639)), 4, 3, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0449 : BasePool := (.leaf ⟨((6075,
    -2424, -432), (1800, 5157, -3624), (1680, 3240, 5445)), 0, 5, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0450 : BasePool := (.node gPool5p42_pool42Part0448
    gPool5p42_pool42Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0451 : BasePool := (.node gPool5p42_pool42Part0447
    gPool5p42_pool42Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0452 : BasePool := (.leaf ⟨((1687, 6166, -1450), (5866,
    -2087, -2050), (-2390, -770, -6055)), 2, 1, 20, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0453 : BasePool := (.leaf ⟨((233, 1370, 6406), (-6550,
    -55,
    250), (106, -6410, 1367)), 2, 3, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0454 : BasePool := (.node gPool5p42_pool42Part0452
    gPool5p42_pool42Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0455 : BasePool := (.leaf ⟨((-2855, -638, -5866), (-910,
    -6391, 1138), (-5830, 1310, 2695)), 2, 6, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0456 : BasePool := (.leaf ⟨((1735, -6146, 1478), (1070,
    -1225, -6350), (6230, 1922, 679)), 2, 6, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0457 : BasePool := (.node gPool5p42_pool42Part0455
    gPool5p42_pool42Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0458 : BasePool := (.node gPool5p42_pool42Part0454
    gPool5p42_pool42Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0459 : BasePool := (.node gPool5p42_pool42Part0451
    gPool5p42_pool42Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0460 : BasePool := (.leaf ⟨((-4249, 3370, -3682), (-4682,
    -1015, 4474), (1730, 5530, 3065)), 3, 2,
    2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0461 : BasePool := (.leaf ⟨((4121, -4310, -2722), (-278,
    3305, -5654), (5090, 3670, 1895)), 3, 2, 14,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0462 : BasePool := (.node gPool5p42_pool42Part0460
    gPool5p42_pool42Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0463 : BasePool := (.leaf ⟨((-4681, 4558, 530), (530,
    -215,
    6530), (4558, 4706, -215)), 3, 4, 9,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0464 : BasePool := (.leaf ⟨((4871, -3878, -2050), (-4010,
    -2695, -4430), (1778, 4546, -4375)), 3, 4, 11,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0465 : BasePool := (.node gPool5p42_pool42Part0463
    gPool5p42_pool42Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0466 : BasePool := (.node gPool5p42_pool42Part0462
    gPool5p42_pool42Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0467 : BasePool := (.leaf ⟨((-3383, 5294, 1870), (-706,
    -2567, 5990), (5570, 2890, 1895)),
    3, 4, 20, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0468 : BasePool := (.leaf ⟨((3305, -4310, -3670), (5350,
    3767, 394), (1850, -3194, 5417)), 3, 6,
    11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0469 : BasePool := (.node gPool5p42_pool42Part0467
    gPool5p42_pool42Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0470 : BasePool := (.leaf ⟨((5255, -3890, 470), (3410,
    4153,
    -3754), (1930, 3254, 5353)), 3, 6,
    11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0471 : BasePool := (.leaf ⟨((-2665, 1370, 5830), (-4430,
    -4745, -910), (4030, -4310, 2855)), 2, 0, 19,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0472 : BasePool := (.node gPool5p42_pool42Part0470
    gPool5p42_pool42Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0473 : BasePool := (.node gPool5p42_pool42Part0469
    gPool5p42_pool42Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0474 : BasePool := (.node gPool5p42_pool42Part0466
    gPool5p42_pool42Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0475 : BasePool := (.node gPool5p42_pool42Part0459
    gPool5p42_pool42Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0476 : BasePool := (.leaf ⟨((5221, -1472, 3680), (1472,
    6371, 460), (-3680,
    460, 5405)), 2, 1, 20, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0477 : BasePool := (.leaf ⟨((-1749, 6300, -468), (-2340,
    -195, 6120), (5868, 1800,
    2301)), 0, 3, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0478 : BasePool := (.node gPool5p42_pool42Part0476
    gPool5p42_pool42Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0479 : BasePool := (.leaf ⟨((2115, 5112, 3516), (4920,
    -3645, 2340), (3780, 1884,
    -5013)), 0, 5, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0480 : BasePool := (.leaf ⟨((5255, 3410, -1930), (3890,
    -4153, 3254), (470, -3754,
    -5353)), 1, 6, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0481 : BasePool := (.node gPool5p42_pool42Part0479
    gPool5p42_pool42Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0482 : BasePool := (.node gPool5p42_pool42Part0478
    gPool5p42_pool42Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0483 : BasePool := (.leaf ⟨((4519, 4690, -742), (-1358,
    295,
    -6406),
    (-4550, 4570, 1175)), 2, 3, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0484 : BasePool := (.leaf ⟨((-6361, -202, 1570), (-1030,
    5465, -3470),
    (-1202, -3614, -5335)), 2, 4, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0485 : BasePool := (.node gPool5p42_pool42Part0483
    gPool5p42_pool42Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0486 : BasePool := (.leaf ⟨((6089, 2198, 1030), (1910,
    -6055,
    1630), (1498, -1214, -6265)), 2, 4, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0487 : BasePool := (.leaf ⟨((-1175, -5942, -2506), (4550,
    -2569,
    3958), (-4570, -1030, 4585)), 2, 5, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0488 : BasePool := (.node gPool5p42_pool42Part0486
    gPool5p42_pool42Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0489 : BasePool := (.node gPool5p42_pool42Part0485
    gPool5p42_pool42Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0490 : BasePool := (.node gPool5p42_pool42Part0482
    gPool5p42_pool42Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0491 : BasePool := (.leaf ⟨((5209, 3962,
    -370), (-2570, 3815, 4670), (3038, -3566, 4585)), 4, 1, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0492 : BasePool := (.leaf ⟨((6295, 146, -1822),
    (1730, -2585, 5770), (-590, -6022, -2521)), 4, 5, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0493 : BasePool := (.node gPool5p42_pool42Part0491
    gPool5p42_pool42Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0494 : BasePool := (.leaf ⟨((5335, 1570, 3470),
    (-1202, 6361, -1030), (-3614, 202, 5465)), 2, 4, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0495 : BasePool := (.leaf ⟨((2263, 6134, 470), (2134,
    -313, -6190), (-5770, 2290, -2105)), 4, 1, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0496 : BasePool := (.node gPool5p42_pool42Part0494
    gPool5p42_pool42Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0497 : BasePool := (.node gPool5p42_pool42Part0493
    gPool5p42_pool42Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0498 : BasePool := (.leaf ⟨((599, 770,
    -6482), (3682, 5335, 974), (5390, -3730, 55)), 2, 3, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0499 : BasePool := (.leaf ⟨((3815, -70, 5330),
    (5174, 1625, -3682), (-1282, 6350, 1001)), 1, 3, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0500 : BasePool := (.node gPool5p42_pool42Part0498
    gPool5p42_pool42Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0501 : BasePool := (.leaf ⟨((695, 5990, 2570),
    (1850, 2297, -5854), (-6250, 1346, -1447)), 1, 5, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0502 : BasePool := (.leaf ⟨((1895, 2890, -5570),
    (-5090, -2695, -3130), (-3670, 5230, 1465)), 4, 0, 19, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0503 : BasePool := (.node gPool5p42_pool42Part0501
    gPool5p42_pool42Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0504 : BasePool := (.node gPool5p42_pool42Part0500
    gPool5p42_pool42Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0505 : BasePool := (.node gPool5p42_pool42Part0497
    gPool5p42_pool42Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0506 : BasePool := (.node gPool5p42_pool42Part0490
    gPool5p42_pool42Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0507 : BasePool := (.node gPool5p42_pool42Part0475
    gPool5p42_pool42Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0508 : BasePool := (.node gPool5p42_pool42Part0444
    gPool5p42_pool42Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0509 : BasePool := (.node gPool5p42_pool42Part0381
    gPool5p42_pool42Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p42_pool42Part0510 : BasePool := (.node gPool5p42_pool42Part0254
    gPool5p42_pool42Part0509)

/-- Generated certificate root. -/
noncomputable def pool42 : BasePool := gPool5p42_pool42Part0510

theorem pool42_ok : poolValid 19 23 dirs19 dirs23 pool42 = true := by
  decide +kernel

end Sun273568.Quad.Geo5
