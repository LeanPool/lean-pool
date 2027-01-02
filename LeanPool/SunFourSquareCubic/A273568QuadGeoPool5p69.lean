/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable5

/-! # Quad Geo Pool5p69 -/

@[expose] public section

namespace Sun273568.Quad.Geo5
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool69` for the quad geo pool5p69 case. -/
noncomputable abbrev gPool5p69_pool69Part0000 : BasePool := (.leaf ⟨((-3095, 3214, 4802), (-2030,
    -5705, 2510), (5410, -302, 3689)), 2, 5, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0001 : BasePool := (.leaf ⟨((2695, -3878, -4546), (-4010,
    -4871, 1778), (-4430, 2050, -4375)), 2, 6, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0002 : BasePool := (.node gPool5p69_pool69Part0000
    gPool5p69_pool69Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0003 : BasePool := (.leaf ⟨((4535, -2974, 3682),
    (770, 5495, 3490), (-4670, -1982, 4151)), 2, 6, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0004 : BasePool := (.leaf ⟨((-4345, 3190, 3730), (778,
    -4471, 4730), (4846, 3578, 2585)), 4, 1, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0005 : BasePool := (.node gPool5p69_pool69Part0003
    gPool5p69_pool69Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0006 : BasePool := (.node gPool5p69_pool69Part0002
    gPool5p69_pool69Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0007 : BasePool := (.leaf ⟨((5465, 1030, -3470),
    (-3526, 2935, -4682), (818, 5770, 3001)), 4, 3, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0008 : BasePool := (.leaf ⟨((503, -5210, 3946), (5350,
    -1945, -3250), (3754, 3470, 4103)), 4, 3, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0009 : BasePool := (.node gPool5p69_pool69Part0007
    gPool5p69_pool69Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0010 : BasePool := (.leaf ⟨((-1769, 3170, -5458),
    (-5858, -2935, 194), (-2350, 4930, 3625)), 4, 3, 19, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0011 : BasePool := (.leaf ⟨((-2455, 622, 6046), (4990,
    3929, 1622), (-3470, 5210, -1945)), 4, 5, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0012 : BasePool := (.node gPool5p69_pool69Part0010
    gPool5p69_pool69Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0013 : BasePool := (.node gPool5p69_pool69Part0009
    gPool5p69_pool69Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0014 : BasePool := (.node gPool5p69_pool69Part0006
    gPool5p69_pool69Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0015 : BasePool := (.leaf ⟨((5815,
    1622, -2554), (2330, 1129, 6022), (1930, -6250, 425)), 4, 5, 20, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0016 : BasePool := (.leaf ⟨((-217, 3410,
    -5594), (770, -5545, -3410), (-6506, -770, -217)), 2, 3, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0017 : BasePool := (.node gPool5p69_pool69Part0015
    gPool5p69_pool69Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0018 : BasePool := (.leaf ⟨((3943, 2974,
    -4310), (-526, -5143, -4030), (-5210, 2770, -2855)), 1, 1, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0019 : BasePool := (.leaf ⟨((-985, 4430, 4730),
    (1234, 4825, -4262), (-6362, 250, -1559)), 1, 3, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0020 : BasePool := (.node gPool5p69_pool69Part0018
    gPool5p69_pool69Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0021 : BasePool := (.node gPool5p69_pool69Part0017
    gPool5p69_pool69Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0022 : BasePool := (.leaf ⟨((-4105,
    3122, 4046), (3010, 5671, -1322), (-4130, 1030, -4985)), 1, 5, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0023 : BasePool := (.leaf ⟨((1895, 338,
    6266), (-6110, 1591, 1762), (-1430, -6350, 775)), 1, 6, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0024 : BasePool := (.node gPool5p69_pool69Part0022
    gPool5p69_pool69Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0025 : BasePool := (.leaf ⟨((-5929,
    -1922, 2030), (-1870, 6265, 470), (-2078, -154, -6215)), 3, 1, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0026 : BasePool := (.leaf ⟨((-359, 5630,
    -3338), (2638, -2935, -5234), (-5990, -1630, -2105)), 3, 3, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0027 : BasePool := (.node gPool5p69_pool69Part0025
    gPool5p69_pool69Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0028 : BasePool := (.node gPool5p69_pool69Part0024
    gPool5p69_pool69Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0029 : BasePool := (.node gPool5p69_pool69Part0021
    gPool5p69_pool69Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0030 : BasePool := (.node gPool5p69_pool69Part0014
    gPool5p69_pool69Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0031 : BasePool := (.leaf ⟨((-215, 3494, 5542), (6470,
    985,
    -370), (-1030, 5458, -3481)), 3, 5, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0032 : BasePool := (.leaf ⟨((1655, -602, 6314), (1190,
    6439,
    302), (-6230, 1070, 1735)), 3, 5, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0033 : BasePool := (.node gPool5p69_pool69Part0031
    gPool5p69_pool69Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0034 : BasePool := (.leaf ⟨((-6265, 1630, 1030), (1214,
    6055, -2198), (-1498, -1910, -6089)), 4, 2, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0035 : BasePool := (.leaf ⟨((679, -622, -6490), (6430,
    -1015, 770), (-1078, -6446, 505)), 4, 4, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0036 : BasePool := (.node gPool5p69_pool69Part0034
    gPool5p69_pool69Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0037 : BasePool := (.node gPool5p69_pool69Part0033
    gPool5p69_pool69Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0038 : BasePool := (.leaf ⟨((2665, 2402, 5486), (-4030,
    5161, -302), (-4430, -3250, 3575)), 4, 5, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0039 : BasePool := (.leaf ⟨((-1225, 4666, 4438), (-6070,
    -2345, 790), (2150, -3962, 4759)), 4, 5, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0040 : BasePool := (.node gPool5p69_pool69Part0038
    gPool5p69_pool69Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0041 : BasePool := (.leaf ⟨((-1241, -1538, 6250), (-4930,
    -3865, -1930), (4138, -5066, -425)), 1, 1, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0042 : BasePool := (.leaf ⟨((1769, -5458, 3170), (-2350,
    -3625, -4930), (5858, 194, -2935)), 1, 1, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0043 : BasePool := (.node gPool5p69_pool69Part0041
    gPool5p69_pool69Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0044 : BasePool := (.node gPool5p69_pool69Part0040
    gPool5p69_pool69Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0045 : BasePool := (.node gPool5p69_pool69Part0037
    gPool5p69_pool69Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0046 : BasePool := (.leaf ⟨((5063, 1030, 4034), (3670,
    1895,
    -5090), (-1966, 6190, 887)), 3,
    2, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0047 : BasePool := (.leaf ⟨((4055, -4838, 1766), (4090,
    4391, 2638), (-3130, -530, 5735)), 3, 5, 18,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0048 : BasePool := (.node gPool5p69_pool69Part0046
    gPool5p69_pool69Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0049 : BasePool := (.leaf ⟨((1303, 1870, -6146), (4990,
    3655, 2170), (4046, -5110, -697)), 1, 2, 7,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0050 : BasePool := (.leaf ⟨((3383, 5570, -706), (-1870,
    1895, 5990), (5294, -2890, 2567)), 1, 2, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0051 : BasePool := (.node gPool5p69_pool69Part0049
    gPool5p69_pool69Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0052 : BasePool := (.node gPool5p69_pool69Part0048
    gPool5p69_pool69Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0053 : BasePool := (.leaf ⟨((-1511, -4970, 3998), (6202,
    -185, 2114), (-1490, 4270, 4745)), 2, 3,
    9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0054 : BasePool := (.leaf ⟨((5255, -2830, 2710), (3886,
    4345, -2998), (-502, 4010, 5161)), 2, 3, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0055 : BasePool := (.node gPool5p69_pool69Part0053
    gPool5p69_pool69Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0056 : BasePool := (.leaf ⟨((-295, -4690, 4570), (-1358,
    4519, 4550), (-6406, -742, -1175)), 2, 4, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0057 : BasePool := (.leaf ⟨((2455, 3130, -5210), (6074,
    -1465, 1982), (-218, -5570, -3449)), 1, 2, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0058 : BasePool := (.node gPool5p69_pool69Part0056
    gPool5p69_pool69Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0059 : BasePool := (.node gPool5p69_pool69Part0055
    gPool5p69_pool69Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0060 : BasePool := (.node gPool5p69_pool69Part0052
    gPool5p69_pool69Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0061 : BasePool := (.node gPool5p69_pool69Part0045
    gPool5p69_pool69Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0062 : BasePool := (.node gPool5p69_pool69Part0030
    gPool5p69_pool69Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0063 : BasePool := (.leaf ⟨((4151, -1018, -4970), (4150,
    4375, 2570), (2918,
    -4774, 3415)), 2, 4, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0064 : BasePool := (.leaf ⟨((4345, 1510, 4670), (4730,
    -2953, -3446), (1310, 5654,
    -3047)), 2, 6, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0065 : BasePool := (.node gPool5p69_pool69Part0063
    gPool5p69_pool69Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0066 : BasePool := (.leaf ⟨((1609, -5770, 2662), (3638,
    -1415, -5266), (5210,
    2770, 2855)), 3, 2, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0067 : BasePool := (.leaf ⟨((4615, 4430, -1430), (4622,
    -4121, 2150), (554, -2522,
    -6025)), 3, 4, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0068 : BasePool := (.node gPool5p69_pool69Part0066
    gPool5p69_pool69Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0069 : BasePool := (.node gPool5p69_pool69Part0065
    gPool5p69_pool69Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0070 : BasePool := (.leaf ⟨((4105, -3262, 3934), (4690,
    4409, -1238),
    (-2030, 3590, 5095)), 3, 5, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0071 : BasePool := (.leaf ⟨((-2407, 2350, 5626), (-530,
    5945, -2710), (-6074,
    -1450, -1993)), 4, 3, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0072 : BasePool := (.node gPool5p69_pool69Part0070
    gPool5p69_pool69Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0073 : BasePool := (.leaf ⟨((-3001, 4682, 3470), (-5770,
    -2935, -1030),
    (818, -3526, 5465)), 1, 1, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0074 : BasePool := (.leaf ⟨((4999, -2882, -3110), (4030,
    1735, 4870), (-1318,
    -5626, 3095)), 1, 4, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0075 : BasePool := (.node gPool5p69_pool69Part0073
    gPool5p69_pool69Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0076 : BasePool := (.node gPool5p69_pool69Part0072
    gPool5p69_pool69Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0077 : BasePool := (.node gPool5p69_pool69Part0069
    gPool5p69_pool69Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0078 : BasePool := (.leaf ⟨((4135, 1870, -4730), (1342,
    -6281, -1310), (-4906, -142, -4345)), 1, 4, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0079 : BasePool := (.leaf ⟨((-233, -4670, -4594), (5410,
    2455, -2770), (3694, -3890, 3767)), 2, 2, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0080 : BasePool := (.node gPool5p69_pool69Part0078
    gPool5p69_pool69Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0081 : BasePool := (.leaf ⟨((3817, 3730, 3806), (610,
    4345, -4870), (-5294, 3190, 2183)), 2, 2, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0082 : BasePool := (.leaf ⟨((1703, 6110, 1654), (-5650,
    695,
    3250), (2854, -2270, 5447)), 2, 2, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0083 : BasePool := (.node gPool5p69_pool69Part0081
    gPool5p69_pool69Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0084 : BasePool := (.node gPool5p69_pool69Part0080
    gPool5p69_pool69Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0085 : BasePool := (.leaf ⟨((1433, 4730, 4306),
    (-5350, 3305, -1850), (-3506, -3110, 4583)), 2, 3, 20, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0086 : BasePool := (.leaf ⟨((4471, -3578, -3190),
    (4730, 2585, 3730), (-778, -4846, 4345)), 2, 4, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0087 : BasePool := (.node gPool5p69_pool69Part0085
    gPool5p69_pool69Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0088 : BasePool := (.leaf ⟨((695, -6250, -1850),
    (-6470, -887, 566), (-790, 1766, -6263)), 2, 6, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0089 : BasePool := (.leaf ⟨((-2345, 6110, 370), (5330,
    2233, -3094), (-3010, -806, -5767)), 3, 6, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0090 : BasePool := (.node gPool5p69_pool69Part0088
    gPool5p69_pool69Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0091 : BasePool := (.node gPool5p69_pool69Part0087
    gPool5p69_pool69Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0092 : BasePool := (.node gPool5p69_pool69Part0084
    gPool5p69_pool69Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0093 : BasePool := (.node gPool5p69_pool69Part0077
    gPool5p69_pool69Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0094 : BasePool := (.leaf ⟨((695, -6110, -2270), (5650,
    1703, -2854), (3250, -1654, 5447)), 4, 6, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0095 : BasePool := (.leaf ⟨((-4937, -134, -4310), (1366,
    -6263, -1370), (-4090, -1930, 4745)), 1, 4, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0096 : BasePool := (.node gPool5p69_pool69Part0094
    gPool5p69_pool69Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0097 : BasePool := (.leaf ⟨((3305, 5570, 1010), (814,
    -1625,
    6298), (5602, -3050, -1511)), 1, 3, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0098 : BasePool := (.leaf ⟨((-4937, 1366, 4090), (134,
    6263,
    -1930), (-4310, -1370, -4745)), 1, 4, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0099 : BasePool := (.node gPool5p69_pool69Part0097
    gPool5p69_pool69Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0100 : BasePool := (.node gPool5p69_pool69Part0096
    gPool5p69_pool69Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0101 : BasePool := (.leaf ⟨((-3415, 4970, 2570), (2918,
    4151, -4150), (-4774, -1018, -4375)), 1, 4, 5,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0102 : BasePool := (.leaf ⟨((-6295, 1370, 1210), (-1510,
    -6343, -674), (1030, -926, 6407)), 2, 5, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0103 : BasePool := (.node gPool5p69_pool69Part0101
    gPool5p69_pool69Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0104 : BasePool := (.leaf ⟨((2359, -3710, -4862), (-5762,
    -3095, -434), (-2050, 4430, -4375)), 1, 3, 15,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0105 : BasePool := (.leaf ⟨((2857, 3010, -5074), (-3010,
    -4105, -4130), (-5074, 4130, -407)), 2, 2, 17,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0106 : BasePool := (.node gPool5p69_pool69Part0104
    gPool5p69_pool69Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0107 : BasePool := (.node gPool5p69_pool69Part0103
    gPool5p69_pool69Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0108 : BasePool := (.node gPool5p69_pool69Part0100
    gPool5p69_pool69Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0109 : BasePool := (.leaf ⟨((3305, -5530, 1210), (2906,
    455,
    -5858), (4858, 3490,
    2681)), 2, 3, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0110 : BasePool := (.leaf ⟨((-5465, 3526, -818), (1030,
    2935, 5770), (3470, 4682, -3001)),
    1, 6, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0111 : BasePool := (.node gPool5p69_pool69Part0109
    gPool5p69_pool69Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0112 : BasePool := (.leaf ⟨((1961, 4898, -3890), (6190,
    -2105, 470), (-898, -3814, -5255)),
    2, 1, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0113 : BasePool := (.leaf ⟨((-3929, -1622, -4990),
    (-5210,
    1945, 3470), (622, 6046, -2455)), 2, 1,
    10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0114 : BasePool := (.node gPool5p69_pool69Part0112
    gPool5p69_pool69Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0115 : BasePool := (.node gPool5p69_pool69Part0111
    gPool5p69_pool69Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0116 : BasePool := (.leaf ⟨((-5929, 2030, -1922), (-2078,
    -6215, -154), (-1870, 470,
    6265)), 2, 2, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0117 : BasePool := (.leaf ⟨((1687, -50, -6334), (3710,
    -5305, 1030), (-5134, -3850, -1337)),
    2, 2, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0118 : BasePool := (.node gPool5p69_pool69Part0116
    gPool5p69_pool69Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0119 : BasePool := (.leaf ⟨((-2791, -3130, 5038), (-2038,
    5735, 2434), (-5570, -530,
    -3415)), 2, 3, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0120 : BasePool := (.leaf ⟨((-1225, 3566, 5362), (-1070,
    -5495, 3410), (6350, -238,
    1609)), 2, 6, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0121 : BasePool := (.node gPool5p69_pool69Part0119
    gPool5p69_pool69Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0122 : BasePool := (.node gPool5p69_pool69Part0118
    gPool5p69_pool69Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0123 : BasePool := (.node gPool5p69_pool69Part0115
    gPool5p69_pool69Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0124 : BasePool := (.node gPool5p69_pool69Part0108
    gPool5p69_pool69Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0125 : BasePool := (.node gPool5p69_pool69Part0093
    gPool5p69_pool69Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0126 : BasePool := (.node gPool5p69_pool69Part0062
    gPool5p69_pool69Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0127 : BasePool := (.leaf ⟨((-695, 5650,
    -3250), (-3890, 2263, 4766), (5230, 2434, 3113)), 2, 6, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0128 : BasePool := (.leaf ⟨((1289, 6250, -1498),
    (-3898, 1975, 4886), (5110, -70, 4105)), 3, 2, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0129 : BasePool := (.node gPool5p69_pool69Part0127
    gPool5p69_pool69Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0130 : BasePool := (.leaf ⟨((-2681, -3490, 4858),
    (5858, -455, 2906), (-1210, 5530, 3305)), 3, 3, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0131 : BasePool := (.leaf ⟨((6505, 610, -530), (610,
    -887, 6466), (530, -6466, -937)), 1, 6, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0132 : BasePool := (.node gPool5p69_pool69Part0130
    gPool5p69_pool69Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0133 : BasePool := (.node gPool5p69_pool69Part0129
    gPool5p69_pool69Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0134 : BasePool := (.leaf ⟨((4105, -2030, -4690),
    (-2030, 4873, -3886), (4690, 3886, 2423)), 2, 5, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0135 : BasePool := (.leaf ⟨((-4327, -4486, 2030), (4886,
    -3577, 2510), (-610, 3170, 5705)), 1, 1, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0136 : BasePool := (.node gPool5p69_pool69Part0134
    gPool5p69_pool69Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0137 : BasePool := (.leaf ⟨((-3065, -3682, 4474), (1730,
    4249, 4682), (-5530, 3370, -1015)), 3, 5, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0138 : BasePool := (.leaf ⟨((-4759, 3962, -2150), (790,
    -2345,
    -6070), (-4438, -4666, 1225)), 2, 4, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0139 : BasePool := (.node gPool5p69_pool69Part0137
    gPool5p69_pool69Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0140 : BasePool := (.node gPool5p69_pool69Part0136
    gPool5p69_pool69Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0141 : BasePool := (.node gPool5p69_pool69Part0133
    gPool5p69_pool69Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0142 : BasePool := (.leaf ⟨((5815, 2330,
    1930), (2906, -5465, -2158), (842, 2770, -5881)), 3, 3, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0143 : BasePool := (.leaf ⟨((-5095, 1370,
    -3890), (1654, -4985, -3922), (-3778, -4030, 3529)), 2, 3, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0144 : BasePool := (.node gPool5p69_pool69Part0142
    gPool5p69_pool69Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0145 : BasePool := (.leaf ⟨((407,
    -826, 6490), (826, 6457, 770), (-6490, 770, 505)), 2, 4, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0146 : BasePool := (.leaf ⟨((-2119, -3842,
    -4870), (-4430, -2665, 4030), (-4342, 4594, -1735)), 3, 1, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0147 : BasePool := (.node gPool5p69_pool69Part0145
    gPool5p69_pool69Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0148 : BasePool := (.node gPool5p69_pool69Part0144
    gPool5p69_pool69Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0149 : BasePool := (.leaf ⟨((919, 6350, 1342), (-6158,
    425,
    2206), (2050, -1570, 6025)), 3, 2, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0150 : BasePool := (.leaf ⟨((-1129,
    1510, 6278), (778, -6295, 1654), (6410, 1030, 905)), 3, 2, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0151 : BasePool := (.node gPool5p69_pool69Part0149
    gPool5p69_pool69Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0152 : BasePool := (.leaf ⟨((5095,
    4118, 226), (-4090, 4999, 1118), (530, -1010, 6455)), 3, 6, 19, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0153 : BasePool := (.leaf ⟨((1031, -5210,
    -3842), (1258, -3655, 5294), (-6350, -1570, 425)), 4, 2, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0154 : BasePool := (.node gPool5p69_pool69Part0152
    gPool5p69_pool69Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0155 : BasePool := (.node gPool5p69_pool69Part0151
    gPool5p69_pool69Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0156 : BasePool := (.node gPool5p69_pool69Part0148
    gPool5p69_pool69Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0157 : BasePool := (.node gPool5p69_pool69Part0141
    gPool5p69_pool69Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0158 : BasePool := (.leaf ⟨((-1769, -2350, 5858), (-5458,
    3625, -194), (-3170, -4930, -2935)), 4, 2, 12,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0159 : BasePool := (.leaf ⟨((1687, 2390, -5866), (-1450,
    6055, 2050), (6166, 770, 2087)), 4, 3, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0160 : BasePool := (.node gPool5p69_pool69Part0158
    gPool5p69_pool69Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0161 : BasePool := (.leaf ⟨((2057, -3530, -5126), (4790,
    4345, -1070), (3974, -3410, 3943)), 4, 3, 12,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0162 : BasePool := (.leaf ⟨((4345, -1510, -4670), (-4730,
    -2953, -3446), (-1310, 5654, -3047)), 3, 6, 19,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0163 : BasePool := (.node gPool5p69_pool69Part0161
    gPool5p69_pool69Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0164 : BasePool := (.node gPool5p69_pool69Part0160
    gPool5p69_pool69Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0165 : BasePool := (.leaf ⟨((-3065, -5630, 1370), (-1934,
    2455, 5762), (-5462, 2290,
    -2809)), 2, 3, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0166 : BasePool := (.leaf ⟨((2951, 3682, 4550), (-910,
    -4745, 4430), (5782, -2626,
    -1625)), 3, 4, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0167 : BasePool := (.node gPool5p69_pool69Part0165
    gPool5p69_pool69Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0168 : BasePool := (.leaf ⟨((5447, -3250, 1654), (-2270,
    -695, 6110), (-2854,
    -5650, -1703)), 2, 3, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0169 : BasePool := (.leaf ⟨((-905, 170, 6490), (806,
    6505,
    -58), (-6442, 790,
    -919)), 3, 3, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0170 : BasePool := (.node gPool5p69_pool69Part0168
    gPool5p69_pool69Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0171 : BasePool := (.node gPool5p69_pool69Part0167
    gPool5p69_pool69Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0172 : BasePool := (.node gPool5p69_pool69Part0164
    gPool5p69_pool69Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0173 : BasePool := (.leaf ⟨((3529, 3922, -3890), (4030,
    -4985,
    -1370), (-3778, -1654, -5095)), 1, 1, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0174 : BasePool := (.leaf ⟨((-6329, -530, -1622), (-1678,
    3065,
    5546), (310, 5770, -3095)), 1, 2, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0175 : BasePool := (.node gPool5p69_pool69Part0173
    gPool5p69_pool69Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0176 : BasePool := (.leaf ⟨((6455, -490, -1030), (-1030,
    -5047,
    -4054), (-490, 4154, -5047)), 1, 6, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0177 : BasePool := (.leaf ⟨((-919, -6442, 790), (6490,
    -905,
    170),
    (-58, 806, 6505)), 2, 1, 19, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0178 : BasePool := (.node gPool5p69_pool69Part0176
    gPool5p69_pool69Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0179 : BasePool := (.node gPool5p69_pool69Part0175
    gPool5p69_pool69Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0180 : BasePool := (.leaf ⟨((6439, -602, 1070), (-1190,
    -1655,
    6230), (-302, -6314, -1735)), 2, 4, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0181 : BasePool := (.leaf ⟨((919, -58, 6490), (790,
    -6505,
    -170),
    (6442, 806, -905)), 3, 1, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0182 : BasePool := (.node gPool5p69_pool69Part0180
    gPool5p69_pool69Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0183 : BasePool := (.leaf ⟨((7, -2374, -6110), (1274,
    -5993,
    2330),
    (-6430, -1190, 455)), 3, 1, 19, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0184 : BasePool := (.leaf ⟨((1927, 1850, 5986), (-2570,
    5945, -1010),
    (-5714, -2050, 2473)), 3, 2, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0185 : BasePool := (.node gPool5p69_pool69Part0183
    gPool5p69_pool69Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0186 : BasePool := (.node gPool5p69_pool69Part0182
    gPool5p69_pool69Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0187 : BasePool := (.node gPool5p69_pool69Part0179
    gPool5p69_pool69Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0188 : BasePool := (.node gPool5p69_pool69Part0172
    gPool5p69_pool69Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0189 : BasePool := (.node gPool5p69_pool69Part0157
    gPool5p69_pool69Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0190 : BasePool := (.leaf ⟨((-233,
    4670, 4594), (-5410, 2455, -2770), (-3694, -3890, 3767)), 3, 3, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0191 : BasePool := (.leaf ⟨((3865, 5102,
    1414), (-4270, 4039, -2902), (-3130, 790, 5705)), 3, 6, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0192 : BasePool := (.node gPool5p69_pool69Part0190
    gPool5p69_pool69Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0193 : BasePool := (.leaf ⟨((1175, 898,
    6386), (3250, -5689, 202), (5570, 3130, -1465)), 3, 6, 19, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0194 : BasePool := (.leaf ⟨((-5945, 2750, -250),
    (-2050, -4793, -3974), (-1850, -3526, 5207)), 4, 5, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0195 : BasePool := (.node gPool5p69_pool69Part0193
    gPool5p69_pool69Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0196 : BasePool := (.node gPool5p69_pool69Part0192
    gPool5p69_pool69Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0197 : BasePool := (.leaf ⟨((-5255,
    1958, -3394), (3590, 4681, -2858), (1570, -4150, -4825)), 4, 6, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0198 : BasePool := (.leaf ⟨((697, -4046,
    -5110), (-6146, 1303, -1870), (2170, 4990, -3655)), 2, 4, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0199 : BasePool := (.node gPool5p69_pool69Part0197
    gPool5p69_pool69Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0200 : BasePool := (.leaf ⟨((4151,
    1018, 4970), (-4150, 4375, 2570), (-2918, -4774, 3415)), 3, 1, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0201 : BasePool := (.leaf ⟨((-6055, 550,
    -2450), (1910, -3143, -5426), (-1630, -5726, 2743)), 4, 6, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0202 : BasePool := (.node gPool5p69_pool69Part0200
    gPool5p69_pool69Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0203 : BasePool := (.node gPool5p69_pool69Part0199
    gPool5p69_pool69Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0204 : BasePool := (.node gPool5p69_pool69Part0196
    gPool5p69_pool69Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0205 : BasePool := (.leaf ⟨((6025, 698, 2486), (250,
    -6439,
    1202), (2570, -1010, -5945)), 4, 6, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0206 : BasePool := (.leaf ⟨((4153, -3410, 3754), (-3890,
    -5255, -470), (3254, -1930, -5353)), 1, 2, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0207 : BasePool := (.node gPool5p69_pool69Part0205
    gPool5p69_pool69Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0208 : BasePool := (.leaf ⟨((4535, 2702, -3886), (770,
    4889,
    4298), (4670, -3430, 3065)), 1, 6, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0209 : BasePool := (.leaf ⟨((-4345, 1790, 4570), (4642,
    3481, 3050), (-1594, 5258, -3575)), 2, 1, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0210 : BasePool := (.node gPool5p69_pool69Part0208
    gPool5p69_pool69Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0211 : BasePool := (.node gPool5p69_pool69Part0207
    gPool5p69_pool69Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0212 : BasePool := (.leaf ⟨((3367, -2750, -4906), (5390,
    -55, 3730), (-1606, -5950, 2233)), 2, 3, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0213 : BasePool := (.leaf ⟨((-3655, -1258, -5294),
    (-5210,
    -1031, 3842), (-1570, 6350, -425)), 2, 5, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0214 : BasePool := (.node gPool5p69_pool69Part0212
    gPool5p69_pool69Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0215 : BasePool := (.leaf ⟨((-2455, -5210, -3130),
    (-5770,
    937, 2966), (-1910, 3866, -4937)), 3, 5, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0216 : BasePool := (.leaf ⟨((-4055, 4958, -1394), (-1490,
    569, 6358), (4930, 4250, 775)), 3, 6, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0217 : BasePool := (.node gPool5p69_pool69Part0215
    gPool5p69_pool69Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0218 : BasePool := (.node gPool5p69_pool69Part0214
    gPool5p69_pool69Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0219 : BasePool := (.node gPool5p69_pool69Part0211
    gPool5p69_pool69Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0220 : BasePool := (.node gPool5p69_pool69Part0204
    gPool5p69_pool69Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0221 : BasePool := (.leaf ⟨((-6089, 2198, -1030), (1910,
    6055, 1630), (1498, 1214,
    -6265)), 4, 1, 20, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0222 : BasePool := (.leaf ⟨((-3319, -4858, -2890),
    (-1030,
    3815, -5230), (5558, -2194,
    -2695)), 1, 4, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0223 : BasePool := (.node gPool5p69_pool69Part0221
    gPool5p69_pool69Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0224 : BasePool := (.leaf ⟨((-887, -566, 6470), (1766,
    6263,
    790), (-6250, 1850,
    -695)), 2, 1, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0225 : BasePool := (.leaf ⟨((-743, -6074, -2350), (3274,
    -2393, 5150), (-5630, -590,
    3305)), 2, 1, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0226 : BasePool := (.node gPool5p69_pool69Part0224
    gPool5p69_pool69Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0227 : BasePool := (.node gPool5p69_pool69Part0223
    gPool5p69_pool69Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0228 : BasePool := (.leaf ⟨((-1769, -3170, 5458), (5858,
    -2935, 194),
    (2350, 4930, 3625)), 1, 2, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0229 : BasePool := (.leaf ⟨((71, 6050, -2522), (-5122,
    1625,
    3754), (4090,
    1930, 4745)), 2, 2, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0230 : BasePool := (.node gPool5p69_pool69Part0228
    gPool5p69_pool69Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0231 : BasePool := (.leaf ⟨((-1015, -6430, -770), (622,
    679,
    -6490), (6446,
    -1078, 505)), 2, 4, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0232 : BasePool := (.leaf ⟨((-6185, 1778, 1246), (-770,
    1721, -6278), (-2030, -6070,
    -1415)), 3, 6, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0233 : BasePool := (.node gPool5p69_pool69Part0231
    gPool5p69_pool69Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0234 : BasePool := (.node gPool5p69_pool69Part0230
    gPool5p69_pool69Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0235 : BasePool := (.node gPool5p69_pool69Part0227
    gPool5p69_pool69Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0236 : BasePool := (.leaf ⟨((1415, -2030, -6070), (1246,
    6185,
    -1778), (6278, -770, 1721)), 3, 3, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0237 : BasePool := (.leaf ⟨((-2455, 5630, -2290), (1934,
    3065, 5462),
    (5762, 1370, -2809)), 1, 2, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0238 : BasePool := (.node gPool5p69_pool69Part0236
    gPool5p69_pool69Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0239 : BasePool := (.leaf ⟨((3943, 3974, 3410), (5126,
    -2057,
    -3530), (-1070, 4790, -4345)), 4, 1, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0240 : BasePool := (.leaf ⟨((6361, -202, -1570), (1030,
    5465, 3470),
    (1202, -3614, 5335)), 4, 1, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0241 : BasePool := (.node gPool5p69_pool69Part0239
    gPool5p69_pool69Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0242 : BasePool := (.node gPool5p69_pool69Part0238
    gPool5p69_pool69Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0243 : BasePool := (.leaf ⟨((2809, 5462, 2290), (1370,
    -3065,
    5630), (5762, -1934, -2455)), 3, 1, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0244 : BasePool := (.leaf ⟨((5143, 2770, 2974), (4030,
    -2855,
    -4310), (-526, 5210, -3943)), 1, 2, 20, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0245 : BasePool := (.node gPool5p69_pool69Part0243
    gPool5p69_pool69Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0246 : BasePool := (.leaf ⟨((-3911, 2302, -4730), (-3170,
    -5735, -170), (-4198, 2186, 4535)), 1, 1, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0247 : BasePool := (.leaf ⟨((4535, 170, 4730), (2186,
    5735,
    -2302), (-4198, 3170, 3911)), 1, 2, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0248 : BasePool := (.node gPool5p69_pool69Part0246
    gPool5p69_pool69Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0249 : BasePool := (.node gPool5p69_pool69Part0245
    gPool5p69_pool69Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0250 : BasePool := (.node gPool5p69_pool69Part0242
    gPool5p69_pool69Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0251 : BasePool := (.node gPool5p69_pool69Part0235
    gPool5p69_pool69Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0252 : BasePool := (.node gPool5p69_pool69Part0220
    gPool5p69_pool69Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0253 : BasePool := (.node gPool5p69_pool69Part0189
    gPool5p69_pool69Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0254 : BasePool := (.node gPool5p69_pool69Part0126
    gPool5p69_pool69Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0255 : BasePool := (.leaf ⟨((5735, 2822, 1454), (170,
    -3271,
    5678), (3170, -4930, -2935)), 1, 6, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0256 : BasePool := (.leaf ⟨((-3047, -3446, 4670), (-5654,
    2953, -1510), (-1310, -4730, -4345)), 2, 1, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0257 : BasePool := (.node gPool5p69_pool69Part0255
    gPool5p69_pool69Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0258 : BasePool := (.leaf ⟨((-4519, 1358, -4550), (-4690,
    -295, 4570), (742, 6406, 1175)), 2, 1, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0259 : BasePool := (.leaf ⟨((-4121, 2722, 4310), (-5090,
    -1895, -3670), (-278, -5654, 3305)), 2, 1, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0260 : BasePool := (.node gPool5p69_pool69Part0258
    gPool5p69_pool69Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0261 : BasePool := (.node gPool5p69_pool69Part0257
    gPool5p69_pool69Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0262 : BasePool := (.leaf ⟨((6265, -1802, 686), (470,
    3689,
    5398), (-1870, -5110, 3655)), 2, 6, 20,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0263 : BasePool := (.leaf ⟨((3463, 2834, -4790), (-1534,
    -4937, -4030), (-5350, 3250, -1945)), 3, 1, 16,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0264 : BasePool := (.node gPool5p69_pool69Part0262
    gPool5p69_pool69Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0265 : BasePool := (.leaf ⟨((-2633, -1570, 5794), (2830,
    5255, 2710), (-5294, 3590, -1433)), 3, 3,
    18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0266 : BasePool := (.leaf ⟨((3481, -5458, 1030), (-370,
    985,
    6470), (-5542, -3494, 215)), 3, 4, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0267 : BasePool := (.node gPool5p69_pool69Part0265
    gPool5p69_pool69Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0268 : BasePool := (.node gPool5p69_pool69Part0264
    gPool5p69_pool69Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0269 : BasePool := (.node gPool5p69_pool69Part0261
    gPool5p69_pool69Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0270 : BasePool := (.leaf ⟨((3529, -3922, -3890), (-4030,
    -4985, 1370), (-3778, 1654,
    -5095)), 3, 4, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0271 : BasePool := (.leaf ⟨((425, -6158, -2206), (6350,
    919,
    -1342), (1570, -2050, 6025)),
    3, 6, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0272 : BasePool := (.node gPool5p69_pool69Part0270
    gPool5p69_pool69Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0273 : BasePool := (.leaf ⟨((3271, -3022, -4810), (5090,
    -905, 4030), (-2522, -5746,
    1895)), 4, 1, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0274 : BasePool := (.leaf ⟨((2935, -4930, 3170), (-5678,
    -3271, 170), (1454, -2822,
    -5735)), 4, 4, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0275 : BasePool := (.node gPool5p69_pool69Part0273
    gPool5p69_pool69Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0276 : BasePool := (.node gPool5p69_pool69Part0272
    gPool5p69_pool69Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0277 : BasePool := (.leaf ⟨((-4345, -4730, -1310),
    (-1510,
    2953, -5654),
    (4670, -3446, -3047)), 4, 6, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0278 : BasePool := (.leaf ⟨((-295, -5518, -3526), (1010,
    3449, -5482),
    (6470, -790, 695)), 1, 6, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0279 : BasePool := (.node gPool5p69_pool69Part0277
    gPool5p69_pool69Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0280 : BasePool := (.leaf ⟨((4615, 554, -4622), (1430,
    6025,
    2150),
    (4430, -2522, 4121)), 3, 6, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0281 : BasePool := (.leaf ⟨((-1687, 5134, -3710), (-6334,
    -1337, 1030), (50,
    3850, 5305)), 4, 1, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0282 : BasePool := (.node gPool5p69_pool69Part0280
    gPool5p69_pool69Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0283 : BasePool := (.node gPool5p69_pool69Part0279
    gPool5p69_pool69Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0284 : BasePool := (.node gPool5p69_pool69Part0276
    gPool5p69_pool69Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0285 : BasePool := (.node gPool5p69_pool69Part0269
    gPool5p69_pool69Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0286 : BasePool := (.leaf ⟨((-5209, -3890, 838),
    (-1538, 695, -6334), (3670, -5230, -1465)), 4, 2, 19, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0287 : BasePool := (.leaf ⟨((3865, -5102, -1414),
    (4270, 4039, -2902), (3130, 790, 5705)), 2, 6, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0288 : BasePool := (.node gPool5p69_pool69Part0286
    gPool5p69_pool69Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0289 : BasePool := (.leaf ⟨((-6169, -2050, -842),
    (1742, -6025, 1906), (-1370, 1570, 6215)), 2, 2, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0290 : BasePool := (.leaf ⟨((4327, -4886, -610), (-4486,
    -3577, -3170), (2030, 2510, -5705)), 2, 4, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0291 : BasePool := (.node gPool5p69_pool69Part0289
    gPool5p69_pool69Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0292 : BasePool := (.node gPool5p69_pool69Part0288
    gPool5p69_pool69Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0293 : BasePool := (.leaf ⟨((3625, -4250,
    3430), (1078, -3479, -5450), (5354, 3578, -1225)), 1, 4, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0294 : BasePool := (.leaf ⟨((-6457, -826,
    -770), (826, -407, -6490), (770, -6490, 505)), 2, 1, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0295 : BasePool := (.node gPool5p69_pool69Part0293
    gPool5p69_pool69Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0296 : BasePool := (.leaf ⟨((1303, 4046,
    4990), (6146, 697, -2170), (-1870, 5110, -3655)), 3, 4, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0297 : BasePool := (.leaf ⟨((-5705, -790, 3130),
    (2902, -4039, 4270), (1414, 5102, 3865)), 3, 1, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0298 : BasePool := (.node gPool5p69_pool69Part0296
    gPool5p69_pool69Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0299 : BasePool := (.node gPool5p69_pool69Part0295
    gPool5p69_pool69Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0300 : BasePool := (.node gPool5p69_pool69Part0292
    gPool5p69_pool69Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0301 : BasePool := (.leaf ⟨((4375,
    4546, -1778), (-4430, 2695, -4010), (-2050, 3878, 4871)), 1, 6, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0302 : BasePool := (.leaf ⟨((2567, -706,
    -5990), (-5294, -3383, -1870), (-2890, 5570, -1895)), 2, 4, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0303 : BasePool := (.node gPool5p69_pool69Part0301
    gPool5p69_pool69Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0304 : BasePool := (.leaf ⟨((3575,
    -1594, -5258), (-4570, -4345, -1790), (-3050, 4642, -3481)), 2, 6, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0305 : BasePool := (.leaf ⟨((-5801,
    -118, -3050), (-2890, -1895, 5570), (-982, 6274, 1625)), 3, 1, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0306 : BasePool := (.node gPool5p69_pool69Part0304
    gPool5p69_pool69Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0307 : BasePool := (.node gPool5p69_pool69Part0303
    gPool5p69_pool69Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0308 : BasePool := (.leaf ⟨((5431, -3058, -2030), (3410,
    5545, 770), (1358, -1694, 6185)), 3, 4, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0309 : BasePool := (.leaf ⟨((-4745,
    -910, 4430), (3682, 2951, 4550), (-2626, 5782, -1625)), 4, 1, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0310 : BasePool := (.node gPool5p69_pool69Part0308
    gPool5p69_pool69Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0311 : BasePool := (.leaf ⟨((6263,
    -1730, -866), (-1790, -6295, -370), (-734, 590, -6487)), 4, 2, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0312 : BasePool := (.leaf ⟨((6391, -910,
    -1138), (-638, 2855, -5866), (1310, 5830, 2695)), 4, 3, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0313 : BasePool := (.node gPool5p69_pool69Part0311
    gPool5p69_pool69Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0314 : BasePool := (.node gPool5p69_pool69Part0310
    gPool5p69_pool69Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0315 : BasePool := (.node gPool5p69_pool69Part0307
    gPool5p69_pool69Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0316 : BasePool := (.node gPool5p69_pool69Part0300
    gPool5p69_pool69Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0317 : BasePool := (.node gPool5p69_pool69Part0285
    gPool5p69_pool69Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0318 : BasePool := (.leaf ⟨((-5255, 3890, 470), (898,
    1961,
    -6190), (-3814, -4898, -2105)), 4, 4,
    12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0319 : BasePool := (.leaf ⟨((-4345, -1790, 4570), (-4642,
    3481, -3050), (-1594, -5258, -3575)), 4, 4, 17,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0320 : BasePool := (.node gPool5p69_pool69Part0318
    gPool5p69_pool69Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0321 : BasePool := (.leaf ⟨((-295, 5782, 3074), (-490,
    3049,
    -5782), (-6530, -490, 295)), 3, 6, 13,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0322 : BasePool := (.leaf ⟨((6185, -70, 2170), (-1162,
    -5641, 3130), (1834, -3338, -5335)), 2, 1, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0323 : BasePool := (.node gPool5p69_pool69Part0321
    gPool5p69_pool69Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0324 : BasePool := (.node gPool5p69_pool69Part0320
    gPool5p69_pool69Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0325 : BasePool := (.leaf ⟨((3305, 5326, -1918), (1730,
    -3065, -5530), (-5390, 2282, -2951)), 3, 6,
    4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0326 : BasePool := (.leaf ⟨((-695, -5650, 3250), (3890,
    2263, 4766), (-5230, 2434, 3113)), 3, 6, 19, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0327 : BasePool := (.node gPool5p69_pool69Part0325
    gPool5p69_pool69Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0328 : BasePool := (.leaf ⟨((1945, -5350, -3250), (-4790,
    -3463, 2834), (-4030, 1534, -4937)), 4, 6, 17,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0329 : BasePool := (.leaf ⟨((295, 4930, -4310), (-6494,
    775,
    442), (842, 4250, 4919)), 1, 3, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0330 : BasePool := (.node gPool5p69_pool69Part0328
    gPool5p69_pool69Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0331 : BasePool := (.node gPool5p69_pool69Part0327
    gPool5p69_pool69Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0332 : BasePool := (.node gPool5p69_pool69Part0324
    gPool5p69_pool69Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0333 : BasePool := (.leaf ⟨((-6263, -1850, -566), (790,
    -695, -6470), (1766, -6250, 887)),
    1, 3, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0334 : BasePool := (.leaf ⟨((6263, 1490, -1234), (-50,
    -4055, -5150), (-1934, 4930, -3863)), 1, 3,
    13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0335 : BasePool := (.node gPool5p69_pool69Part0333
    gPool5p69_pool69Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0336 : BasePool := (.leaf ⟨((-5335, 3446, 1622), (1430,
    -775, 6350), (3530, 5522, -121)), 1, 6,
    12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0337 : BasePool := (.leaf ⟨((-377, -6386, 1430), (5714,
    377,
    3190), (-3190, 1430, 5545)), 2, 1, 17,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0338 : BasePool := (.node gPool5p69_pool69Part0336
    gPool5p69_pool69Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0339 : BasePool := (.node gPool5p69_pool69Part0335
    gPool5p69_pool69Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0340 : BasePool := (.leaf ⟨((-601, 350, -6518), (-6418,
    -1225, 526), (-1190, 6430, 455)), 2,
    2, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0341 : BasePool := (.leaf ⟨((2423, -4690, 3886), (4690,
    4105, 2030), (-3886, 2030, 4873)), 2, 3, 5,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0342 : BasePool := (.node gPool5p69_pool69Part0340
    gPool5p69_pool69Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0343 : BasePool := (.leaf ⟨((5671, 1030, 3122), (1322,
    4985,
    -4046), (-3010, 4130, 4105)), 2, 3, 15,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0344 : BasePool := (.leaf ⟨((2935, -1454, 5678), (3170,
    5735, -170), (-4930, 2822, 3271)), 2, 5, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0345 : BasePool := (.node gPool5p69_pool69Part0343
    gPool5p69_pool69Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0346 : BasePool := (.node gPool5p69_pool69Part0342
    gPool5p69_pool69Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0347 : BasePool := (.node gPool5p69_pool69Part0339
    gPool5p69_pool69Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0348 : BasePool := (.node gPool5p69_pool69Part0332
    gPool5p69_pool69Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0349 : BasePool := (.leaf ⟨((-2935, 194, -5858), (-4930,
    -3625, 2350), (-3170, 5458,
    1769)), 2, 5, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0350 : BasePool := (.leaf ⟨((-5689, 3250, -202), (898,
    1175,
    -6386), (-3130, -5570,
    -1465)), 3, 2, 20, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0351 : BasePool := (.node gPool5p69_pool69Part0349
    gPool5p69_pool69Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0352 : BasePool := (.leaf ⟨((-1945, 6250, 350), (2330,
    1063,
    -6034), (-5810,
    -1666, -2537)), 3, 6, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0353 : BasePool := (.leaf ⟨((-1897, -746, -6230), (-554,
    6503, -610), (6250, 350,
    -1945)), 4, 1, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0354 : BasePool := (.node gPool5p69_pool69Part0352
    gPool5p69_pool69Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0355 : BasePool := (.node gPool5p69_pool69Part0351
    gPool5p69_pool69Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0356 : BasePool := (.leaf ⟨((775, -4930, 4250), (1394,
    -4055, -4958),
    (6358, 1490, 569)), 4, 2, 20, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0357 : BasePool := (.leaf ⟨((5255, 2830, 2710), (-3886,
    4345, 2998), (-502,
    -4010, 5161)), 4, 3, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0358 : BasePool := (.node gPool5p69_pool69Part0356
    gPool5p69_pool69Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0359 : BasePool := (.leaf ⟨((-4937, -1534, -4030), (2834,
    3463, -4790),
    (3250, -5350, -1945)), 4, 4, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0360 : BasePool := (.leaf ⟨((6215, 1594, 1342), (-1370,
    -55,
    6410), (1570,
    -6358, 281)), 4, 5, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0361 : BasePool := (.node gPool5p69_pool69Part0359
    gPool5p69_pool69Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0362 : BasePool := (.node gPool5p69_pool69Part0358
    gPool5p69_pool69Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0363 : BasePool := (.node gPool5p69_pool69Part0355
    gPool5p69_pool69Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0364 : BasePool := (.leaf ⟨((-215, 5542, -3494), (-1030,
    -3481, -5458), (-6470, 370, 985)), 1, 5, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0365 : BasePool := (.leaf ⟨((-2855, -2662, 5266), (-5210,
    -1609,
    -3638), (2770, -5770, -1415)), 3, 6, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0366 : BasePool := (.node gPool5p69_pool69Part0364
    gPool5p69_pool69Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0367 : BasePool := (.leaf ⟨((2455, -2770, -5410), (-3394,
    -5465, 1258), (-5042, 2330, -3481)), 4, 2, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0368 : BasePool := (.leaf ⟨((6343, -1510, 674), (1370,
    6295,
    1210), (-926, -1030, 6407)), 4, 2, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0369 : BasePool := (.node gPool5p69_pool69Part0367
    gPool5p69_pool69Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0370 : BasePool := (.node gPool5p69_pool69Part0366
    gPool5p69_pool69Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0371 : BasePool := (.leaf ⟨((3767, 790, 5306), (2170,
    5705, -2390), (-4906, 3130, 3017)), 3, 2, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0372 : BasePool := (.leaf ⟨((3271, 2522, 5090), (-4810,
    -1895,
    4030), (3022, -5746, 905)), 4, 4, 19, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0373 : BasePool := (.node gPool5p69_pool69Part0371
    gPool5p69_pool69Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0374 : BasePool := (.leaf ⟨((3337, 2434, -5090), (-3166,
    -4087,
    -4030), (-4670, 4510, -905)), 1, 4, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0375 : BasePool := (.leaf ⟨((6391, -1138, 910), (-1310,
    -2695,
    5830), (-638, -5866, -2855)), 3, 4, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0376 : BasePool := (.node gPool5p69_pool69Part0374
    gPool5p69_pool69Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0377 : BasePool := (.node gPool5p69_pool69Part0373
    gPool5p69_pool69Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0378 : BasePool := (.node gPool5p69_pool69Part0370
    gPool5p69_pool69Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0379 : BasePool := (.node gPool5p69_pool69Part0363
    gPool5p69_pool69Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0380 : BasePool := (.node gPool5p69_pool69Part0348
    gPool5p69_pool69Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0381 : BasePool := (.node gPool5p69_pool69Part0317
    gPool5p69_pool69Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0382 : BasePool := (.leaf ⟨((295, 1010, 6470), (4930,
    -4297,
    446), (4310, 4846, -953)), 4, 6, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0383 : BasePool := (.leaf ⟨((-5735, -170, -3170), (2186,
    4535, -4198), (2302, -4730, -3911)), 1, 3, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0384 : BasePool := (.node gPool5p69_pool69Part0382
    gPool5p69_pool69Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0385 : BasePool := (.leaf ⟨((2455, 2770, 5410), (3394,
    -5465, 1258), (5042, 2330, -3481)), 1, 3, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0386 : BasePool := (.leaf ⟨((-359, -5630, -3338), (-2638,
    -2935, 5234), (-5990, 1630, -2105)), 1, 3, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0387 : BasePool := (.node gPool5p69_pool69Part0385
    gPool5p69_pool69Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0388 : BasePool := (.node gPool5p69_pool69Part0384
    gPool5p69_pool69Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0389 : BasePool := (.leaf ⟨((-2057, -4790, -3974), (3530,
    -4345, 3410), (-5126, -1070, 3943)), 1, 3, 14,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0390 : BasePool := (.leaf ⟨((-5161, 590, 3998), (-3698,
    -3305, -4286), (1630, -5630, 2935)), 1, 3, 19, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0391 : BasePool := (.node gPool5p69_pool69Part0389
    gPool5p69_pool69Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0392 : BasePool := (.leaf ⟨((-1735, -5626, 2882), (4870,
    -3095, -3110), (4030, 1318, 4999)), 1, 5, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0393 : BasePool := (.leaf ⟨((4055, 50, 5150), (5150,
    -103,
    -4054), (50, 6554, -103)), 1, 5, 19, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0394 : BasePool := (.node gPool5p69_pool69Part0392
    gPool5p69_pool69Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0395 : BasePool := (.node gPool5p69_pool69Part0391
    gPool5p69_pool69Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0396 : BasePool := (.node gPool5p69_pool69Part0388
    gPool5p69_pool69Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0397 : BasePool := (.leaf ⟨((-2455, -2290, -5630),
    (-5762,
    2809, 1370), (1934, 5462, -3065)), 2, 1,
    16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0398 : BasePool := (.leaf ⟨((-2791, -5038, 3130), (-5570,
    3415, 530), (-2038, -2434, -5735)), 2, 1, 18,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0399 : BasePool := (.node gPool5p69_pool69Part0397
    gPool5p69_pool69Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0400 : BasePool := (.leaf ⟨((-6185, -1694, 1358), (770,
    -5545, -3410), (2030, -3058, 5431)), 2, 5,
    5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0401 : BasePool := (.leaf ⟨((-3815, 4306, -3142), (4130,
    -55, -5090), (-3370, -4942, -2681)), 2, 5, 9,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0402 : BasePool := (.node gPool5p69_pool69Part0400
    gPool5p69_pool69Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0403 : BasePool := (.node gPool5p69_pool69Part0399
    gPool5p69_pool69Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0404 : BasePool := (.leaf ⟨((3751, 1430, 5182), (4282,
    -4615, -1826), (3250, 4430, -3575)),
    3, 3, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0405 : BasePool := (.leaf ⟨((-5321, -3022, 2350), (-2830,
    5815, 1070), (-2578, -146, -6025)), 3,
    4, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0406 : BasePool := (.node gPool5p69_pool69Part0404
    gPool5p69_pool69Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0407 : BasePool := (.leaf ⟨((1895, 6274, -118), (-5570,
    1625, -3050), (-2890, 982, 5801)), 3,
    5, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0408 : BasePool := (.leaf ⟨((5705, -2510, 2030), (-3170,
    -3577, 4486), (-610, -4886, -4327)), 3, 6,
    15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0409 : BasePool := (.node gPool5p69_pool69Part0407
    gPool5p69_pool69Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0410 : BasePool := (.node gPool5p69_pool69Part0406
    gPool5p69_pool69Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0411 : BasePool := (.node gPool5p69_pool69Part0403
    gPool5p69_pool69Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0412 : BasePool := (.node gPool5p69_pool69Part0396
    gPool5p69_pool69Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0413 : BasePool := (.leaf ⟨((-5881, -842, 2770), (-1930,
    5815, -2330),
    (-2158, -2906, -5465)), 4, 4, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0414 : BasePool := (.leaf ⟨((-2935, -422, -5846), (-4570,
    -3929, 2578),
    (-3670, 5230, 1465)), 4, 5, 19, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0415 : BasePool := (.node gPool5p69_pool69Part0413
    gPool5p69_pool69Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0416 : BasePool := (.leaf ⟨((-5353, 3746, 530), (-3646,
    -5353,
    1010), (1010, 530, 6455)), 1, 1, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0417 : BasePool := (.leaf ⟨((3193, 4510, 3526), (4510,
    505,
    -4730),
    (-3526, 4730, -2857)), 1, 3, 20, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0418 : BasePool := (.node gPool5p69_pool69Part0416
    gPool5p69_pool69Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0419 : BasePool := (.node gPool5p69_pool69Part0415
    gPool5p69_pool69Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0420 : BasePool := (.leaf ⟨((4345, 4570, -1790), (-4010,
    1927, -4814), (-2830, 4286, 4073)), 1, 5, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0421 : BasePool := (.leaf ⟨((6215, -2038, -434), (-470,
    -41,
    -6538), (2030, 6230, -185)), 2, 5, 20, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0422 : BasePool := (.node gPool5p69_pool69Part0420
    gPool5p69_pool69Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0423 : BasePool := (.leaf ⟨((-3065, 1370, -5630), (3386,
    -4745, -2998), (-4702, -4310, 1511)), 3, 3, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0424 : BasePool := (.leaf ⟨((-3305, 350, 5650), (-4690,
    -3833,
    -2506), (3170, -5306, 2183)), 3, 6, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0425 : BasePool := (.node gPool5p69_pool69Part0423
    gPool5p69_pool69Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0426 : BasePool := (.node gPool5p69_pool69Part0422
    gPool5p69_pool69Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0427 : BasePool := (.node gPool5p69_pool69Part0419
    gPool5p69_pool69Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0428 : BasePool := (.leaf ⟨((-4681, 4150,
    1958), (-2858, -4825, 3394), (3590, 1570, 5255)), 3, 3, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0429 : BasePool := (.leaf ⟨((-2345, 4274, 4382),
    (-370, 4585, -4670), (-6110, -1918, -1399)), 4, 5, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0430 : BasePool := (.node gPool5p69_pool69Part0428
    gPool5p69_pool69Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0431 : BasePool := (.leaf ⟨((2695, -3130,
    5090), (5450, 3577, -686), (-2450, 4514, 4073)), 4, 6, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0432 : BasePool := (.leaf ⟨((-1897, -5146, 3590),
    (5254, -3353, -2030), (3430, 2290, 5095)), 1, 1, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0433 : BasePool := (.node gPool5p69_pool69Part0431
    gPool5p69_pool69Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0434 : BasePool := (.node gPool5p69_pool69Part0430
    gPool5p69_pool69Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0435 : BasePool := (.leaf ⟨((-1945,
    -1622, -6046), (-5210, 3929, 622), (3470, 4990, -2455)), 3, 5, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0436 : BasePool := (.leaf ⟨((-3305, -350,
    5650), (4690, -3833, 2506), (3170, 5306, 2183)), 1, 5, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0437 : BasePool := (.node gPool5p69_pool69Part0435
    gPool5p69_pool69Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0438 : BasePool := (.leaf ⟨((425, -3842,
    5294), (6350, -1031, -1258), (1570, 5210, 3655)), 3, 5, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0439 : BasePool := (.leaf ⟨((-3305, 1246, -5522),
    (3170, 5705, -610), (4690, -2978, -3479)), 1, 5, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0440 : BasePool := (.node gPool5p69_pool69Part0438
    gPool5p69_pool69Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0441 : BasePool := (.node gPool5p69_pool69Part0437
    gPool5p69_pool69Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0442 : BasePool := (.node gPool5p69_pool69Part0434
    gPool5p69_pool69Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0443 : BasePool := (.node gPool5p69_pool69Part0427
    gPool5p69_pool69Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0444 : BasePool := (.node gPool5p69_pool69Part0412
    gPool5p69_pool69Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0445 : BasePool := (.leaf ⟨((4105, -4046, -3122), (-4130,
    -4985, 1030), (-3010, 1322, -5671)), 1, 6, 1,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0446 : BasePool := (.leaf ⟨((4471, -3190, -3578), (-778,
    4345, -4846), (4730, 3730, 2585)), 3, 3, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0447 : BasePool := (.node gPool5p69_pool69Part0445
    gPool5p69_pool69Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0448 : BasePool := (.leaf ⟨((-3913, 3934, -3490), (2834,
    -2087, -5530), (-4430, -4810, -455)), 3, 4, 2,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0449 : BasePool := (.leaf ⟨((4265, 4906, 842), (1030,
    215,
    -6470), (-4870, 4342, -631)), 3, 6, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0450 : BasePool := (.node gPool5p69_pool69Part0448
    gPool5p69_pool69Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0451 : BasePool := (.node gPool5p69_pool69Part0447
    gPool5p69_pool69Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0452 : BasePool := (.leaf ⟨((-6391, -638, -1310), (910,
    2855, -5830), (1138, -5866, -2695)), 4, 1,
    13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0453 : BasePool := (.leaf ⟨((1129, -778, 6410), (-1510,
    6295, 1030), (-6278, -1654, 905)), 4, 1, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0454 : BasePool := (.node gPool5p69_pool69Part0452
    gPool5p69_pool69Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0455 : BasePool := (.leaf ⟨((-569, -4150, 5042), (-2458,
    4825, 3694), (-6050, -1570, -1975)), 4, 3, 15,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0456 : BasePool := (.leaf ⟨((-887, 3050, -5734), (3050,
    5305, 2350), (5734, -2350, -2137)), 4, 3, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0457 : BasePool := (.node gPool5p69_pool69Part0455
    gPool5p69_pool69Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0458 : BasePool := (.node gPool5p69_pool69Part0454
    gPool5p69_pool69Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0459 : BasePool := (.node gPool5p69_pool69Part0451
    gPool5p69_pool69Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0460 : BasePool := (.leaf ⟨((-6391, 1138, 910), (1310,
    2695,
    5830), (638, 5866, -2855)), 4,
    4, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0461 : BasePool := (.leaf ⟨((-41, -2662, 5990), (-4730,
    -4135, -1870), (4538, -4334, -1895)), 4, 4,
    20, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0462 : BasePool := (.node gPool5p69_pool69Part0460
    gPool5p69_pool69Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0463 : BasePool := (.leaf ⟨((-3625, 1342, -5294), (2350,
    6119, -58), (4930, -1930, -3865)), 4, 5,
    10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0464 : BasePool := (.leaf ⟨((5335, 1202, 3614), (-1570,
    6361, 202), (-3470, -1030, 5465)), 4, 6, 4,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0465 : BasePool := (.node gPool5p69_pool69Part0463
    gPool5p69_pool69Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0466 : BasePool := (.node gPool5p69_pool69Part0462
    gPool5p69_pool69Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0467 : BasePool := (.leaf ⟨((-1895, 5654, -2722), (3670,
    3305, 4310), (5090, -278, -4121)),
    4, 6, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0468 : BasePool := (.leaf ⟨((-695, 4514, -4702), (-2270,
    4265, 4430), (6110, 2098, 1111)), 4, 6, 8,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0469 : BasePool := (.node gPool5p69_pool69Part0467
    gPool5p69_pool69Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0470 : BasePool := (.leaf ⟨((4871, 1190, -4222), (1478,
    5495, 3254), (4130, -3370, 3815)), 1, 2, 7,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0471 : BasePool := (.leaf ⟨((2695, 3130, -5090), (-826,
    -5335, -3718), (-5918, 2170, -1799)), 1, 2, 14,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0472 : BasePool := (.node gPool5p69_pool69Part0470
    gPool5p69_pool69Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0473 : BasePool := (.node gPool5p69_pool69Part0469
    gPool5p69_pool69Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0474 : BasePool := (.node gPool5p69_pool69Part0466
    gPool5p69_pool69Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0475 : BasePool := (.node gPool5p69_pool69Part0459
    gPool5p69_pool69Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0476 : BasePool := (.leaf ⟨((5095, 4090, -530), (1370,
    -2473, -5914),
    (-3890, 4486, -2777)), 1, 5, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0477 : BasePool := (.leaf ⟨((-4265, -3278, -3746), (2270,
    -5671, 2378),
    (-4430, 250, 4825)), 1, 6, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0478 : BasePool := (.node gPool5p69_pool69Part0476
    gPool5p69_pool69Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0479 : BasePool := (.leaf ⟨((5879, -2878, -350), (2290,
    5095, -3430),
    (1778, 2954, 5575)), 2, 1, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0480 : BasePool := (.leaf ⟨((-3575, 3250, 4430), (5182,
    3751, 1430), (-1826,
    4282, -4615)), 2, 1, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0481 : BasePool := (.node gPool5p69_pool69Part0479
    gPool5p69_pool69Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0482 : BasePool := (.node gPool5p69_pool69Part0478
    gPool5p69_pool69Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0483 : BasePool := (.leaf ⟨((-2695, -5830, -1310),
    (-5866,
    2855,
    -638), (1138, 910, -6391)), 2, 2, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0484 : BasePool := (.leaf ⟨((-6089, -770, -2302), (-2402,
    1015, 6014),
    (-350, 6430, -1225)), 2, 2, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0485 : BasePool := (.node gPool5p69_pool69Part0483
    gPool5p69_pool69Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0486 : BasePool := (.leaf ⟨((5753, 3050, 754), (3110,
    -5305,
    -2270),
    (-446, 2350, -6103)), 2, 2, 20, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0487 : BasePool := (.leaf ⟨((-553, -4546, 4690), (146,
    4697,
    4570), (-6530,
    490, -295)), 2, 4, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0488 : BasePool := (.node gPool5p69_pool69Part0486
    gPool5p69_pool69Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0489 : BasePool := (.node gPool5p69_pool69Part0485
    gPool5p69_pool69Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0490 : BasePool := (.node gPool5p69_pool69Part0482
    gPool5p69_pool69Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0491 : BasePool := (.leaf ⟨((-4345, -4870, 610), (-3190,
    2183,
    -5294), (3730, -3806, -3817)), 2, 6, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0492 : BasePool := (.leaf ⟨((6439, 602, -1070), (1190,
    -1655, 6230),
    (302, -6314, -1735)), 3, 1, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0493 : BasePool := (.node gPool5p69_pool69Part0491
    gPool5p69_pool69Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0494 : BasePool := (.leaf ⟨((-3815, -1030, 5230), (746,
    6265, 1778),
    (-5278, 1630, -3529)), 3, 2, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0495 : BasePool := (.leaf ⟨((1511, -1490, -6202), (-3998,
    4745, -2114),
    (4970, 4270, 185)), 3, 2, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0496 : BasePool := (.node gPool5p69_pool69Part0494
    gPool5p69_pool69Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0497 : BasePool := (.node gPool5p69_pool69Part0493
    gPool5p69_pool69Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0498 : BasePool := (.leaf ⟨((-1639, -5990, -2098), (1402,
    -2455, 5914), (-6190, 1030, 1895)), 3, 3, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0499 : BasePool := (.leaf ⟨((905, -806, -6442), (-170,
    -6505,
    790), (-6490, 58, -919)), 3, 6, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0500 : BasePool := (.node gPool5p69_pool69Part0498
    gPool5p69_pool69Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0501 : BasePool := (.leaf ⟨((-1639, -4802, 4150), (4670,
    -3815,
    -2570), (4298, 2314, 4375)), 4, 1, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0502 : BasePool := (.leaf ⟨((743, -5630, 3274), (-2350,
    -3305, -5150),
    (6074, -590, -2393)), 4, 2, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0503 : BasePool := (.node gPool5p69_pool69Part0501
    gPool5p69_pool69Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0504 : BasePool := (.node gPool5p69_pool69Part0500
    gPool5p69_pool69Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0505 : BasePool := (.node gPool5p69_pool69Part0497
    gPool5p69_pool69Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0506 : BasePool := (.node gPool5p69_pool69Part0490
    gPool5p69_pool69Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0507 : BasePool := (.node gPool5p69_pool69Part0475
    gPool5p69_pool69Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0508 : BasePool := (.node gPool5p69_pool69Part0444
    gPool5p69_pool69Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0509 : BasePool := (.node gPool5p69_pool69Part0381
    gPool5p69_pool69Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p69_pool69Part0510 : BasePool := (.node gPool5p69_pool69Part0254
    gPool5p69_pool69Part0509)

/-- Generated certificate root. -/
noncomputable def pool69 : BasePool := gPool5p69_pool69Part0510

theorem pool69_ok : poolValid 19 23 dirs19 dirs23 pool69 = true := by
  decide +kernel

end Sun273568.Quad.Geo5
