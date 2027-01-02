/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable5

/-! # Quad Geo Pool5p67 -/

@[expose] public section

namespace Sun273568.Quad.Geo5
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool67` for the quad geo pool5p67 case. -/
noncomputable abbrev gPool5p67_pool67Part0000 : BasePool := (.leaf ⟨((-4937, 1534, 4030), (-2834,
    3463, -4790), (-3250, -5350, -1945)), 1, 1, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0001 : BasePool := (.leaf ⟨((4055, 4150, 3050), (3130,
    1097,
    -5654), (-4090, 4954, -1303)), 3, 5, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0002 : BasePool := (.node gPool5p67_pool67Part0000
    gPool5p67_pool67Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0003 : BasePool := (.leaf ⟨((-2261, -5548, -2660),
    (-1900,
    3325, -5320), (5852, -1064, -2755)), 3, 1, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0004 : BasePool := (.leaf ⟨((-3515, -4408, -3344),
    (-5320,
    3781, 608), (1520, 3040, -5605)), 3, 5, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0005 : BasePool := (.node gPool5p67_pool67Part0003
    gPool5p67_pool67Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0006 : BasePool := (.node gPool5p67_pool67Part0002
    gPool5p67_pool67Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0007 : BasePool := (.leaf ⟨((-1303, 4954, 4090),
    (5654, -1097, 3130), (3050, 4150, -4055)), 4, 4, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0008 : BasePool := (.leaf ⟨((2493, 5124, -3240), (4860,
    405, 4380), (3624, -4068, -3645)), 0, 1, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0009 : BasePool := (.node gPool5p67_pool67Part0007
    gPool5p67_pool67Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0010 : BasePool := (.leaf ⟨((5705, 2902, -1414), (-790,
    4039, 5102), (3130, -4270, 3865)), 3, 5, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0011 : BasePool := (.leaf ⟨((6295, -1738, -566), (1210,
    2441,
    5962), (-1370, -5830, 2665)), 3, 6, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0012 : BasePool := (.node gPool5p67_pool67Part0010
    gPool5p67_pool67Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0013 : BasePool := (.node gPool5p67_pool67Part0009
    gPool5p67_pool67Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0014 : BasePool := (.node gPool5p67_pool67Part0006
    gPool5p67_pool67Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0015 : BasePool := (.leaf ⟨((5705, -2390,
    2170), (118, -4249, -4990), (3226, 4382, -3655)), 4, 4, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0016 : BasePool := (.leaf ⟨((2519, 2458, 5530),
    (-5110, -2345, 3370), (3242, -5606, 1015)), 4, 4, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0017 : BasePool := (.node gPool5p67_pool67Part0015
    gPool5p67_pool67Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0018 : BasePool := (.leaf ⟨((839, 5698, 3130),
    (-4690, -1655, 4270), (4502, -2786, 3865)), 4, 4, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0019 : BasePool := (.leaf ⟨((4135, -4906, -1342),
    (4730, 4345, -1310), (1870, -142, 6281)), 4, 6, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0020 : BasePool := (.node gPool5p67_pool67Part0018
    gPool5p67_pool67Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0021 : BasePool := (.node gPool5p67_pool67Part0017
    gPool5p67_pool67Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0022 : BasePool := (.leaf ⟨((2105, 2290,
    5770), (4090, -5095, 530), (4670, 3430, -3065)), 4, 0, 20, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0023 : BasePool := (.leaf ⟨((2455, -5210, 3130),
    (218, 3449, 5570), (-6074, -1982, 1465)), 1, 1, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0024 : BasePool := (.node gPool5p67_pool67Part0022
    gPool5p67_pool67Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0025 : BasePool := (.leaf ⟨((919, -6350, 1342),
    (6158, 425, -2206), (2050, 1570, 6025)), 1, 2, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0026 : BasePool := (.leaf ⟨((5161, 3250, -2402), (-302,
    -3575, -5486), (-4030, 4430, -2665)), 1, 2, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0027 : BasePool := (.node gPool5p67_pool67Part0025
    gPool5p67_pool67Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0028 : BasePool := (.node gPool5p67_pool67Part0024
    gPool5p67_pool67Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0029 : BasePool := (.node gPool5p67_pool67Part0021
    gPool5p67_pool67Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0030 : BasePool := (.node gPool5p67_pool67Part0014
    gPool5p67_pool67Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0031 : BasePool := (.leaf ⟨((3943, -5210, 526), (4310,
    2855,
    -4030), (2974, 2770, 5143)), 1, 3, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0032 : BasePool := (.leaf ⟨((5335,
    3682, -974), (770, 599, 6482), (3730, -5390, 55)), 1, 5, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0033 : BasePool := (.node gPool5p67_pool67Part0031
    gPool5p67_pool67Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0034 : BasePool := (.leaf ⟨((-2455,
    -622, -6046), (-4990, 3929, 1622), (3470, 5210, -1945)), 1, 5, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0035 : BasePool := (.leaf ⟨((-2695, 5918,
    -826), (5090, 1799, -3718), (-3130, -2170, -5335)), 1, 5, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0036 : BasePool := (.node gPool5p67_pool67Part0034
    gPool5p67_pool67Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0037 : BasePool := (.node gPool5p67_pool67Part0033
    gPool5p67_pool67Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0038 : BasePool := (.leaf ⟨((4265, -4906, 842), (-1030,
    215,
    6470), (-4870, -4342, -631)), 1, 5, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0039 : BasePool := (.leaf ⟨((295,
    -6494, -842), (-4930, -775, 4250), (-4310, 442, -4919)), 1, 5, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0040 : BasePool := (.node gPool5p67_pool67Part0038
    gPool5p67_pool67Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0041 : BasePool := (.leaf ⟨((-6025, 2486, 698), (-2570,
    -5945, -1010), (250, -1202, 6439)), 1, 5, 19, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0042 : BasePool := (.leaf ⟨((1975, -5042, 3694), (-6050,
    -569, 2458), (-1570, -4150, -4825)), 1, 5, 20, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0043 : BasePool := (.node gPool5p67_pool67Part0041
    gPool5p67_pool67Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0044 : BasePool := (.node gPool5p67_pool67Part0040
    gPool5p67_pool67Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0045 : BasePool := (.node gPool5p67_pool67Part0037
    gPool5p67_pool67Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0046 : BasePool := (.leaf ⟨((6455, 182, -1126), (-490,
    -5401, -3682), (-1030, 3710, -5305)), 1, 6,
    3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0047 : BasePool := (.leaf ⟨((3065, -5794, -58), (-530,
    -215,
    -6530), (5770, 3058, -569)), 1, 6, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0048 : BasePool := (.node gPool5p67_pool67Part0046
    gPool5p67_pool67Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0049 : BasePool := (.leaf ⟨((-217, -3410, 5594), (-770,
    -5545, -3410), (6506, -770, -217)), 3, 2, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0050 : BasePool := (.leaf ⟨((6457, 770, 826), (-770,
    -505,
    6490), (826, -6490, -407)), 3, 2, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0051 : BasePool := (.node gPool5p67_pool67Part0049
    gPool5p67_pool67Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0052 : BasePool := (.node gPool5p67_pool67Part0048
    gPool5p67_pool67Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0053 : BasePool := (.leaf ⟨((-1639, 6190, -1402), (-2098,
    -1895, -5914), (-5990, -1030, 2455)), 3, 2, 11,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0054 : BasePool := (.leaf ⟨((5255, 2830, -2710), (-3886,
    4345, -2998), (502, 4010, 5161)), 3, 2, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0055 : BasePool := (.node gPool5p67_pool67Part0053
    gPool5p67_pool67Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0056 : BasePool := (.leaf ⟨((5095, -2878, -2954), (-2290,
    -5879, 1778), (-3430, -350, -5575)), 3, 5, 12,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0057 : BasePool := (.leaf ⟨((-6215, 2030, 470), (2078,
    5929,
    1870), (154, 1922, -6265)), 4, 1, 19, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0058 : BasePool := (.node gPool5p67_pool67Part0056
    gPool5p67_pool67Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0059 : BasePool := (.node gPool5p67_pool67Part0055
    gPool5p67_pool67Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0060 : BasePool := (.node gPool5p67_pool67Part0052
    gPool5p67_pool67Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0061 : BasePool := (.node gPool5p67_pool67Part0045
    gPool5p67_pool67Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0062 : BasePool := (.node gPool5p67_pool67Part0030
    gPool5p67_pool67Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0063 : BasePool := (.leaf ⟨((-6263, -1234, 1490), (1934,
    -3863, 4930), (-50,
    5150, 4055)), 4, 1, 19, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0064 : BasePool := (.leaf ⟨((-6377, -910, 1214), (-1490,
    4745, -4270), (-286, -4430,
    -4823)), 4, 2, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0065 : BasePool := (.node gPool5p67_pool67Part0063
    gPool5p67_pool67Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0066 : BasePool := (.leaf ⟨((-4055, 5150, 50), (-4930,
    -3863, -1934), (-1490,
    -1234, 6263)), 4, 5, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0067 : BasePool := (.leaf ⟨((-3305, -3850, -4150), (2710,
    3143, -5074), (4970,
    -4274, 7)), 4, 6, 20, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0068 : BasePool := (.node gPool5p67_pool67Part0066
    gPool5p67_pool67Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0069 : BasePool := (.node gPool5p67_pool67Part0065
    gPool5p67_pool67Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0070 : BasePool := (.leaf ⟨((2461, 3220, -5152), (3220,
    -5405, -1840),
    (-5152, -1840, -3611)), 2, 2, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0071 : BasePool := (.leaf ⟨((-5447, 1654, -3250), (2854,
    -1703, -5650),
    (-2270, -6110, 695)), 2, 1, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0072 : BasePool := (.node gPool5p67_pool67Part0070
    gPool5p67_pool67Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0073 : BasePool := (.leaf ⟨((4279, -3278, -3730), (4510,
    505, 4730),
    (-2078, -5654, 2585)), 2, 1, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0074 : BasePool := (.leaf ⟨((6439, -1070, 602), (302,
    -1735,
    -6314), (1190,
    6230, -1655)), 2, 2, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0075 : BasePool := (.node gPool5p67_pool67Part0073
    gPool5p67_pool67Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0076 : BasePool := (.node gPool5p67_pool67Part0072
    gPool5p67_pool67Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0077 : BasePool := (.node gPool5p67_pool67Part0069
    gPool5p67_pool67Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0078 : BasePool := (.leaf ⟨((5767, 3010, 806), (-370,
    2345,
    -6110), (-3094, 5330, 2233)), 2, 2, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0079 : BasePool := (.leaf ⟨((-5209, 3890, 838), (1538,
    695,
    6334),
    (3670, 5230, -1465)), 2, 2, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0080 : BasePool := (.node gPool5p67_pool67Part0078
    gPool5p67_pool67Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0081 : BasePool := (.leaf ⟨((2855, -4030, -4310), (4226,
    -1945,
    4618), (-4118, -4790, 1751)), 2, 2, 19, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0082 : BasePool := (.leaf ⟨((5431, -1358, 3410), (2030,
    6185, -770),
    (-3058, 1694, 5545)), 2, 4, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0083 : BasePool := (.node gPool5p67_pool67Part0081
    gPool5p67_pool67Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0084 : BasePool := (.node gPool5p67_pool67Part0080
    gPool5p67_pool67Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0085 : BasePool := (.leaf ⟨((1975, -6050, -1570), (-5042,
    -569, -4150), (3694, 2458, -4825)), 2, 4, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0086 : BasePool := (.leaf ⟨((6215, 2078, 154), (-2030,
    5929,
    1922), (470, -1870, 6265)), 2, 5, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0087 : BasePool := (.node gPool5p67_pool67Part0085
    gPool5p67_pool67Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0088 : BasePool := (.leaf ⟨((4535, 2186, 4198), (170,
    5735,
    -3170), (-4730, 2302, 3911)), 2, 5, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0089 : BasePool := (.leaf ⟨((-6505, 806, 58), (170, 905,
    6490),
    (790, 6442, -919)), 2, 5, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0090 : BasePool := (.node gPool5p67_pool67Part0088
    gPool5p67_pool67Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0091 : BasePool := (.node gPool5p67_pool67Part0087
    gPool5p67_pool67Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0092 : BasePool := (.node gPool5p67_pool67Part0084
    gPool5p67_pool67Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0093 : BasePool := (.node gPool5p67_pool67Part0077
    gPool5p67_pool67Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0094 : BasePool := (.leaf ⟨((-4105, -70,
    5110), (70, 6553, 146), (-5110, 146, -4103)), 2, 6, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0095 : BasePool := (.leaf ⟨((-4745, 3682, -2626),
    (-910, 2951, 5782), (4430, 4550, -1625)), 2, 6, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0096 : BasePool := (.node gPool5p67_pool67Part0094
    gPool5p67_pool67Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0097 : BasePool := (.leaf ⟨((5945, -250, -2750),
    (1450, -5273, 3614), (-2350, -3886, -4727)), 2, 6, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0098 : BasePool := (.leaf ⟨((-3305, 2710, 4970),
    (-3850, 3143, -4274), (-4150, -5074, 7)), 2, 6, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0099 : BasePool := (.node gPool5p67_pool67Part0097
    gPool5p67_pool67Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0100 : BasePool := (.node gPool5p67_pool67Part0096
    gPool5p67_pool67Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0101 : BasePool := (.leaf ⟨((-295, -5782,
    -3074), (490, 3049, -5782), (6530, -490, 295)), 2, 6, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0102 : BasePool := (.leaf ⟨((2935, -5858, 194),
    (3170, 1769, 5458), (-4930, -2350, 3625)), 2, 6, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0103 : BasePool := (.node gPool5p67_pool67Part0101
    gPool5p67_pool67Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0104 : BasePool := (.leaf ⟨((-4681, -2858,
    3590), (4150, -4825, 1570), (1958, 3394, 5255)), 3, 1, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0105 : BasePool := (.leaf ⟨((6343, 1370, -926),
    (-1510, 6295, -1030), (674, 1210, 6407)), 3, 2, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0106 : BasePool := (.node gPool5p67_pool67Part0104
    gPool5p67_pool67Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0107 : BasePool := (.node gPool5p67_pool67Part0103
    gPool5p67_pool67Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0108 : BasePool := (.node gPool5p67_pool67Part0100
    gPool5p67_pool67Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0109 : BasePool := (.leaf ⟨((6263, 1366, 1370), (134,
    -4937,
    4310), (1930, -4090, -4745)), 3, 4, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0110 : BasePool := (.leaf ⟨((601,
    5882, 2830), (-1370, -2665, 5830), (6382, -1126, 985)), 3, 4, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0111 : BasePool := (.node gPool5p67_pool67Part0109
    gPool5p67_pool67Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0112 : BasePool := (.leaf ⟨((2455,
    -4990, -3470), (5630, 457, 3326), (-2290, -4226, 4457)), 3, 5, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0113 : BasePool := (.leaf ⟨((1175, -6386,
    -898), (-5570, -1465, 3130), (-3250, 202, -5689)), 3, 5, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0114 : BasePool := (.node gPool5p67_pool67Part0112
    gPool5p67_pool67Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0115 : BasePool := (.node gPool5p67_pool67Part0111
    gPool5p67_pool67Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0116 : BasePool := (.leaf ⟨((5255, 898, -3814), (-3890,
    1961, -4898), (470, 6190, 2105)), 3, 6, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0117 : BasePool := (.leaf ⟨((5945,
    -1202, 2486), (1010, 6439, 698), (-2570, -250, 6025)), 3, 6, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0118 : BasePool := (.node gPool5p67_pool67Part0116
    gPool5p67_pool67Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0119 : BasePool := (.leaf ⟨((3527,
    -4970, -2414), (4970, 4105, -1190), (2414, -1190, 5977)), 4, 2, 20, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0120 : BasePool := (.leaf ⟨((-2137, 2350,
    5734), (-2350, 5305, -3050), (-5734, -3050, -887)), 4, 2, 20, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0121 : BasePool := (.node gPool5p67_pool67Part0119
    gPool5p67_pool67Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0122 : BasePool := (.node gPool5p67_pool67Part0118
    gPool5p67_pool67Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0123 : BasePool := (.node gPool5p67_pool67Part0115
    gPool5p67_pool67Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0124 : BasePool := (.node gPool5p67_pool67Part0108
    gPool5p67_pool67Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0125 : BasePool := (.node gPool5p67_pool67Part0093
    gPool5p67_pool67Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0126 : BasePool := (.node gPool5p67_pool67Part0062
    gPool5p67_pool67Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0127 : BasePool := (.leaf ⟨((6457, -826, 770), (826, 407,
    -6490), (770, 6490, 505)), 4, 4,
    9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0128 : BasePool := (.leaf ⟨((-3415, 4774, -2918), (2570,
    4375, 4150), (4970, 1018, -4151)), 4, 5, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0129 : BasePool := (.node gPool5p67_pool67Part0127
    gPool5p67_pool67Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0130 : BasePool := (.leaf ⟨((1895, -6110, -1430), (6110,
    2137, -1034), (1430, -1034, 6313)), 4, 5, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0131 : BasePool := (.leaf ⟨((1735, 4030, 4870), (-2882,
    4999, -3110), (-5626, -1318, 3095)), 1, 1, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0132 : BasePool := (.node gPool5p67_pool67Part0130
    gPool5p67_pool67Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0133 : BasePool := (.node gPool5p67_pool67Part0129
    gPool5p67_pool67Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0134 : BasePool := (.leaf ⟨((-4889, -4298, -770), (-3430,
    3065, 4670), (-2702, 3886, -4535)), 1, 4,
    13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0135 : BasePool := (.leaf ⟨((3193, 3526, 4510), (-3526,
    -2857, 4730), (4510, -4730, 505)), 1, 4, 15,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0136 : BasePool := (.node gPool5p67_pool67Part0134
    gPool5p67_pool67Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0137 : BasePool := (.leaf ⟨((-4345, -4846, -778), (-3730,
    2585, 4730), (-3190, 3578, -4471)), 1, 5,
    10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0138 : BasePool := (.leaf ⟨((-5321, 3022, -2350), (2830,
    5815, 1070), (2578, -146, -6025)), 2, 1, 7,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0139 : BasePool := (.node gPool5p67_pool67Part0137
    gPool5p67_pool67Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0140 : BasePool := (.node gPool5p67_pool67Part0136
    gPool5p67_pool67Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0141 : BasePool := (.node gPool5p67_pool67Part0133
    gPool5p67_pool67Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0142 : BasePool := (.leaf ⟨((919, 1342, 6350), (-2050,
    -6025, 1570), (6158, -2206,
    -425)), 2, 1, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0143 : BasePool := (.leaf ⟨((5735, 3170, -170), (-1454,
    2935, 5678), (2822, -4930, 3271)),
    2, 2, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0144 : BasePool := (.node gPool5p67_pool67Part0142
    gPool5p67_pool67Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0145 : BasePool := (.leaf ⟨((-4087, -4510, 2434), (4030,
    -905, 5090), (-3166, 4670, 3337)),
    2, 2, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0146 : BasePool := (.leaf ⟨((4519, -4550, 1358), (742,
    -1175, -6406), (4690, 4570, -295)), 2, 3, 10,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0147 : BasePool := (.node gPool5p67_pool67Part0145
    gPool5p67_pool67Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0148 : BasePool := (.node gPool5p67_pool67Part0144
    gPool5p67_pool67Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0149 : BasePool := (.leaf ⟨((6295, 1030, -1510), (1654,
    -905, 6278), (778, -6410, -1129)),
    2, 3, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0150 : BasePool := (.leaf ⟨((-5881, -2770, -842), (-2158,
    5465, -2906), (1930, -2330, -5815)), 2,
    3, 19, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0151 : BasePool := (.node gPool5p67_pool67Part0149
    gPool5p67_pool67Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0152 : BasePool := (.leaf ⟨((-3095, -3110, -4870),
    (-5770,
    1367, 2794), (-310, 5606, -3383)),
    2, 6, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0153 : BasePool := (.leaf ⟨((-6455, -1118, -226), (1010,
    -4999, -4118), (530, -4090, 5095)), 2, 6,
    17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0154 : BasePool := (.node gPool5p67_pool67Part0152
    gPool5p67_pool67Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0155 : BasePool := (.node gPool5p67_pool67Part0151
    gPool5p67_pool67Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0156 : BasePool := (.node gPool5p67_pool67Part0148
    gPool5p67_pool67Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0157 : BasePool := (.node gPool5p67_pool67Part0141
    gPool5p67_pool67Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0158 : BasePool := (.leaf ⟨((-4873, 3886, 2030), (3886,
    2423, 4690),
    (2030, 4690, -4105)), 3, 1, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0159 : BasePool := (.leaf ⟨((-4985, -1030, -4130),
    (-3514,
    4585, 3098), (2402,
    4570, -4039)), 3, 2, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0160 : BasePool := (.node gPool5p67_pool67Part0158
    gPool5p67_pool67Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0161 : BasePool := (.leaf ⟨((4007, -3710, 3626), (-2030,
    3095, 5410), (-4774,
    -4430, 743)), 3, 2, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0162 : BasePool := (.leaf ⟨((5767, -3010, -806), (370,
    2345,
    -6110), (3094, 5330,
    2233)), 3, 3, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0163 : BasePool := (.node gPool5p67_pool67Part0161
    gPool5p67_pool67Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0164 : BasePool := (.node gPool5p67_pool67Part0160
    gPool5p67_pool67Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0165 : BasePool := (.leaf ⟨((-6215, 470, -2030), (154,
    -6265, -1922),
    (-2078, -1870, 5929)), 3, 3, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0166 : BasePool := (.leaf ⟨((3463, 4790, -2834), (5350,
    -1945, 3250), (1534,
    -4030, -4937)), 3, 3, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0167 : BasePool := (.node gPool5p67_pool67Part0165
    gPool5p67_pool67Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0168 : BasePool := (.leaf ⟨((-1225, -2150, -6070),
    (-4438,
    4759, -790),
    (4666, 3962, -2345)), 3, 4, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0169 : BasePool := (.leaf ⟨((6377, 1414, -550), (-1114,
    5977, 2450), (1030,
    -2290, 6055)), 3, 4, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0170 : BasePool := (.node gPool5p67_pool67Part0168
    gPool5p67_pool67Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0171 : BasePool := (.node gPool5p67_pool67Part0167
    gPool5p67_pool67Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0172 : BasePool := (.node gPool5p67_pool67Part0164
    gPool5p67_pool67Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0173 : BasePool := (.leaf ⟨((-3833, -2506, 4690), (5306,
    -2183, 3170), (350, 5650, 3305)), 3, 4, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0174 : BasePool := (.leaf ⟨((-6505, 790, 170), (790,
    5927,
    2686), (170, 2686, -5977)), 3, 5, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0175 : BasePool := (.node gPool5p67_pool67Part0173
    gPool5p67_pool67Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0176 : BasePool := (.leaf ⟨((2455, 5630, 2290), (-4990,
    457,
    4226), (3470, -3326, 4457)), 3, 5, 19, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0177 : BasePool := (.leaf ⟨((-2329, -1910, -5822),
    (-5878,
    2455,
    1546), (1730, 5770, -2585)), 4, 2, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0178 : BasePool := (.node gPool5p67_pool67Part0176
    gPool5p67_pool67Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0179 : BasePool := (.node gPool5p67_pool67Part0175
    gPool5p67_pool67Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0180 : BasePool := (.leaf ⟨((-233, -5410, -3694),
    (4670, 2455, -3890), (4594, -2770, 3767)), 4, 2, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0181 : BasePool := (.leaf ⟨((-3913, -4430, -2834),
    (3490, 455, -5530), (3934, -4810, 2087)), 4, 2, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0182 : BasePool := (.node gPool5p67_pool67Part0180
    gPool5p67_pool67Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0183 : BasePool := (.leaf ⟨((-2087, -2050,
    -5866), (-770, -6055, 2390), (-6166, 1450, 1687)), 4, 2, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0184 : BasePool := (.leaf ⟨((-553, -6530, -146),
    (-4690, 295, 4570), (-4546, 490, -4697)), 4, 3, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0185 : BasePool := (.node gPool5p67_pool67Part0183
    gPool5p67_pool67Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0186 : BasePool := (.node gPool5p67_pool67Part0182
    gPool5p67_pool67Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0187 : BasePool := (.node gPool5p67_pool67Part0179
    gPool5p67_pool67Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0188 : BasePool := (.node gPool5p67_pool67Part0172
    gPool5p67_pool67Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0189 : BasePool := (.node gPool5p67_pool67Part0157
    gPool5p67_pool67Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0190 : BasePool := (.leaf ⟨((-1337, -5134, -3850),
    (-6334,
    1687, -50), (1030, 3710, -5305)), 4, 4, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0191 : BasePool := (.leaf ⟨((-5335, -2522, 2854), (-1430,
    5879, 2522), (-3530, 1430, -5335)), 4, 5, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0192 : BasePool := (.node gPool5p67_pool67Part0190
    gPool5p67_pool67Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0193 : BasePool := (.leaf ⟨((-6025, 1906, -1742), (1570,
    6215, 1370), (2050, 842, -6169)), 4, 5, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0194 : BasePool := (.leaf ⟨((-2855, -4030, 4310), (-2770,
    5143, 2974), (-5210, -526, -3943)), 4, 5, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0195 : BasePool := (.node gPool5p67_pool67Part0193
    gPool5p67_pool67Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0196 : BasePool := (.node gPool5p67_pool67Part0192
    gPool5p67_pool67Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0197 : BasePool := (.leaf ⟨((5335, 3806, -142), (-1570,
    1975, -6050), (-3470, 4958, 2519)), 4, 5,
    18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0198 : BasePool := (.leaf ⟨((-5335, 3262, 1966), (-3730,
    -5159, -1562), (770, -2390, 6055)), 4, 5, 18,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0199 : BasePool := (.node gPool5p67_pool67Part0197
    gPool5p67_pool67Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0200 : BasePool := (.leaf ⟨((-5095, -1238, 3934), (-3590,
    4409, -3262), (-2030, -4690, -4105)), 4,
    6, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0201 : BasePool := (.leaf ⟨((-5255, 638, 3866), (3410,
    -2441, 5038), (1930, 6050, 1625)), 4, 6, 7,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0202 : BasePool := (.node gPool5p67_pool67Part0200
    gPool5p67_pool67Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0203 : BasePool := (.node gPool5p67_pool67Part0199
    gPool5p67_pool67Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0204 : BasePool := (.node gPool5p67_pool67Part0196
    gPool5p67_pool67Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0205 : BasePool := (.leaf ⟨((-2695, -4430, -4010),
    (-2450,
    -3193, 5174), (-5450,
    3626, -343)), 4, 6, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0206 : BasePool := (.leaf ⟨((3065, 5794, 58), (530, -215,
    -6530), (-5770, 3058,
    -569)), 4, 6, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0207 : BasePool := (.node gPool5p67_pool67Part0205
    gPool5p67_pool67Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0208 : BasePool := (.leaf ⟨((-2935, -5846, -422), (-3670,
    1465, 5230), (-4570,
    2578, -3929)), 4, 6, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0209 : BasePool := (.leaf ⟨((-3833, 2506, 4690), (-5306,
    -2183, -3170), (350, -5650,
    3305)), 1, 1, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0210 : BasePool := (.node gPool5p67_pool67Part0208
    gPool5p67_pool67Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0211 : BasePool := (.node gPool5p67_pool67Part0207
    gPool5p67_pool67Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0212 : BasePool := (.leaf ⟨((41, 470, 6538), (2038,
    -6215,
    434), (6230,
    2030, -185)), 2, 2, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0213 : BasePool := (.leaf ⟨((-4105, -5110, 70), (5110,
    -4103, 146), (-70, 146,
    6553)), 2, 5, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0214 : BasePool := (.node gPool5p67_pool67Part0212
    gPool5p67_pool67Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0215 : BasePool := (.leaf ⟨((-1465, 2578, -5846), (5230,
    3929, 422), (3670, -4570,
    -2935)), 4, 5, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0216 : BasePool := (.leaf ⟨((695, 1850, 6250), (790,
    -6263,
    1766), (6470, 566, -887)), 2,
    5, 19, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0217 : BasePool := (.node gPool5p67_pool67Part0215
    gPool5p67_pool67Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0218 : BasePool := (.node gPool5p67_pool67Part0214
    gPool5p67_pool67Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0219 : BasePool := (.node gPool5p67_pool67Part0211
    gPool5p67_pool67Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0220 : BasePool := (.node gPool5p67_pool67Part0204
    gPool5p67_pool67Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0221 : BasePool := (.leaf ⟨((-1175, -4570, 4550), (-6406,
    295, -1358),
    (742, -4690, -4519)), 4, 2, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0222 : BasePool := (.leaf ⟨((1175, 742, 6406), (4550,
    4519,
    -1358), (-4570,
    4690, 295)), 4, 5, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0223 : BasePool := (.node gPool5p67_pool67Part0221
    gPool5p67_pool67Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0224 : BasePool := (.leaf ⟨((5095, 3778, -1654), (-3890,
    3529, -3922), (-1370,
    4030, 4985)), 2, 6, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0225 : BasePool := (.leaf ⟨((3575, 4570, 3050), (1594,
    -4345, 4642), (5258, -1790,
    -3481)), 3, 2, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0226 : BasePool := (.node gPool5p67_pool67Part0224
    gPool5p67_pool67Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0227 : BasePool := (.node gPool5p67_pool67Part0223
    gPool5p67_pool67Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0228 : BasePool := (.leaf ⟨((-185, 2030, -6230), (6398,
    -1289, -610),
    (-1414, -6098, -1945)), 3, 4, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0229 : BasePool := (.leaf ⟨((-4265, 3278, -3746), (-2270,
    -5671, -2378),
    (-4430, -250, 4825)), 3, 5, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0230 : BasePool := (.node gPool5p67_pool67Part0228
    gPool5p67_pool67Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0231 : BasePool := (.leaf ⟨((6265, 1802, -686), (-470,
    3689,
    5398),
    (1870, -5110, 3655)), 3, 6, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0232 : BasePool := (.leaf ⟨((-5143, 4030, 526), (-2770,
    -2855, -5210),
    (-2974, -4310, 3943)), 4, 2, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0233 : BasePool := (.node gPool5p67_pool67Part0231
    gPool5p67_pool67Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0234 : BasePool := (.node gPool5p67_pool67Part0230
    gPool5p67_pool67Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0235 : BasePool := (.node gPool5p67_pool67Part0227
    gPool5p67_pool67Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0236 : BasePool := (.leaf ⟨((1015, -770, -6430),
    (-6446, 505, -1078), (622, 6490, -679)), 2, 2, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0237 : BasePool := (.leaf ⟨((-1945, 1622, 6046), (5210,
    3929, 622), (-3470, 4990, -2455)), 2, 5, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0238 : BasePool := (.node gPool5p67_pool67Part0236
    gPool5p67_pool67Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0239 : BasePool := (.leaf ⟨((1927, 4010, -4814), (-4570,
    4345, 1790), (4286, 2830, 4073)), 3, 2, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0240 : BasePool := (.leaf ⟨((-2137, 5734, -2350), (-5734,
    -887,
    3050), (2350, 3050, 5305)), 3, 1, 19, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0241 : BasePool := (.node gPool5p67_pool67Part0239
    gPool5p67_pool67Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0242 : BasePool := (.node gPool5p67_pool67Part0238
    gPool5p67_pool67Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0243 : BasePool := (.leaf ⟨((5431, 3058, -2030),
    (-3410, 5545, -770), (1358, 1694, 6185)), 1, 1, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0244 : BasePool := (.leaf ⟨((-1625, 70, -6350), (-2086,
    6185, 602), (5998, 2170, -1511)), 1, 2, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0245 : BasePool := (.node gPool5p67_pool67Part0243
    gPool5p67_pool67Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0246 : BasePool := (.leaf ⟨((3449, 5570, 218), (-1982,
    1465, -6074), (-5210, 3130, 2455)), 1, 3, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0247 : BasePool := (.leaf ⟨((-4087, -2434, -4510), (3166,
    3337,
    -4670), (4030, -5090, -905)), 1, 4, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0248 : BasePool := (.node gPool5p67_pool67Part0246
    gPool5p67_pool67Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0249 : BasePool := (.node gPool5p67_pool67Part0245
    gPool5p67_pool67Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0250 : BasePool := (.node gPool5p67_pool67Part0242
    gPool5p67_pool67Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0251 : BasePool := (.node gPool5p67_pool67Part0235
    gPool5p67_pool67Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0252 : BasePool := (.node gPool5p67_pool67Part0220
    gPool5p67_pool67Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0253 : BasePool := (.node gPool5p67_pool67Part0189
    gPool5p67_pool67Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0254 : BasePool := (.node gPool5p67_pool67Part0126
    gPool5p67_pool67Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0255 : BasePool := (.leaf ⟨((2359, -5762, 2050), (-3710,
    -3095, -4430), (4862, 434, -4375)), 1, 4, 19, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0256 : BasePool := (.leaf ⟨((-5689, -3250, 202), (-898,
    1175, -6386), (3130, -5570, -1465)), 2, 3, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0257 : BasePool := (.node gPool5p67_pool67Part0255
    gPool5p67_pool67Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0258 : BasePool := (.leaf ⟨((-3529, 5230, -1778), (5278,
    3815, 746), (1630, -1030, -6265)), 4, 3, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0259 : BasePool := (.leaf ⟨((5593, 1826, -2890), (3374,
    -2057, 5230), (550, -5950, -2695)), 4, 4, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0260 : BasePool := (.node gPool5p67_pool67Part0258
    gPool5p67_pool67Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0261 : BasePool := (.node gPool5p67_pool67Part0257
    gPool5p67_pool67Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0262 : BasePool := (.leaf ⟨((1975, 6250, -70), (-5782,
    1799,
    -2510), (-2374, 818, 6055)), 2, 1, 1,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0263 : BasePool := (.leaf ⟨((359, -5990, 2638), (-3338,
    2105, 5234), (-5630, -1630, -2935)), 4, 3, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0264 : BasePool := (.node gPool5p67_pool67Part0262
    gPool5p67_pool67Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0265 : BasePool := (.leaf ⟨((-6391, -1138, -910), (-1310,
    2695, 5830), (-638, 5866, -2855)), 1, 1, 12,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0266 : BasePool := (.leaf ⟨((4745, -1930, -4090), (1370,
    6263, -1366), (4310, 134, 4937)), 1, 5, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0267 : BasePool := (.node gPool5p67_pool67Part0265
    gPool5p67_pool67Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0268 : BasePool := (.node gPool5p67_pool67Part0264
    gPool5p67_pool67Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0269 : BasePool := (.node gPool5p67_pool67Part0261
    gPool5p67_pool67Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0270 : BasePool := (.leaf ⟨((3655, 5398, -686), (-5110,
    3689, 1802), (1870, -470, 6265)), 1,
    5, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0271 : BasePool := (.leaf ⟨((5945, 1202, 2486), (-1010,
    6439, -698), (-2570, 250, 6025)), 1, 5, 20,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0272 : BasePool := (.node gPool5p67_pool67Part0270
    gPool5p67_pool67Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0273 : BasePool := (.leaf ⟨((5465, -2770, -2330), (3394,
    2455, 5042), (-1258, -5410, 3481)), 2, 2, 4,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0274 : BasePool := (.leaf ⟨((-5815, 1070, 2830), (-2942,
    -569, -5830), (-706, -6442, 985)), 2, 4, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0275 : BasePool := (.node gPool5p67_pool67Part0273
    gPool5p67_pool67Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0276 : BasePool := (.node gPool5p67_pool67Part0272
    gPool5p67_pool67Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0277 : BasePool := (.leaf ⟨((-5929, 1922, -2030), (1870,
    6265, 470), (2078, -154, -6215)), 2, 4,
    12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0278 : BasePool := (.leaf ⟨((-4105, -1190, 4970), (4438,
    -3991, 2710), (2534, 5062, 3305)), 3, 1, 17,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0279 : BasePool := (.node gPool5p67_pool67Part0277
    gPool5p67_pool67Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0280 : BasePool := (.leaf ⟨((5431, 2030, 3058), (1358,
    -6185, 1694), (3410, -770, -5545)), 3, 2, 1,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0281 : BasePool := (.leaf ⟨((-6263, 50, -1934), (1490,
    -4055, -4930), (-1234, -5150, 3863)), 3, 2, 8,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0282 : BasePool := (.node gPool5p67_pool67Part0280
    gPool5p67_pool67Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0283 : BasePool := (.node gPool5p67_pool67Part0279
    gPool5p67_pool67Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0284 : BasePool := (.node gPool5p67_pool67Part0276
    gPool5p67_pool67Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0285 : BasePool := (.node gPool5p67_pool67Part0269
    gPool5p67_pool67Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0286 : BasePool := (.leaf ⟨((-2105, -6190, 470), (-4898,
    1961, 3890), (-3814,
    898, -5255)), 4, 1, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0287 : BasePool := (.leaf ⟨((-1063, 1666, 6250), (6034,
    2537, 350), (-2330, 5810,
    -1945)), 4, 1, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0288 : BasePool := (.node gPool5p67_pool67Part0286
    gPool5p67_pool67Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0289 : BasePool := (.leaf ⟨((-2567, -2890, 5294), (5990,
    -1895, 1870), (706, 5570,
    3383)), 4, 2, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0290 : BasePool := (.leaf ⟨((6263, -1490, 1234), (50,
    -4055,
    -5150), (1934, 4930, -3863)),
    4, 2, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0291 : BasePool := (.node gPool5p67_pool67Part0289
    gPool5p67_pool67Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0292 : BasePool := (.node gPool5p67_pool67Part0288
    gPool5p67_pool67Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0293 : BasePool := (.leaf ⟨((743, 5410, -3626), (4430,
    -3095, -3710), (-4774,
    -2030, -4007)), 4, 2, 20, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0294 : BasePool := (.leaf ⟨((-4375, -1778, 4546), (-2050,
    -4871, -3878), (4430,
    -4010, 2695)), 4, 5, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0295 : BasePool := (.node gPool5p67_pool67Part0293
    gPool5p67_pool67Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0296 : BasePool := (.leaf ⟨((985, 5398, -3586), (6070,
    -2039, -1402), (-2270,
    -3110, -5305)), 2, 5, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0297 : BasePool := (.leaf ⟨((4135, 4334, 2662), (1870,
    1895,
    -5990), (-4730, 4538,
    -41)), 3, 5, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0298 : BasePool := (.node gPool5p67_pool67Part0296
    gPool5p67_pool67Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0299 : BasePool := (.node gPool5p67_pool67Part0295
    gPool5p67_pool67Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0300 : BasePool := (.node gPool5p67_pool67Part0292
    gPool5p67_pool67Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0301 : BasePool := (.leaf ⟨((5815, 2330, -1930), (2906,
    -5465,
    2158), (-842, -2770, -5881)), 4, 2, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0302 : BasePool := (.leaf ⟨((-5977, 2414, 1190), (-2414,
    -3527,
    -4970), (-1190, -4970, 4105)), 1, 1, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0303 : BasePool := (.node gPool5p67_pool67Part0301
    gPool5p67_pool67Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0304 : BasePool := (.leaf ⟨((-5705, 2170, -2390), (790,
    -3767, -5306), (-3130, -4906, 3017)), 1, 5, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0305 : BasePool := (.leaf ⟨((-2855, -5266, 2662), (-2770,
    -1415, -5770), (5210, -3638, -1609)), 3, 5, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0306 : BasePool := (.node gPool5p67_pool67Part0304
    gPool5p67_pool67Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0307 : BasePool := (.node gPool5p67_pool67Part0303
    gPool5p67_pool67Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0308 : BasePool := (.leaf ⟨((-4745, 4430,
    -910), (-2626, -1625, 5782), (3682, 4550, 2951)), 4, 2, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0309 : BasePool := (.leaf ⟨((775, 5938, -2666),
    (2350, -2759, -5462), (-6070, -310, -2455)), 1, 5, 20, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0310 : BasePool := (.node gPool5p67_pool67Part0308
    gPool5p67_pool67Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0311 : BasePool := (.leaf ⟨((-2119, 4430,
    -4342), (3842, -2665, -4594), (-4870, -4030, -1735)), 1, 2, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0312 : BasePool := (.leaf ⟨((455, 4430,
    -4810), (-6286, 1625, 902), (1802, 4550, 4361)), 1, 2, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0313 : BasePool := (.node gPool5p67_pool67Part0311
    gPool5p67_pool67Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0314 : BasePool := (.node gPool5p67_pool67Part0310
    gPool5p67_pool67Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0315 : BasePool := (.node gPool5p67_pool67Part0307
    gPool5p67_pool67Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0316 : BasePool := (.node gPool5p67_pool67Part0300
    gPool5p67_pool67Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0317 : BasePool := (.node gPool5p67_pool67Part0285
    gPool5p67_pool67Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0318 : BasePool := (.leaf ⟨((2009, 5450, -3038), (4138,
    1225, 4934), (4670, -3430, -3065)), 2, 2,
    16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0319 : BasePool := (.leaf ⟨((1175, -6382, -926), (-3250,
    -1399, 5518), (-5570, -530, -3415)), 2, 5, 16,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0320 : BasePool := (.node gPool5p67_pool67Part0318
    gPool5p67_pool67Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0321 : BasePool := (.leaf ⟨((-4697, -3046, -3410), (2954,
    -5753, 1070), (-3490, -770, 5495)), 3, 1,
    15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0322 : BasePool := (.leaf ⟨((6503, -554, 610), (-746,
    -1897,
    6230), (-350, -6250, -1945)), 4, 4, 13,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0323 : BasePool := (.node gPool5p67_pool67Part0321
    gPool5p67_pool67Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0324 : BasePool := (.node gPool5p67_pool67Part0320
    gPool5p67_pool67Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0325 : BasePool := (.leaf ⟨((-1993, 5626, -2710), (-6074,
    -2407, -530), (-1450, 2350, 5945)),
    3, 1, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0326 : BasePool := (.leaf ⟨((6407, 1030, 926), (1210,
    -6295,
    -1370), (674, 1510, -6343)), 3, 2, 1,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0327 : BasePool := (.node gPool5p67_pool67Part0325
    gPool5p67_pool67Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0328 : BasePool := (.leaf ⟨((889, 2902, -5810), (-2710,
    5495, 2330), (5902, 2086, 1945)), 1, 1, 6,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0329 : BasePool := (.leaf ⟨((-195, 3960, 5220), (-5544,
    -2883, 1980), (3492, -4356, 3435)), 0, 4, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0330 : BasePool := (.node gPool5p67_pool67Part0328
    gPool5p67_pool67Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0331 : BasePool := (.node gPool5p67_pool67Part0327
    gPool5p67_pool67Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0332 : BasePool := (.node gPool5p67_pool67Part0324
    gPool5p67_pool67Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0333 : BasePool := (.leaf ⟨((-2115, -1944, -5892), (4920,
    3267, -2844), (3780, -5340, 405)),
    0, 5, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0334 : BasePool := (.leaf ⟨((3909, 5040, -1512), (5040,
    -3045, 2880), (1512, -2880, -5691)), 0, 3,
    8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0335 : BasePool := (.node gPool5p67_pool67Part0333
    gPool5p67_pool67Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0336 : BasePool := (.leaf ⟨((-505, -6490, 770), (1078,
    679,
    6430), (-6446, 622, 1015)), 1, 1, 2,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0337 : BasePool := (.leaf ⟨((-313, -2134, -6190), (6134,
    -2263, 470), (-2290, -5770, 2105)), 1, 1, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0338 : BasePool := (.node gPool5p67_pool67Part0336
    gPool5p67_pool67Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0339 : BasePool := (.node gPool5p67_pool67Part0335
    gPool5p67_pool67Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0340 : BasePool := (.leaf ⟨((2297, 1346, 5990), (5854,
    1447,
    -2570), (-1850, 6250, -695)), 1, 1,
    15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0341 : BasePool := (.leaf ⟨((-2695, 5090, -3130), (-5918,
    -1799, 2170), (826, 3718, 5335)), 1, 1, 17,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0342 : BasePool := (.node gPool5p67_pool67Part0340
    gPool5p67_pool67Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0343 : BasePool := (.leaf ⟨((425, -6250, -1930), (4138,
    -1241, 4930), (-5066, -1538, 3865)), 1, 1,
    19, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0344 : BasePool := (.leaf ⟨((-2407, -2350, -5626), (530,
    5945, -2710), (6074, -1450, -1993)), 1, 2, 2,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0345 : BasePool := (.node gPool5p67_pool67Part0343
    gPool5p67_pool67Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0346 : BasePool := (.node gPool5p67_pool67Part0342
    gPool5p67_pool67Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0347 : BasePool := (.node gPool5p67_pool67Part0339
    gPool5p67_pool67Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0348 : BasePool := (.node gPool5p67_pool67Part0332
    gPool5p67_pool67Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0349 : BasePool := (.leaf ⟨((-233, 5410, 3694), (-4670,
    2455, -3890),
    (-4594, -2770, 3767)), 1, 3, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0350 : BasePool := (.leaf ⟨((4681, 4150, -1958), (2858,
    -4825, -3394),
    (-3590, 1570, -5255)), 1, 3, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0351 : BasePool := (.node gPool5p67_pool67Part0349
    gPool5p67_pool67Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0352 : BasePool := (.leaf ⟨((7, -6110, 2374), (-6430,
    455,
    1190),
    (-1274, -2330, -5993)), 1, 3, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0353 : BasePool := (.leaf ⟨((-4615, -4030, 2330), (-4402,
    2711, -4030),
    (1514, -4402, -4615)), 1, 4, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0354 : BasePool := (.node gPool5p67_pool67Part0352
    gPool5p67_pool67Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0355 : BasePool := (.node gPool5p67_pool67Part0351
    gPool5p67_pool67Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0356 : BasePool := (.leaf ⟨((-1799, -5918, 2170), (-5090,
    2695, 3130), (-3718, -826, -5335)), 1, 4, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0357 : BasePool := (.leaf ⟨((4055, 4958, 1394), (1490,
    569,
    -6358), (-4930, 4250, -775)), 1, 5, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0358 : BasePool := (.node gPool5p67_pool67Part0356
    gPool5p67_pool67Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0359 : BasePool := (.leaf ⟨((-1895, 5914, 2098), (-1030,
    -2455, 5990), (6190, 1402, 1639)), 1, 6, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0360 : BasePool := (.leaf ⟨((-55, 5090, 4130), (-2750,
    -3767,
    4606), (5950, -1694, 2167)), 1, 6, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0361 : BasePool := (.node gPool5p67_pool67Part0359
    gPool5p67_pool67Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0362 : BasePool := (.node gPool5p67_pool67Part0358
    gPool5p67_pool67Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0363 : BasePool := (.node gPool5p67_pool67Part0355
    gPool5p67_pool67Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0364 : BasePool := (.leaf ⟨((-3305, -590,
    -5630), (5150, 2393, -3274), (2350, -6074, -743)), 1, 6, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0365 : BasePool := (.leaf ⟨((-2455, 6074, 218),
    (-3130, -1465, 5570), (5210, 1982, 3449)), 1, 6, 19, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0366 : BasePool := (.node gPool5p67_pool67Part0364
    gPool5p67_pool67Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0367 : BasePool := (.leaf ⟨((3817, -5294, -610),
    (3806, 2183, 4870), (-3730, -3190, 4345)), 2, 1, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0368 : BasePool := (.leaf ⟨((-1225, -6430, -350), (6014,
    -1015, -2402), (2302, -770, 6089)), 2, 3, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0369 : BasePool := (.node gPool5p67_pool67Part0367
    gPool5p67_pool67Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0370 : BasePool := (.node gPool5p67_pool67Part0366
    gPool5p67_pool67Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0371 : BasePool := (.leaf ⟨((-1639, -6190,
    1402), (2098, -1895, -5914), (5990, -1030, 2455)), 2, 3, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0372 : BasePool := (.leaf ⟨((5305, 3850, 50),
    (3850, -5303, -154), (-50, 154, -6553)), 2, 5, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0373 : BasePool := (.node gPool5p67_pool67Part0371
    gPool5p67_pool67Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0374 : BasePool := (.leaf ⟨((425, -2206, -6158),
    (1570, 6025, -2050), (6350, -1342, 919)), 2, 5, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0375 : BasePool := (.leaf ⟨((-4409, -3262, 3590), (4690,
    -4105, 2030), (1238, 3934, 5095)), 4, 1, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0376 : BasePool := (.node gPool5p67_pool67Part0374
    gPool5p67_pool67Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0377 : BasePool := (.node gPool5p67_pool67Part0373
    gPool5p67_pool67Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0378 : BasePool := (.node gPool5p67_pool67Part0370
    gPool5p67_pool67Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0379 : BasePool := (.node gPool5p67_pool67Part0363
    gPool5p67_pool67Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0380 : BasePool := (.node gPool5p67_pool67Part0348
    gPool5p67_pool67Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0381 : BasePool := (.node gPool5p67_pool67Part0317
    gPool5p67_pool67Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0382 : BasePool := (.leaf ⟨((2359, 5762, -2050), (3710,
    -3095, -4430), (-4862, 434, -4375)), 4, 1, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0383 : BasePool := (.leaf ⟨((-3319, 2890, 4858), (-5558,
    -2695, -2194), (1030, -5230, 3815)), 4, 2, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0384 : BasePool := (.node gPool5p67_pool67Part0382
    gPool5p67_pool67Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0385 : BasePool := (.leaf ⟨((-4681, -3590, -2858),
    (-1958,
    5255, -3394), (4150, -1570, -4825)), 4, 2, 14,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0386 : BasePool := (.leaf ⟨((-1511, 3998, 4970), (1490,
    -4745, 4270), (6202, 2114, 185)), 4, 4, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0387 : BasePool := (.node gPool5p67_pool67Part0385
    gPool5p67_pool67Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0388 : BasePool := (.node gPool5p67_pool67Part0384
    gPool5p67_pool67Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0389 : BasePool := (.leaf ⟨((1769, 5458, -3170), (2350,
    -3625, -4930), (-5858, 194, -2935)), 4, 4,
    16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0390 : BasePool := (.leaf ⟨((-2759, 5462, -2350), (-310,
    2455, 6070), (5938, 2666, -775)), 4, 4, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0391 : BasePool := (.node gPool5p67_pool67Part0389
    gPool5p67_pool67Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0392 : BasePool := (.leaf ⟨((1895, 2098, 5914), (6190,
    -1639, -1402), (1030, 5990, -2455)), 4, 5, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0393 : BasePool := (.leaf ⟨((-5705, -3226, -118), (-2170,
    3655, 4990), (-2390, 4382, -4249)), 4, 5, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0394 : BasePool := (.node gPool5p67_pool67Part0392
    gPool5p67_pool67Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0395 : BasePool := (.node gPool5p67_pool67Part0391
    gPool5p67_pool67Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0396 : BasePool := (.node gPool5p67_pool67Part0388
    gPool5p67_pool67Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0397 : BasePool := (.leaf ⟨((775, -5938, 2666), (-2350,
    -2759, -5462), (6070, -310, -2455)),
    4, 5, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0398 : BasePool := (.leaf ⟨((-5465, -3526, 818), (-1030,
    2935, 5770), (-3470, 4682, -3001)), 4, 6,
    16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0399 : BasePool := (.node gPool5p67_pool67Part0397
    gPool5p67_pool67Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0400 : BasePool := (.leaf ⟨((-121, 1622, 6350), (3530,
    -5335, 1430), (5522, 3446, -775)), 1, 1,
    7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0401 : BasePool := (.leaf ⟨((-4345, 1790, -4570), (4642,
    3481, -3050), (1594, -5258, -3575)), 1, 1, 20,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0402 : BasePool := (.node gPool5p67_pool67Part0400
    gPool5p67_pool67Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0403 : BasePool := (.node gPool5p67_pool67Part0399
    gPool5p67_pool67Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0404 : BasePool := (.leaf ⟨((-3625, -4930, -2350), (5294,
    -3865, -58), (-1342, -1930, 6119)),
    1, 2, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0405 : BasePool := (.leaf ⟨((-1063, 866, -6410), (-6466,
    -313, 1030), (-170, 6490, 905)), 2, 1,
    19, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0406 : BasePool := (.node gPool5p67_pool67Part0404
    gPool5p67_pool67Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0407 : BasePool := (.leaf ⟨((-359, -2638, 5990), (5630,
    2935, 1630), (-3338, 5234, 2105)), 4, 4,
    19, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0408 : BasePool := (.leaf ⟨((55, 3110, -5770), (-5390,
    3305,
    1730), (3730, 4730, 2585)), 4, 0, 10,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0409 : BasePool := (.node gPool5p67_pool67Part0407
    gPool5p67_pool67Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0410 : BasePool := (.node gPool5p67_pool67Part0406
    gPool5p67_pool67Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0411 : BasePool := (.node gPool5p67_pool67Part0403
    gPool5p67_pool67Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0412 : BasePool := (.node gPool5p67_pool67Part0396
    gPool5p67_pool67Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0413 : BasePool := (.leaf ⟨((5735, -530, 3130), (-2638,
    -4391, 4090), (1766,
    -4838, -4055)), 4, 4, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0414 : BasePool := (.leaf ⟨((-1241, 4138, -4930), (-6250,
    425, 1930), (1538, 5066,
    3865)), 2, 4, 20, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0415 : BasePool := (.node gPool5p67_pool67Part0413
    gPool5p67_pool67Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0416 : BasePool := (.leaf ⟨((2087, 5866, 2050), (6166,
    -1687, -1450), (-770, 2390,
    -6055)), 4, 1, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0417 : BasePool := (.leaf ⟨((-405, -5124, 4068), (4860,
    2493, 3624), (-4380, 3240,
    3645)), 0, 5, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0418 : BasePool := (.node gPool5p67_pool67Part0416
    gPool5p67_pool67Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0419 : BasePool := (.node gPool5p67_pool67Part0415
    gPool5p67_pool67Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0420 : BasePool := (.leaf ⟨((5447, -1654, -3250), (-2854,
    1703, -5650),
    (2270, 6110, 695)), 1, 1, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0421 : BasePool := (.leaf ⟨((-3767, -3194, 4310), (-394,
    5417, 3670), (-5350,
    1850, -3305)), 2, 4, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0422 : BasePool := (.node gPool5p67_pool67Part0420
    gPool5p67_pool67Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0423 : BasePool := (.leaf ⟨((-2585, -3730, 4730), (-2078,
    -4279, -4510),
    (5654, -3278, 505)), 4, 1, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0424 : BasePool := (.leaf ⟨((-4727, 3886, 2350), (3614,
    5273, -1450), (-2750,
    250, -5945)), 1, 4, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0425 : BasePool := (.node gPool5p67_pool67Part0423
    gPool5p67_pool67Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0426 : BasePool := (.node gPool5p67_pool67Part0422
    gPool5p67_pool67Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0427 : BasePool := (.node gPool5p67_pool67Part0419
    gPool5p67_pool67Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0428 : BasePool := (.leaf ⟨((-6215, -2030, -470), (-2078,
    5929, 1870), (-154, 1922, -6265)), 1, 4, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0429 : BasePool := (.leaf ⟨((475, -6232, 1976), (-3800,
    1349,
    5168), (-5320, -1520, -3515)), 4, 6, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0430 : BasePool := (.node gPool5p67_pool67Part0428
    gPool5p67_pool67Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0431 : BasePool := (.leaf ⟨((1225, -6014, 2302), (-6430,
    -1015, 770), (-350, -2402, -6089)), 1, 6, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0432 : BasePool := (.leaf ⟨((6263, 1934, -50), (-1234,
    3863,
    -5150), (-1490, 4930, 4055)), 2, 1, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0433 : BasePool := (.node gPool5p67_pool67Part0431
    gPool5p67_pool67Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0434 : BasePool := (.node gPool5p67_pool67Part0430
    gPool5p67_pool67Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0435 : BasePool := (.leaf ⟨((5881, 1930, -2158),
    (-842, 5815, 2906), (2770, -2330, 5465)), 2, 3, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0436 : BasePool := (.leaf ⟨((-4121, -4622, 2150),
    (-4430, 4615, 1430), (-2522, -554, -6025)), 2, 4, 20, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0437 : BasePool := (.node gPool5p67_pool67Part0435
    gPool5p67_pool67Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0438 : BasePool := (.leaf ⟨((-2345, -6110,
    -370), (-5330, 2233, -3094), (3010, -806, -5767)), 2, 6, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0439 : BasePool := (.leaf ⟨((-4265, 4514, -2098),
    (-2270, 695, 6110), (4430, 4702, 1111)), 4, 5, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0440 : BasePool := (.node gPool5p67_pool67Part0438
    gPool5p67_pool67Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0441 : BasePool := (.node gPool5p67_pool67Part0437
    gPool5p67_pool67Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0442 : BasePool := (.node gPool5p67_pool67Part0434
    gPool5p67_pool67Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0443 : BasePool := (.node gPool5p67_pool67Part0427
    gPool5p67_pool67Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0444 : BasePool := (.node gPool5p67_pool67Part0412
    gPool5p67_pool67Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0445 : BasePool := (.leaf ⟨((1751, 4118, -4790), (4310,
    2855, 4030), (4618, -4226, -1945)), 2, 1, 19, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0446 : BasePool := (.leaf ⟨((425, 6350, 1570), (-3842,
    -1031, 5210), (5294, -1258, 3655)), 2, 1, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0447 : BasePool := (.node gPool5p67_pool67Part0445
    gPool5p67_pool67Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0448 : BasePool := (.leaf ⟨((-2567, -706, 5990), (-5294,
    3383, -1870), (-2890, -5570, -1895)), 4, 1, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0449 : BasePool := (.leaf ⟨((-1241, -4138, -4930), (6250,
    425, -1930), (1538, -5066, 3865)), 4, 1, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0450 : BasePool := (.node gPool5p67_pool67Part0448
    gPool5p67_pool67Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0451 : BasePool := (.node gPool5p67_pool67Part0447
    gPool5p67_pool67Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0452 : BasePool := (.leaf ⟨((1751, 4790, 4118), (4618,
    1945,
    -4226), (-4310, 4030, -2855)), 1, 2, 20, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0453 : BasePool := (.leaf ⟨((887, -6466, -610), (-6466,
    -937, 530), (-610, 530, -6505)), 1, 4, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0454 : BasePool := (.node gPool5p67_pool67Part0452
    gPool5p67_pool67Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0455 : BasePool := (.leaf ⟨((3305, 3110, 4730), (1850,
    4583,
    -4306), (-5350, 3506, 1433)), 1, 5, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0456 : BasePool := (.leaf ⟨((-4345, 4730, 1310), (1510,
    2953, -5654), (-4670, -3446, -3047)), 1, 6, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0457 : BasePool := (.node gPool5p67_pool67Part0455
    gPool5p67_pool67Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0458 : BasePool := (.node gPool5p67_pool67Part0454
    gPool5p67_pool67Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0459 : BasePool := (.node gPool5p67_pool67Part0451
    gPool5p67_pool67Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0460 : BasePool := (.leaf ⟨((-2407, -5626, 2350), (-6074,
    1993, -1450), (530, -2710, -5945)), 2, 1,
    6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0461 : BasePool := (.leaf ⟨((2537, 6034, -350), (-1666,
    1063, 6250), (5810, -2330, 1945)), 4, 4, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0462 : BasePool := (.node gPool5p67_pool67Part0460
    gPool5p67_pool67Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0463 : BasePool := (.leaf ⟨((6343, -1370, -926), (1510,
    6295, 1030), (674, -1210, 6407)), 1, 2, 20, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0464 : BasePool := (.leaf ⟨((-3065, -530, 5770), (-3430,
    -5095, -2290), (4670, -4090, 2105)), 1, 0, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0465 : BasePool := (.node gPool5p67_pool67Part0463
    gPool5p67_pool67Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0466 : BasePool := (.node gPool5p67_pool67Part0462
    gPool5p67_pool67Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0467 : BasePool := (.leaf ⟨((3767, 3890, -3694), (-2770,
    -2455, -5410), (-4594, 4670, 233)), 1, 2,
    8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0468 : BasePool := (.leaf ⟨((503, 5210, -3946), (-5350,
    -1945, -3250), (-3754, 3470, 4103)), 1, 2, 15,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0469 : BasePool := (.node gPool5p67_pool67Part0467
    gPool5p67_pool67Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0470 : BasePool := (.leaf ⟨((-7, -6430, 1274), (6110,
    455,
    2330), (-2374, 1190, 5993)), 1, 2, 17,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0471 : BasePool := (.leaf ⟨((-185, 6202, -2114), (-4970,
    -1511, -3998), (-4270, 1490, 4745)), 1, 5, 4,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0472 : BasePool := (.node gPool5p67_pool67Part0470
    gPool5p67_pool67Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0473 : BasePool := (.node gPool5p67_pool67Part0469
    gPool5p67_pool67Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0474 : BasePool := (.node gPool5p67_pool67Part0466
    gPool5p67_pool67Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0475 : BasePool := (.node gPool5p67_pool67Part0459
    gPool5p67_pool67Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0476 : BasePool := (.leaf ⟨((-3305, -4310, 3670), (-5350,
    3767, -394),
    (-1850, -3194, -5417)), 1, 5, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0477 : BasePool := (.leaf ⟨((2695, 5866, 1138), (-5830,
    2855, -910),
    (-1310, -638, 6391)), 1, 5, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0478 : BasePool := (.node gPool5p67_pool67Part0476
    gPool5p67_pool67Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0479 : BasePool := (.leaf ⟨((-5335, -3262, -1966), (3730,
    -5159,
    -1562), (-770, -2390, 6055)), 1, 5, 19, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0480 : BasePool := (.leaf ⟨((-937, -6466, -530), (6466,
    -887, -610),
    (530, -610, 6505)), 2, 1, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0481 : BasePool := (.node gPool5p67_pool67Part0479
    gPool5p67_pool67Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0482 : BasePool := (.node gPool5p67_pool67Part0478
    gPool5p67_pool67Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0483 : BasePool := (.leaf ⟨((6263, 734, -1790), (866,
    -6487,
    370), (-1730, -590, -6295)), 2, 1, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0484 : BasePool := (.leaf ⟨((-937, -5770, -2966), (-5210,
    2455,
    -3130), (3866, 1910, -4937)), 2, 2, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0485 : BasePool := (.node gPool5p67_pool67Part0483
    gPool5p67_pool67Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0486 : BasePool := (.leaf ⟨((-4745, -4430, -910), (2626,
    -1625, -5782), (3682, -4550, 2951)), 2, 2, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0487 : BasePool := (.leaf ⟨((1225, 6070, 2150), (-4666,
    2345,
    -3962), (-4438, -790, 4759)), 2, 3, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0488 : BasePool := (.node gPool5p67_pool67Part0486
    gPool5p67_pool67Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0489 : BasePool := (.node gPool5p67_pool67Part0485
    gPool5p67_pool67Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0490 : BasePool := (.node gPool5p67_pool67Part0482
    gPool5p67_pool67Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0491 : BasePool := (.leaf ⟨((-2633, 5794,
    -1570), (-5294, -1433, 3590), (2830, 2710, 5255)), 2, 4, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0492 : BasePool := (.leaf ⟨((4055, 4838,
    -1766), (-4090, 4391, 2638), (3130, -530, 5735)), 2, 5, 19, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0493 : BasePool := (.node gPool5p67_pool67Part0491
    gPool5p67_pool67Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0494 : BasePool := (.leaf ⟨((-4825,
    3746, -2378), (4430, 4265, -2270), (250, -3278, -5671)), 2, 6, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0495 : BasePool := (.leaf ⟨((4327, 4886,
    610), (4486, -3577, -3170), (-2030, 2510, -5705)), 3, 1, 20, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0496 : BasePool := (.node gPool5p67_pool67Part0494
    gPool5p67_pool67Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0497 : BasePool := (.node gPool5p67_pool67Part0493
    gPool5p67_pool67Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0498 : BasePool := (.leaf ⟨((-1655, 6230, -1190), (6314,
    1735, 302), (602, -1070, -6439)), 3, 2, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0499 : BasePool := (.leaf ⟨((2183,
    -5294, -3190), (3806, 3817, -3730), (4870, -610, 4345)), 3, 4, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0500 : BasePool := (.node gPool5p67_pool67Part0498
    gPool5p67_pool67Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0501 : BasePool := (.leaf ⟨((-697,
    -2954, 5810), (-6454, -503, -1030), (910, -5830, -2855)), 3, 4, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0502 : BasePool := (.leaf ⟨((-631, -842,
    6470), (4870, 4265, 1030), (-4342, 4906, 215)), 3, 4, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0503 : BasePool := (.node gPool5p67_pool67Part0501
    gPool5p67_pool67Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0504 : BasePool := (.node gPool5p67_pool67Part0500
    gPool5p67_pool67Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0505 : BasePool := (.node gPool5p67_pool67Part0497
    gPool5p67_pool67Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0506 : BasePool := (.node gPool5p67_pool67Part0490
    gPool5p67_pool67Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0507 : BasePool := (.node gPool5p67_pool67Part0475
    gPool5p67_pool67Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0508 : BasePool := (.node gPool5p67_pool67Part0444
    gPool5p67_pool67Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0509 : BasePool := (.node gPool5p67_pool67Part0381
    gPool5p67_pool67Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p67_pool67Part0510 : BasePool := (.node gPool5p67_pool67Part0254
    gPool5p67_pool67Part0509)

/-- Generated certificate root. -/
noncomputable def pool67 : BasePool := gPool5p67_pool67Part0510

theorem pool67_ok : poolValid 19 23 dirs19 dirs23 pool67 = true := by
  decide +kernel

end Sun273568.Quad.Geo5
