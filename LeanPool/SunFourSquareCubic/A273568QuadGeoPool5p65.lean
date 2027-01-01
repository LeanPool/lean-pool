/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable5

/-! # Quad Geo Pool5p65 -/

@[expose] public section

namespace Sun273568.Quad.Geo5
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool65` for the quad geo pool5p65 case. -/
noncomputable abbrev gPool5p65_pool65_part_0000 : BasePool := (.leaf ⟨((6439, -1010, 698), (1202,
    5945, -2486), (-250, 2570, 6025)), 2, 3, 19, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0001 : BasePool := (.leaf ⟨((-5545, 3058, -1694), (-3410,
    -5431,
    1358), (-770, 2030, 6185)), 4, 6, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0002 : BasePool := (.node gPool5p65_pool65_part_0000
    gPool5p65_pool65_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0003 : BasePool := (.leaf ⟨((4395, -2772, 3996), (180,
    5475,
    3600), (-4860, -2304, 3747)), 0, 6, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0004 : BasePool := (.leaf ⟨((5593, -1826, 2890), (-3374,
    -2057,
    5230), (-550, -5950, -2695)), 1, 1, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0005 : BasePool := (.node gPool5p65_pool65_part_0003
    gPool5p65_pool65_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0006 : BasePool := (.node gPool5p65_pool65_part_0002
    gPool5p65_pool65_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0007 : BasePool := (.leaf ⟨((1559, 6362, 250),
    (-4730, 985, 4430), (4262, -1234, 4825)), 2, 1, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0008 : BasePool := (.leaf ⟨((-905, -170, -6490), (-806,
    6505, -58), (6442, 790, -919)), 2, 2, 19, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0009 : BasePool := (.node gPool5p65_pool65_part_0007
    gPool5p65_pool65_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0010 : BasePool := (.leaf ⟨((4055, -4150, -3050), (-3130,
    1097, -5654), (4090, 4954, -1303)), 2, 5, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0011 : BasePool := (.leaf ⟨((2695, 4546, 3878), (4430,
    -4375,
    2050), (4010, 1778, -4871)), 2, 5, 19, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0012 : BasePool := (.node gPool5p65_pool65_part_0010
    gPool5p65_pool65_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0013 : BasePool := (.node gPool5p65_pool65_part_0009
    gPool5p65_pool65_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0014 : BasePool := (.node gPool5p65_pool65_part_0006
    gPool5p65_pool65_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0015 : BasePool := (.leaf ⟨((-6025, -1070,
    2350), (2150, 1225, 6070), (-1430, 6350, -775)), 4, 0, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0016 : BasePool := (.leaf ⟨((-4151, -4670, 1982),
    (3682, -4535, -2974), (3490, -770, 5495)), 2, 2, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0017 : BasePool := (.node gPool5p65_pool65_part_0015
    gPool5p65_pool65_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0018 : BasePool := (.leaf ⟨((405, -1260, 6420),
    (-6540, 99, 432), (-180, -6432, -1251)), 0, 5, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0019 : BasePool := (.leaf ⟨((695, 6110, -2270), (-4702,
    -1111, -4430), (-4514, 2098, 4265)), 2, 1, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0020 : BasePool := (.node gPool5p65_pool65_part_0018
    gPool5p65_pool65_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0021 : BasePool := (.node gPool5p65_pool65_part_0017
    gPool5p65_pool65_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0022 : BasePool := (.leaf ⟨((1975, 3694, 5042),
    (-1570, -4825, 4150), (6050, -2458, -569)), 2, 5, 19, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0023 : BasePool := (.leaf ⟨((-217, 5594, 3410), (-6506,
    217, -770), (-770, -3410, 5545)), 1, 1, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0024 : BasePool := (.node gPool5p65_pool65_part_0022
    gPool5p65_pool65_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0025 : BasePool := (.leaf ⟨((-5815, -2830, -1070), (706,
    985, -6442), (2942, -5830, -569)), 2, 2, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0026 : BasePool := (.leaf ⟨((-5595, 3240, -1080), (1944,
    1317,
    -6120), (-2808, -5544, -2085)), 0, 1, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0027 : BasePool := (.node gPool5p65_pool65_part_0025
    gPool5p65_pool65_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0028 : BasePool := (.node gPool5p65_pool65_part_0024
    gPool5p65_pool65_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0029 : BasePool := (.node gPool5p65_pool65_part_0021
    gPool5p65_pool65_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0030 : BasePool := (.node gPool5p65_pool65_part_0014
    gPool5p65_pool65_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0031 : BasePool := (.leaf ⟨((679,
    622, 6490), (-6430, -1015, 770), (1078, -6446, 505)), 1, 1, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0032 : BasePool := (.leaf ⟨((-4375, 1778,
    -4546), (2050, -4871, -3878), (-4430, -4010, 2695)), 1, 5, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0033 : BasePool := (.node gPool5p65_pool65_part_0031
    gPool5p65_pool65_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0034 : BasePool := (.leaf ⟨((1895,
    -5746, 2522), (4030, -905, -5090), (4810, 3022, 3271)), 1, 5, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0035 : BasePool := (.leaf ⟨((-5335, 2522,
    -2854), (1430, 5879, 2522), (3530, 1430, -5335)), 1, 5, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0036 : BasePool := (.node gPool5p65_pool65_part_0034
    gPool5p65_pool65_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0037 : BasePool := (.node gPool5p65_pool65_part_0033
    gPool5p65_pool65_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0038 : BasePool := (.leaf ⟨((5447, -70, 3646), (1450,
    6055,
    -2050), (-3346, 2510, 5047)), 2, 2, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0039 : BasePool := (.leaf ⟨((-2569,
    1030, -5942), (3958, -4585, -2506), (-4550, -4570, 1175)), 4, 2, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0040 : BasePool := (.node gPool5p65_pool65_part_0038
    gPool5p65_pool65_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0041 : BasePool := (.leaf ⟨((-3271, 4810, 3022), (2522,
    -1895, 5746), (5090, 4030, -905)), 4, 2, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0042 : BasePool := (.leaf ⟨((41,
    -6230, 2038), (-6538, -185, -434), (470, -2030, -6215)), 4, 2, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0043 : BasePool := (.node gPool5p65_pool65_part_0041
    gPool5p65_pool65_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0044 : BasePool := (.node gPool5p65_pool65_part_0040
    gPool5p65_pool65_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0045 : BasePool := (.node gPool5p65_pool65_part_0037
    gPool5p65_pool65_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0046 : BasePool := (.leaf ⟨((505, -1078, 6446), (6490,
    -679,
    -622), (770, 6430, 1015)), 4, 5, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0047 : BasePool := (.leaf ⟨((-985, 5830, -2830), (-1126,
    2665, 5882), (6382, 1370, 601)), 3, 2, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0048 : BasePool := (.node gPool5p65_pool65_part_0046
    gPool5p65_pool65_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0049 : BasePool := (.leaf ⟨((-4889, -2702, -3430), (770,
    4535, -4670), (4298, -3886, -3065)), 2, 1, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0050 : BasePool := (.leaf ⟨((-425, -1930, -6250), (-6350,
    1625, -70), (1570, 6050, -1975)), 4, 0, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0051 : BasePool := (.node gPool5p65_pool65_part_0049
    gPool5p65_pool65_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0052 : BasePool := (.node gPool5p65_pool65_part_0048
    gPool5p65_pool65_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0053 : BasePool := (.leaf ⟨((3655, -1870, -5110), (686,
    6265, -1802), (5398, 470, 3689)), 4, 2, 20,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0054 : BasePool := (.leaf ⟨((-6295, 1730, 590), (146,
    2585,
    -6022), (-1822, -5770, -2521)), 1, 2, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0055 : BasePool := (.node gPool5p65_pool65_part_0053
    gPool5p65_pool65_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0056 : BasePool := (.leaf ⟨((-3193, 4430, 3626), (-2450,
    2695, -5450), (-5174, -4010, 343)), 1, 2, 11,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0057 : BasePool := (.leaf ⟨((-1433, -3590, -5294), (2710,
    -5255, 2830), (-5794, -1570, 2633)), 1, 2, 20,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0058 : BasePool := (.node gPool5p65_pool65_part_0056
    gPool5p65_pool65_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0059 : BasePool := (.node gPool5p65_pool65_part_0055
    gPool5p65_pool65_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0060 : BasePool := (.node gPool5p65_pool65_part_0052
    gPool5p65_pool65_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0061 : BasePool := (.node gPool5p65_pool65_part_0045
    gPool5p65_pool65_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0062 : BasePool := (.node gPool5p65_pool65_part_0030
    gPool5p65_pool65_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0063 : BasePool := (.leaf ⟨((1399, -6110, 1918), (4382,
    2345, 4274),
    (-4670, 370, 4585)), 1, 3, 20, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0064 : BasePool := (.leaf ⟨((985, -4730, -4430), (-6362,
    -1559, 250), (-1234,
    4262, -4825)), 1, 4, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0065 : BasePool := (.node gPool5p65_pool65_part_0063
    gPool5p65_pool65_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0066 : BasePool := (.leaf ⟨((-4345, 1310, 4730), (-142,
    6281, -1870), (-4906,
    -1342, -4135)), 1, 4, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0067 : BasePool := (.leaf ⟨((1625, 6350, -70), (-3682,
    1001,
    5330), (5174, -1282,
    3815)), 1, 4, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0068 : BasePool := (.node gPool5p65_pool65_part_0066
    gPool5p65_pool65_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0069 : BasePool := (.node gPool5p65_pool65_part_0065
    gPool5p65_pool65_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0070 : BasePool := (.leaf ⟨((-3655, 2690, 4730), (-4562,
    1591, -4430),
    (-2966, -5762, 985)), 1, 4, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0071 : BasePool := (.leaf ⟨((5095, -2030, -3590), (2290,
    -3353, 5146),
    (-3430, -5254, -1897)), 1, 5, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0072 : BasePool := (.node gPool5p65_pool65_part_0070
    gPool5p65_pool65_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0073 : BasePool := (.leaf ⟨((-4055, -5150, -50), (4930,
    -3863,
    -1934), (1490, -1234, 6263)), 1, 5, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0074 : BasePool := (.leaf ⟨((839, 4502, 4690), (-3130,
    -3865, 4270),
    (5698, -2786, 1655)), 2, 1, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0075 : BasePool := (.node gPool5p65_pool65_part_0073
    gPool5p65_pool65_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0076 : BasePool := (.node gPool5p65_pool65_part_0072
    gPool5p65_pool65_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0077 : BasePool := (.node gPool5p65_pool65_part_0069
    gPool5p65_pool65_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0078 : BasePool := (.leaf ⟨((601, -5882, -2830),
    (1370, -2665, 5830), (-6382, -1126, 985)), 2, 1, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0079 : BasePool := (.leaf ⟨((-1177, -5950, -2486),
    (1310, -2695, 5830), (-6314, 550, 1673)), 2, 2, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0080 : BasePool := (.node gPool5p65_pool65_part_0078
    gPool5p65_pool65_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0081 : BasePool := (.leaf ⟨((2455, 6070, -310),
    (2666, -775, 5938), (5462, -2350, -2759)), 2, 2, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0082 : BasePool := (.leaf ⟨((3383, 5570, 706), (-1870,
    1895, -5990), (-5294, 2890, 2567)), 2, 3, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0083 : BasePool := (.node gPool5p65_pool65_part_0081
    gPool5p65_pool65_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0084 : BasePool := (.node gPool5p65_pool65_part_0080
    gPool5p65_pool65_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0085 : BasePool := (.leaf ⟨((-1303, -4990,
    -4046), (-1870, -3655, 5110), (-6146, 2170, -697)), 2, 3, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0086 : BasePool := (.leaf ⟨((-3929, 4570,
    -2578), (422, -2935, -5846), (-5230, -3670, 1465)), 2, 3, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0087 : BasePool := (.node gPool5p65_pool65_part_0085
    gPool5p65_pool65_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0088 : BasePool := (.leaf ⟨((697,
    6454, -910), (2954, 503, 5830), (5810, -1030, -2855)), 2, 4, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0089 : BasePool := (.leaf ⟨((-2407, 3326,
    5110), (574, 5593, -3370), (-6070, -790, -2345)), 2, 4, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0090 : BasePool := (.node gPool5p65_pool65_part_0088
    gPool5p65_pool65_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0091 : BasePool := (.node gPool5p65_pool65_part_0087
    gPool5p65_pool65_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0092 : BasePool := (.node gPool5p65_pool65_part_0084
    gPool5p65_pool65_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0093 : BasePool := (.node gPool5p65_pool65_part_0077
    gPool5p65_pool65_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0094 : BasePool := (.leaf ⟨((-3481, -5542, 370), (1030,
    -215, 6470), (-5458, 3494, 985)), 2, 4, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0095 : BasePool := (.leaf ⟨((-4585, 3098, 3514), (-4570,
    -4039, -2402), (1030, -4130, 4985)), 2, 5, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0096 : BasePool := (.node gPool5p65_pool65_part_0094
    gPool5p65_pool65_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0097 : BasePool := (.leaf ⟨((-775, -6358, -1394), (4250,
    569, -4958), (4930, -1490, 4055)), 2, 5, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0098 : BasePool := (.leaf ⟨((5495, -3490, -770), (-3410,
    -4697, -3046), (1070, 2954, -5753)), 2, 5, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0099 : BasePool := (.node gPool5p65_pool65_part_0097
    gPool5p65_pool65_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0100 : BasePool := (.node gPool5p65_pool65_part_0096
    gPool5p65_pool65_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0101 : BasePool := (.leaf ⟨((-4409, 3590, -3262), (1238,
    5095, 3934), (4690, 2030, -4105)), 4, 2,
    1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0102 : BasePool := (.leaf ⟨((3305, -1730, -5390), (-350,
    6167, -2194), (5650, 1394, 3017)), 4, 5, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0103 : BasePool := (.node gPool5p65_pool65_part_0101
    gPool5p65_pool65_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0104 : BasePool := (.leaf ⟨((-1225, 5722, -2954), (2150,
    -2471, -5678), (-6070, -2030, -1415)), 4, 5, 5,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0105 : BasePool := (.leaf ⟨((-455, -6286, 1802), (4430,
    -1625, -4550), (4810, 902, 4361)), 4, 5, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0106 : BasePool := (.node gPool5p65_pool65_part_0104
    gPool5p65_pool65_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0107 : BasePool := (.node gPool5p65_pool65_part_0103
    gPool5p65_pool65_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0108 : BasePool := (.node gPool5p65_pool65_part_0100
    gPool5p65_pool65_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0109 : BasePool := (.leaf ⟨((-775, -6494, 442), (4930,
    -295,
    4310), (-4250, 842, 4919)), 4,
    6, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0110 : BasePool := (.leaf ⟨((3305, -5630, -590), (4286,
    2935, -3998), (3698, 1630, 5161)), 4, 3, 5,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0111 : BasePool := (.node gPool5p65_pool65_part_0109
    gPool5p65_pool65_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0112 : BasePool := (.leaf ⟨((-2345, 3962, -4666), (-790,
    4759, 4438), (6070, 2150, -1225)), 4, 6, 4,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0113 : BasePool := (.leaf ⟨((775, 3446, 5522), (1430,
    5335,
    -3530), (-6350, 1622, -121)), 4, 6, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0114 : BasePool := (.node gPool5p65_pool65_part_0112
    gPool5p65_pool65_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0115 : BasePool := (.node gPool5p65_pool65_part_0111
    gPool5p65_pool65_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0116 : BasePool := (.leaf ⟨((1225, -2150, 6070), (1070,
    -6025, -2350), (6350, 1430, -775)), 1, 0,
    5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0117 : BasePool := (.leaf ⟨((5209, 370, -3962), (-3038,
    4585, -3566), (2570, 4670, 3815)), 1, 3, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0118 : BasePool := (.node gPool5p65_pool65_part_0116
    gPool5p65_pool65_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0119 : BasePool := (.leaf ⟨((-4345, 4670, 1510), (-4174,
    -2455, -4418), (-2582, -3890, 4601)), 2, 3, 16,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0120 : BasePool := (.leaf ⟨((2455, -5990, -1030), (-3890,
    -695, -5230), (4670, 2570, -3815)), 2, 0, 4,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0121 : BasePool := (.node gPool5p65_pool65_part_0119
    gPool5p65_pool65_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0122 : BasePool := (.node gPool5p65_pool65_part_0118
    gPool5p65_pool65_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0123 : BasePool := (.node gPool5p65_pool65_part_0115
    gPool5p65_pool65_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0124 : BasePool := (.node gPool5p65_pool65_part_0108
    gPool5p65_pool65_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0125 : BasePool := (.node gPool5p65_pool65_part_0093
    gPool5p65_pool65_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0126 : BasePool := (.node gPool5p65_pool65_part_0062
    gPool5p65_pool65_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0127 : BasePool := (.leaf ⟨((1625, 6350, 70), (1930,
    -425,
    -6250), (-6050, 1570, -1975)), 2, 0, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0128 : BasePool := (.leaf ⟨((2787, -3600, -4716), (-2016,
    -5475,
    2988), (-5580, 180, -3435)), 0, 3, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0129 : BasePool := (.node gPool5p65_pool65_part_0127
    gPool5p65_pool65_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0130 : BasePool := (.leaf ⟨((-2695, 4430, 4010), (2450,
    -3193,
    5174), (5450, 3626, -343)), 1, 6, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0131 : BasePool := (.leaf ⟨((4375, -2570, -4150), (-4774,
    -3415, -2918),
    (-1018, 4970, -4151)), 2, 3, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0132 : BasePool := (.node gPool5p65_pool65_part_0130
    gPool5p65_pool65_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0133 : BasePool := (.node gPool5p65_pool65_part_0129
    gPool5p65_pool65_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0134 : BasePool := (.leaf ⟨((-4985, -1654, -3922),
    (-1370,
    -5095, 3890), (-4030, 3778, 3529)), 4, 5, 19, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0135 : BasePool := (.leaf ⟨((6265, 1870, -470), (1922,
    -5929,
    2030), (154, -2078, -6215)), 1, 1, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0136 : BasePool := (.node gPool5p65_pool65_part_0134
    gPool5p65_pool65_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0137 : BasePool := (.leaf ⟨((5335, 3130, 2170), (3338,
    -5641,
    -70), (1834, 1162, -6185)), 1, 1, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0138 : BasePool := (.leaf ⟨((3017, 2390, 5306), (3130,
    -5705, 790),
    (4906, 2170, -3767)), 1, 2, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0139 : BasePool := (.node gPool5p65_pool65_part_0137
    gPool5p65_pool65_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0140 : BasePool := (.node gPool5p65_pool65_part_0136
    gPool5p65_pool65_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0141 : BasePool := (.node gPool5p65_pool65_part_0133
    gPool5p65_pool65_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0142 : BasePool := (.leaf ⟨((-4825, 4262, -1234),
    (-250, 1559, 6362), (4430, 4730, -985)), 1, 5, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0143 : BasePool := (.leaf ⟨((-743, -4430, -4774), (5410,
    -3095, 2030), (-3626, -3710, 4007)), 2, 2, 19, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0144 : BasePool := (.node gPool5p65_pool65_part_0142
    gPool5p65_pool65_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0145 : BasePool := (.leaf ⟨((-985, -4430, -4730),
    (-1234, 4825, -4262), (6362, 250, -1559)), 4, 2, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0146 : BasePool := (.leaf ⟨((-5335, -3614, -1202),
    (3470, -5465, 1030), (-1570, 202, 6361)), 4, 5, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0147 : BasePool := (.node gPool5p65_pool65_part_0145
    gPool5p65_pool65_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0148 : BasePool := (.node gPool5p65_pool65_part_0144
    gPool5p65_pool65_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0149 : BasePool := (.leaf ⟨((215, 6470,
    -1030), (4342, 631, 4870), (4906, -842, -4265)), 1, 1, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0150 : BasePool := (.leaf ⟨((5095, -226, 4118),
    (-530, 6455, 1010), (-4090, -1118, 4999)), 4, 6, 20, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0151 : BasePool := (.node gPool5p65_pool65_part_0149
    gPool5p65_pool65_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0152 : BasePool := (.leaf ⟨((-5735, -3130,
    530), (-2038, 2791, -5570), (2434, -5038, -3415)), 4, 1, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0153 : BasePool := (.leaf ⟨((-5595, -1080,
    -3240), (-1080, 6459, -288), (3240, 288, -5691)), 0, 5, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0154 : BasePool := (.node gPool5p65_pool65_part_0152
    gPool5p65_pool65_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0155 : BasePool := (.node gPool5p65_pool65_part_0151
    gPool5p65_pool65_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0156 : BasePool := (.node gPool5p65_pool65_part_0148
    gPool5p65_pool65_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0157 : BasePool := (.node gPool5p65_pool65_part_0141
    gPool5p65_pool65_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0158 : BasePool := (.leaf ⟨((2935, -5630, 1630), (4286,
    3305, 3698), (-3998, -590, 5161)), 1, 2, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0159 : BasePool := (.leaf ⟨((-3095, 5626, 1318), (4870,
    1735, 4030), (3110, 2882, -4999)), 1, 5, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0160 : BasePool := (.node gPool5p65_pool65_part_0158
    gPool5p65_pool65_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0161 : BasePool := (.leaf ⟨((1945, -6098, 1414), (610,
    -1289, -6398), (6230, 2030, 185)), 1, 6, 19, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0162 : BasePool := (.leaf ⟨((695, 6518, 26), (5990, -649,
    2582), (2570, -250, -6025)), 1, 6, 20, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0163 : BasePool := (.node gPool5p65_pool65_part_0161
    gPool5p65_pool65_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0164 : BasePool := (.node gPool5p65_pool65_part_0160
    gPool5p65_pool65_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0165 : BasePool := (.leaf ⟨((-6103, -754, -2270), (-446,
    -5753, 3110), (-2350, 3050, 5305)), 2, 1, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0166 : BasePool := (.leaf ⟨((775, 6070, -2350), (4954,
    985,
    4178), (4222, -2270, -4471)), 2, 3, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0167 : BasePool := (.node gPool5p65_pool65_part_0165
    gPool5p65_pool65_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0168 : BasePool := (.leaf ⟨((-1015, -622, -6446), (-6430,
    -679, 1078), (-770, 6490, -505)), 2, 5, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0169 : BasePool := (.leaf ⟨((425, 5294, -3842), (1570,
    3655,
    5210), (6350, -1258, -1031)), 2, 6, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0170 : BasePool := (.node gPool5p65_pool65_part_0168
    gPool5p65_pool65_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0171 : BasePool := (.node gPool5p65_pool65_part_0167
    gPool5p65_pool65_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0172 : BasePool := (.node gPool5p65_pool65_part_0164
    gPool5p65_pool65_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0173 : BasePool := (.leaf ⟨((-5495, -770, -3490), (1070,
    5753, -2954), (3410, -3046, -4697)), 2, 6, 17,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0174 : BasePool := (.leaf ⟨((-2521, 6022, -590), (5770,
    2585, 1730), (1822, 146, -6295)), 4, 1, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0175 : BasePool := (.node gPool5p65_pool65_part_0173
    gPool5p65_pool65_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0176 : BasePool := (.leaf ⟨((-4681, -2858, -3590), (4150,
    -4825, -1570), (-1958, -3394, 5255)), 4, 1, 17,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0177 : BasePool := (.leaf ⟨((775, -2350, -6070), (5938,
    2759, -310), (2666, -5462, 2455)), 4, 1, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0178 : BasePool := (.node gPool5p65_pool65_part_0176
    gPool5p65_pool65_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0179 : BasePool := (.node gPool5p65_pool65_part_0175
    gPool5p65_pool65_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0180 : BasePool := (.leaf ⟨((2281, 6110, -658), (-658,
    -455,
    -6506), (-6110, 2330, 455)), 4, 3, 15,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0181 : BasePool := (.leaf ⟨((1751, -4790, -4118), (-4618,
    1945, -4226), (4310, 4030, -2855)), 4, 3, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0182 : BasePool := (.node gPool5p65_pool65_part_0180
    gPool5p65_pool65_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0183 : BasePool := (.leaf ⟨((2297, -5990, -1346), (-1850,
    695, -6250), (5854, 2570, -1447)), 4, 3, 17,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0184 : BasePool := (.leaf ⟨((1225, 6014, -2302), (6430,
    -1015, 770), (350, -2402, -6089)), 4, 6, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0185 : BasePool := (.node gPool5p65_pool65_part_0183
    gPool5p65_pool65_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0186 : BasePool := (.node gPool5p65_pool65_part_0182
    gPool5p65_pool65_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0187 : BasePool := (.node gPool5p65_pool65_part_0179
    gPool5p65_pool65_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0188 : BasePool := (.node gPool5p65_pool65_part_0172
    gPool5p65_pool65_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0189 : BasePool := (.node gPool5p65_pool65_part_0157
    gPool5p65_pool65_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0190 : BasePool := (.leaf ⟨((-6055, -770, -2390), (2050,
    2087, -5866), (1450,
    -6166, -1687)), 4, 6, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0191 : BasePool := (.leaf ⟨((3017, 5306, 2390), (-4906,
    3767, -2170), (-3130, -790,
    5705)), 1, 1, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0192 : BasePool := (.node gPool5p65_pool65_part_0190
    gPool5p65_pool65_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0193 : BasePool := (.leaf ⟨((5705, 2390, -2170), (-118,
    -4249, -4990), (-3226,
    4382, -3655)), 1, 1, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0194 : BasePool := (.leaf ⟨((1031, 5210, 3842), (-1258,
    -3655, 5294), (6350, -1570,
    425)), 1, 3, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0195 : BasePool := (.node gPool5p65_pool65_part_0193
    gPool5p65_pool65_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0196 : BasePool := (.node gPool5p65_pool65_part_0192
    gPool5p65_pool65_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0197 : BasePool := (.leaf ⟨((-3767, -5306, -790), (4906,
    -3017, -3130),
    (2170, -2390, 5705)), 2, 1, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0198 : BasePool := (.leaf ⟨((-1049, -1790, 6218), (-82,
    -6295, -1826), (6470,
    -370, 985)), 2, 2, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0199 : BasePool := (.node gPool5p65_pool65_part_0197
    gPool5p65_pool65_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0200 : BasePool := (.leaf ⟨((-4105, 3010, -4130), (3122,
    5671, 1030), (4046,
    -1322, -4985)), 4, 1, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0201 : BasePool := (.leaf ⟨((4265, 4474, 2182), (4870,
    -4345, -610), (1030, 2018,
    -6151)), 4, 5, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0202 : BasePool := (.node gPool5p65_pool65_part_0200
    gPool5p65_pool65_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0203 : BasePool := (.node gPool5p65_pool65_part_0199
    gPool5p65_pool65_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0204 : BasePool := (.node gPool5p65_pool65_part_0196
    gPool5p65_pool65_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0205 : BasePool := (.leaf ⟨((-3305, 4310, -3670), (5350,
    3767,
    -394), (1850, -3194, -5417)), 4, 5, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0206 : BasePool := (.leaf ⟨((2777, -530, 5914), (3890,
    5095,
    -1370),
    (-4486, 4090, 2473)), 4, 3, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0207 : BasePool := (.node gPool5p65_pool65_part_0205
    gPool5p65_pool65_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0208 : BasePool := (.leaf ⟨((5013, 2340, 3516), (1884,
    3645,
    -5112),
    (-3780, 4920, 2115)), 0, 3, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0209 : BasePool := (.leaf ⟨((-185, -2030, 6230), (-6398,
    -1289, -610), (1414,
    -6098, -1945)), 2, 1, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0210 : BasePool := (.node gPool5p65_pool65_part_0208
    gPool5p65_pool65_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0211 : BasePool := (.node gPool5p65_pool65_part_0207
    gPool5p65_pool65_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0212 : BasePool := (.leaf ⟨((-5033, -2330, 3494), (3370,
    -5495,
    1190), (2506, 2710, 5417)), 2, 3, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0213 : BasePool := (.leaf ⟨((41, -5990, 2662), (-4538,
    1895,
    4334),
    (-4730, -1870, -4135)), 4, 3, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0214 : BasePool := (.node gPool5p65_pool65_part_0212
    gPool5p65_pool65_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0215 : BasePool := (.leaf ⟨((3193, -2450, -5174), (4430,
    -2695,
    4010), (-3626, -5450, 343)), 1, 3, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0216 : BasePool := (.leaf ⟨((-1465, 6074, 1982), (3130,
    2455, -5210),
    (-5570, -218, -3449)), 1, 5, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0217 : BasePool := (.node gPool5p65_pool65_part_0215
    gPool5p65_pool65_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0218 : BasePool := (.node gPool5p65_pool65_part_0214
    gPool5p65_pool65_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0219 : BasePool := (.node gPool5p65_pool65_part_0211
    gPool5p65_pool65_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0220 : BasePool := (.node gPool5p65_pool65_part_0204
    gPool5p65_pool65_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0221 : BasePool := (.leaf ⟨((-55, 4942,
    4306), (5090, -2681, 3142), (4130, 3370, -3815)), 4, 5, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0222 : BasePool := (.leaf ⟨((2935, -2638, 5234),
    (-5630, 359, 3338), (-1630, -5990, -2105)), 4, 6, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0223 : BasePool := (.node gPool5p65_pool65_part_0221
    gPool5p65_pool65_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0224 : BasePool := (.leaf ⟨((-4585, 3958,
    2506), (1030, -2569, 5942), (4570, 4550, 1175)), 4, 6, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0225 : BasePool := (.leaf ⟨((-4825, -250, 4430),
    (-1570, -6025, -2050), (4150, -2570, 4375)), 1, 0, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0226 : BasePool := (.node gPool5p65_pool65_part_0224
    gPool5p65_pool65_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0227 : BasePool := (.node gPool5p65_pool65_part_0223
    gPool5p65_pool65_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0228 : BasePool := (.leaf ⟨((6055,
    -2510, 70), (-818, -1799, 6250), (-2374, -5782, -1975)), 1, 1, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0229 : BasePool := (.leaf ⟨((-5209, 838,
    -3890), (3670, -1465, -5230), (-1538, -6334, 695)), 4, 1, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0230 : BasePool := (.node gPool5p65_pool65_part_0228
    gPool5p65_pool65_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0231 : BasePool := (.leaf ⟨((-5255,
    -3590, 1570), (-2710, 1433, -5794), (2830, -5294, -2633)), 1, 6, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0232 : BasePool := (.leaf ⟨((-4105,
    -4438, 2534), (-1190, 3991, 5062), (-4970, 2710, -3305)), 1, 6, 19, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0233 : BasePool := (.node gPool5p65_pool65_part_0231
    gPool5p65_pool65_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0234 : BasePool := (.node gPool5p65_pool65_part_0230
    gPool5p65_pool65_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0235 : BasePool := (.node gPool5p65_pool65_part_0227
    gPool5p65_pool65_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0236 : BasePool := (.leaf ⟨((4873, 1210, 4214), (4150,
    -3305, -3850), (1414, 5530, -3223)), 2, 2, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0237 : BasePool := (.leaf ⟨((-6377, 1490, -286), (-910,
    -4745, -4430), (-1214, -4270, 4823)), 4, 2, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0238 : BasePool := (.node gPool5p65_pool65_part_0236
    gPool5p65_pool65_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0239 : BasePool := (.leaf ⟨((4073, 4814, 1790), (-4286,
    1927, 4570), (2830, -4010, 4345)), 1, 1, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0240 : BasePool := (.leaf ⟨((-3481, 3242, -4510), (4090,
    -2105, -4670), (-3758, -5294, -905)), 1, 1, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0241 : BasePool := (.node gPool5p65_pool65_part_0239
    gPool5p65_pool65_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0242 : BasePool := (.node gPool5p65_pool65_part_0238
    gPool5p65_pool65_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0243 : BasePool := (.leaf ⟨((2281, -6110, 658), (658,
    -455,
    -6506), (6110, 2330, 455)), 1, 2, 14,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0244 : BasePool := (.leaf ⟨((-4135, 4730, -1870), (-2662,
    41, 5990), (4334, 4538, 1895)), 1, 4, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0245 : BasePool := (.node gPool5p65_pool65_part_0243
    gPool5p65_pool65_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0246 : BasePool := (.leaf ⟨((2087, -5866, -2050), (-6166,
    -1687, -1450), (770, 2390, -6055)), 1, 4, 19,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0247 : BasePool := (.leaf ⟨((-3655, -1570, 5210), (-2690,
    5977, -86), (-4730, -2186, -3977)), 1, 6, 7,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0248 : BasePool := (.node gPool5p65_pool65_part_0246
    gPool5p65_pool65_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0249 : BasePool := (.node gPool5p65_pool65_part_0245
    gPool5p65_pool65_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0250 : BasePool := (.node gPool5p65_pool65_part_0242
    gPool5p65_pool65_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0251 : BasePool := (.node gPool5p65_pool65_part_0235
    gPool5p65_pool65_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0252 : BasePool := (.node gPool5p65_pool65_part_0220
    gPool5p65_pool65_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0253 : BasePool := (.node gPool5p65_pool65_part_0189
    gPool5p65_pool65_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0254 : BasePool := (.node gPool5p65_pool65_part_0126
    gPool5p65_pool65_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0255 : BasePool := (.leaf ⟨((6455, 530, 1010),
    (-1010, 5353, 3646), (-530, -3746, 5353)), 1, 6, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0256 : BasePool := (.leaf ⟨((-1961, 898, -6190),
    (-3890, -5255, 470), (-4898, 3814, 2105)), 2, 4, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0257 : BasePool := (.node gPool5p65_pool65_part_0255
    gPool5p65_pool65_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0258 : BasePool := (.leaf ⟨((-3095, 5770, -310),
    (3110, 1367, -5606), (-4870, -2794, -3383)), 2, 6, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0259 : BasePool := (.leaf ⟨((-1111, 4702, 4430),
    (-6110, 695, -2270), (-2098, -4514, 4265)), 3, 1, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0260 : BasePool := (.node gPool5p65_pool65_part_0258
    gPool5p65_pool65_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0261 : BasePool := (.node gPool5p65_pool65_part_0257
    gPool5p65_pool65_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0262 : BasePool := (.leaf ⟨((4375,
    2570, 4150), (4774, -3415, -2918), (1018, 4970, -4151)), 3, 2, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0263 : BasePool := (.leaf ⟨((-3481, -2330,
    5042), (1258, 5465, 3394), (-5410, 2770, -2455)), 3, 2, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0264 : BasePool := (.node gPool5p65_pool65_part_0262
    gPool5p65_pool65_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0265 : BasePool := (.leaf ⟨((-601, 6418,
    1190), (350, 1225, -6430), (-6518, -526, -455)), 3, 4, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0266 : BasePool := (.leaf ⟨((679, 1478, -6350),
    (-6230, -1735, -1070), (-1922, 6146, 1225)), 3, 4, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0267 : BasePool := (.node gPool5p65_pool65_part_0265
    gPool5p65_pool65_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0268 : BasePool := (.node gPool5p65_pool65_part_0264
    gPool5p65_pool65_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0269 : BasePool := (.node gPool5p65_pool65_part_0261
    gPool5p65_pool65_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0270 : BasePool := (.leaf ⟨((-3319, -5558, -1030),
    (-2890,
    2695, -5230), (4858, -2194, -3815)), 3, 4, 19, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0271 : BasePool := (.leaf ⟨((3017, 4906, 3130), (5306,
    -3767, 790), (2390, 2170, -5705)), 4, 1, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0272 : BasePool := (.node gPool5p65_pool65_part_0270
    gPool5p65_pool65_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0273 : BasePool := (.leaf ⟨((5465, -1030, 3470), (3526,
    2935, -4682), (-818, 5770, 3001)), 1, 2, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0274 : BasePool := (.leaf ⟨((-1897,
    3590, -5146), (-3430, -5095, -2290), (-5254, 2030, 3353)), 1, 2, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0275 : BasePool := (.node gPool5p65_pool65_part_0273
    gPool5p65_pool65_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0276 : BasePool := (.node gPool5p65_pool65_part_0272
    gPool5p65_pool65_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0277 : BasePool := (.leaf ⟨((-4265, -4870, 1030), (4474,
    -4345, -2018), (2182, -610, 6151)), 3, 2, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0278 : BasePool := (.leaf ⟨((-1625, -5122, -3754), (6050,
    -71, -2522), (1930, -4090, 4745)), 4, 6, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0279 : BasePool := (.node gPool5p65_pool65_part_0277
    gPool5p65_pool65_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0280 : BasePool := (.leaf ⟨((-599, -3682, -5390), (-770,
    -5335, 3730), (-6482, 974, 55)), 3, 1, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0281 : BasePool := (.leaf ⟨((1063, -6466, 170), (-866,
    -313,
    -6490), (6410, 1030, -905)), 4, 1, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0282 : BasePool := (.node gPool5p65_pool65_part_0280
    gPool5p65_pool65_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0283 : BasePool := (.node gPool5p65_pool65_part_0279
    gPool5p65_pool65_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0284 : BasePool := (.node gPool5p65_pool65_part_0276
    gPool5p65_pool65_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0285 : BasePool := (.node gPool5p65_pool65_part_0269
    gPool5p65_pool65_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0286 : BasePool := (.leaf ⟨((775, 2666, -5938), (6070,
    -2455, -310), (-2350, -5462,
    -2759)), 4, 6, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0287 : BasePool := (.leaf ⟨((4345, -4906, -142), (-4730,
    -4135, -1870), (1310, 1342,
    -6281)), 4, 6, 20, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0288 : BasePool := (.node gPool5p65_pool65_part_0286
    gPool5p65_pool65_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0289 : BasePool := (.leaf ⟨((-679, -6490, -622), (1078,
    505,
    -6446), (6430, -770,
    1015)), 1, 2, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0290 : BasePool := (.leaf ⟨((295, 4570, -4690), (-6406,
    1175, 742), (1358, 4550, 4519)), 2,
    2, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0291 : BasePool := (.node gPool5p65_pool65_part_0289
    gPool5p65_pool65_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0292 : BasePool := (.node gPool5p65_pool65_part_0288
    gPool5p65_pool65_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0293 : BasePool := (.leaf ⟨((-5993, -1190, -2374),
    (-2330,
    -455, 6110), (-1274, 6430,
    -7)), 2, 2, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0294 : BasePool := (.leaf ⟨((-5801, 118, 3050), (2890,
    -1895, 5570), (982, 6274, 1625)), 2,
    4, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0295 : BasePool := (.node gPool5p65_pool65_part_0293
    gPool5p65_pool65_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0296 : BasePool := (.leaf ⟨((-313, 866, -6490), (6466,
    1063,
    -170), (1030, -6410, -905)), 1,
    1, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0297 : BasePool := (.leaf ⟨((2935, 1630, -5630), (3998,
    -5161, 590), (-4286, -3698, -3305)), 1, 1,
    14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0298 : BasePool := (.node gPool5p65_pool65_part_0296
    gPool5p65_pool65_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0299 : BasePool := (.node gPool5p65_pool65_part_0295
    gPool5p65_pool65_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0300 : BasePool := (.node gPool5p65_pool65_part_0292
    gPool5p65_pool65_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0301 : BasePool := (.leaf ⟨((-1895, 2890, -5570), (-118,
    5801, 3050), (6274,
    982, -1625)), 1, 1, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0302 : BasePool := (.leaf ⟨((-5417, -1190, -3494), (2710,
    -5495, -2330), (-2506,
    -3370, 5033)), 1, 3, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0303 : BasePool := (.node gPool5p65_pool65_part_0301
    gPool5p65_pool65_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0304 : BasePool := (.leaf ⟨((-601, 1370, -6382), (5882,
    -2665, -1126),
    (-2830, -5830, -985)), 1, 3, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0305 : BasePool := (.leaf ⟨((-2455, -5410, -2770), (4670,
    233, -4594), (3890,
    -3694, 3767)), 1, 6, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0306 : BasePool := (.node gPool5p65_pool65_part_0304
    gPool5p65_pool65_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0307 : BasePool := (.node gPool5p65_pool65_part_0303
    gPool5p65_pool65_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0308 : BasePool := (.leaf ⟨((2297, -1850, -5854), (-5990,
    695,
    -2570), (1346, 6250, -1447)), 3, 2, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0309 : BasePool := (.leaf ⟨((1687, -5866, -2390), (-6166,
    -2087,
    770), (-1450, 2050, -6055)), 3, 4, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0310 : BasePool := (.node gPool5p65_pool65_part_0308
    gPool5p65_pool65_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0311 : BasePool := (.leaf ⟨((-887, 566, -6470), (-1766,
    6263,
    790), (6250, 1850, -695)), 3, 4, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0312 : BasePool := (.leaf ⟨((-3095, 3110, 4870), (5770,
    1367, 2794),
    (310, 5606, -3383)), 3, 6, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0313 : BasePool := (.node gPool5p65_pool65_part_0311
    gPool5p65_pool65_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0314 : BasePool := (.node gPool5p65_pool65_part_0310
    gPool5p65_pool65_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0315 : BasePool := (.node gPool5p65_pool65_part_0307
    gPool5p65_pool65_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0316 : BasePool := (.node gPool5p65_pool65_part_0300
    gPool5p65_pool65_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0317 : BasePool := (.node gPool5p65_pool65_part_0285
    gPool5p65_pool65_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0318 : BasePool := (.leaf ⟨((4135,
    -1870, 4730), (4334, -1895, -4538), (2662, 5990, 41)), 4, 2, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0319 : BasePool := (.leaf ⟨((5063, 3670,
    1966), (-1030, -1895, 6190), (4034, -5090, -887)), 4, 3, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0320 : BasePool := (.node gPool5p65_pool65_part_0318
    gPool5p65_pool65_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0321 : BasePool := (.leaf ⟨((-5305,
    -2270, -3110), (-3586, 985, 5398), (-1402, 6070, -2039)), 4, 3, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0322 : BasePool := (.leaf ⟨((-121, 3530,
    5522), (1622, -5335, 3446), (6350, 1430, -775)), 1, 2, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0323 : BasePool := (.node gPool5p65_pool65_part_0321
    gPool5p65_pool65_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0324 : BasePool := (.node gPool5p65_pool65_part_0320
    gPool5p65_pool65_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0325 : BasePool := (.leaf ⟨((4007,
    -3626, 3710), (-4774, -743, 4430), (-2030, -5410, -3095)), 3, 4, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0326 : BasePool := (.leaf ⟨((-5993,
    2374, -1190), (1274, -7, -6430), (-2330, -6110, -455)), 1, 4, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0327 : BasePool := (.node gPool5p65_pool65_part_0325
    gPool5p65_pool65_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0328 : BasePool := (.leaf ⟨((1433,
    -4730, -4306), (5350, 3305, -1850), (3506, -3110, 4583)), 3, 2, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0329 : BasePool := (.leaf ⟨((3817, 5294,
    610), (-3806, 2183, 4870), (3730, -3190, 4345)), 3, 4, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0330 : BasePool := (.node gPool5p65_pool65_part_0328
    gPool5p65_pool65_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0331 : BasePool := (.node gPool5p65_pool65_part_0327
    gPool5p65_pool65_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0332 : BasePool := (.node gPool5p65_pool65_part_0324
    gPool5p65_pool65_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0333 : BasePool := (.leaf ⟨((-5321, 2578, 2830), (2350,
    6025, -1070), (-3022, 146, -5815)), 1, 4, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0334 : BasePool := (.leaf ⟨((2695, 2890, 5230), (550,
    5593,
    -3374), (-5950, 1826, 2057)), 1, 6, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0335 : BasePool := (.node gPool5p65_pool65_part_0333
    gPool5p65_pool65_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0336 : BasePool := (.leaf ⟨((-359, 5630, 3338), (2638,
    -2935, 5234), (5990, 1630, -2105)), 4, 2, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0337 : BasePool := (.leaf ⟨((-217,
    -5594, -3410), (6506, 217, -770), (770, -3410, 5545)), 4, 4, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0338 : BasePool := (.node gPool5p65_pool65_part_0336
    gPool5p65_pool65_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0339 : BasePool := (.node gPool5p65_pool65_part_0335
    gPool5p65_pool65_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0340 : BasePool := (.leaf ⟨((1735, -2882, 5626), (4030,
    4999, 1318), (-4870, 3110, 3095)), 1, 6, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0341 : BasePool := (.leaf ⟨((2057,
    1826, -5950), (-3374, 5593, 550), (5230, 2890, 2695)), 1, 1, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0342 : BasePool := (.node gPool5p65_pool65_part_0340
    gPool5p65_pool65_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0343 : BasePool := (.leaf ⟨((425,
    -6350, -1570), (-6158, -919, 2050), (-2206, 1342, -6025)), 3, 1, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0344 : BasePool := (.leaf ⟨((1225, 4138,
    -4934), (-5450, -2009, -3038), (-3430, 4670, 3065)), 1, 6, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0345 : BasePool := (.node gPool5p65_pool65_part_0343
    gPool5p65_pool65_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0346 : BasePool := (.node gPool5p65_pool65_part_0342
    gPool5p65_pool65_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0347 : BasePool := (.node gPool5p65_pool65_part_0339
    gPool5p65_pool65_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0348 : BasePool := (.node gPool5p65_pool65_part_0332
    gPool5p65_pool65_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0349 : BasePool := (.leaf ⟨((-553, 4546, -4690), (-146,
    4697, 4570), (6530, 490, -295)), 3, 1, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0350 : BasePool := (.leaf ⟨((215, 1030, 6470), (4906,
    4265,
    -842), (-4342, 4870, -631)), 3, 2, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0351 : BasePool := (.node gPool5p65_pool65_part_0349
    gPool5p65_pool65_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0352 : BasePool := (.leaf ⟨((-6263, 1234, -1490), (-1934,
    -3863, 4930), (50, 5150, 4055)), 1, 4, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0353 : BasePool := (.leaf ⟨((-6025, 1070, -2350), (-2150,
    1225, 6070), (1430, 6350, -775)), 1, 0, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0354 : BasePool := (.node gPool5p65_pool65_part_0352
    gPool5p65_pool65_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0355 : BasePool := (.node gPool5p65_pool65_part_0351
    gPool5p65_pool65_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0356 : BasePool := (.leaf ⟨((5447, -2854, 2270), (1654,
    -1703, -6110), (3250, 5650, -695)), 1, 1, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0357 : BasePool := (.leaf ⟨((55, -4130, -5090), (-4306,
    3815, -3142), (4942, 3370, -2681)), 1, 3, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0358 : BasePool := (.node gPool5p65_pool65_part_0356
    gPool5p65_pool65_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0359 : BasePool := (.leaf ⟨((-2087, 2050, 5866), (770,
    -6055, 2390), (6166, 1450, 1687)), 1, 3, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0360 : BasePool := (.leaf ⟨((-4105, -3010, 4130), (-3122,
    5671, 1030), (-4046, -1322, -4985)), 1, 4, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0361 : BasePool := (.node gPool5p65_pool65_part_0359
    gPool5p65_pool65_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0362 : BasePool := (.node gPool5p65_pool65_part_0358
    gPool5p65_pool65_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0363 : BasePool := (.node gPool5p65_pool65_part_0355
    gPool5p65_pool65_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0364 : BasePool := (.leaf ⟨((-3655, 5210, -1570), (-4730,
    -3977, -2186), (-2690, -86, 5977)), 1, 5,
    4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0365 : BasePool := (.leaf ⟨((-3353, 5146, -2290), (5254,
    1897, -3430), (-2030, -3590, -5095)), 2, 1, 4,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0366 : BasePool := (.node gPool5p65_pool65_part_0364
    gPool5p65_pool65_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0367 : BasePool := (.leaf ⟨((6377, -1414, 550), (1114,
    5977,
    2450), (-1030, -2290, 6055)), 2, 1, 16,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0368 : BasePool := (.leaf ⟨((-425, 1570, 6350), (5294,
    -3655, 1258), (3842, 5210, -1031)), 2, 3, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0369 : BasePool := (.node gPool5p65_pool65_part_0367
    gPool5p65_pool65_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0370 : BasePool := (.node gPool5p65_pool65_part_0366
    gPool5p65_pool65_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0371 : BasePool := (.leaf ⟨((3865, 3130, -4270), (4502,
    839,
    4690), (2786, -5698, -1655)), 2, 4,
    11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0372 : BasePool := (.leaf ⟨((1049, -6218, 1790), (6470,
    985,
    -370), (82, 1826, 6295)), 3, 1, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0373 : BasePool := (.node gPool5p65_pool65_part_0371
    gPool5p65_pool65_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0374 : BasePool := (.leaf ⟨((-1097, -4954, 4150), (-5654,
    -1303, -3050), (3130, -4090, -4055)), 3, 4, 1,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0375 : BasePool := (.leaf ⟨((1639, 4298, -4670), (4150,
    -4375, -2570), (-4802, -2314, -3815)), 3, 4, 12,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0376 : BasePool := (.node gPool5p65_pool65_part_0374
    gPool5p65_pool65_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0377 : BasePool := (.node gPool5p65_pool65_part_0373
    gPool5p65_pool65_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0378 : BasePool := (.node gPool5p65_pool65_part_0370
    gPool5p65_pool65_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0379 : BasePool := (.node gPool5p65_pool65_part_0363
    gPool5p65_pool65_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0380 : BasePool := (.node gPool5p65_pool65_part_0348
    gPool5p65_pool65_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0381 : BasePool := (.node gPool5p65_pool65_part_0317
    gPool5p65_pool65_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0382 : BasePool := (.leaf ⟨((695, -1850, -6250), (-790,
    -6263, 1766), (-6470, 566, -887)), 3, 5, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0383 : BasePool := (.leaf ⟨((3817, -5294, 610), (3806,
    2183,
    -4870), (3730, 3190, 4345)), 1, 1, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0384 : BasePool := (.node gPool5p65_pool65_part_0382
    gPool5p65_pool65_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0385 : BasePool := (.leaf ⟨((-1433, -4730, 4306), (5350,
    -3305, -1850), (3506, 3110, 4583)), 1, 2, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0386 : BasePool := (.leaf ⟨((-4375, -4150, 2570), (-4298,
    1639, -4670), (2314, -4802, -3815)), 1, 4, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0387 : BasePool := (.node gPool5p65_pool65_part_0385
    gPool5p65_pool65_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0388 : BasePool := (.node gPool5p65_pool65_part_0384
    gPool5p65_pool65_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0389 : BasePool := (.leaf ⟨((3815, -2570,
    4670), (2314, -4375, -4298), (4802, 4150, -1639)), 3, 2, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0390 : BasePool := (.leaf ⟨((-2585, 3730, -4730),
    (2078, -4279, -4510), (-5654, -3278, 505)), 1, 4, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0391 : BasePool := (.node gPool5p65_pool65_part_0389
    gPool5p65_pool65_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0392 : BasePool := (.leaf ⟨((-3655, 4562, 2966),
    (-2690, 1591, -5762), (-4730, -4430, 985)), 1, 5, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0393 : BasePool := (.leaf ⟨((1513, 6266, -1190),
    (1366, -1513, -6230), (-6230, 1190, -1655)), 3, 4, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0394 : BasePool := (.node gPool5p65_pool65_part_0392
    gPool5p65_pool65_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0395 : BasePool := (.node gPool5p65_pool65_part_0391
    gPool5p65_pool65_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0396 : BasePool := (.node gPool5p65_pool65_part_0388
    gPool5p65_pool65_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0397 : BasePool := (.leaf ⟨((-2473, -5986, 1010), (-5714,
    1927, -2570), (2050, -1850, -5945)), 1, 4, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0398 : BasePool := (.leaf ⟨((3815, -5230, 1030), (-5278,
    -3529, 1630), (-746, -1778, -6265)), 2, 1, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0399 : BasePool := (.node gPool5p65_pool65_part_0397
    gPool5p65_pool65_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0400 : BasePool := (.leaf ⟨((-217, 5594, -3410), (-6506,
    217, 770), (770, 3410, 5545)), 2, 1, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0401 : BasePool := (.leaf ⟨((-359, -5630, 3338), (-2638,
    -2935, -5234), (5990, -1630, -2105)), 2, 2, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0402 : BasePool := (.node gPool5p65_pool65_part_0400
    gPool5p65_pool65_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0403 : BasePool := (.node gPool5p65_pool65_part_0399
    gPool5p65_pool65_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0404 : BasePool := (.leaf ⟨((2087, -3934, -4810), (2834,
    -3913, 4430), (-5530, -3490, 455)), 1, 1, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0405 : BasePool := (.leaf ⟨((-1433, -5294, -3590), (5794,
    -2633, 1570), (-2710, -2830, 5255)), 1, 1, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0406 : BasePool := (.node gPool5p65_pool65_part_0404
    gPool5p65_pool65_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0407 : BasePool := (.leaf ⟨((-6281, -1310, 1342), (142,
    4345, 4906), (-1870, 4730, -4135)), 1, 2, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0408 : BasePool := (.leaf ⟨((1415, 2030, -6070), (-5678,
    -2471, -2150), (-2954, 5722, 1225)), 1, 4, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0409 : BasePool := (.node gPool5p65_pool65_part_0407
    gPool5p65_pool65_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0410 : BasePool := (.node gPool5p65_pool65_part_0406
    gPool5p65_pool65_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0411 : BasePool := (.node gPool5p65_pool65_part_0403
    gPool5p65_pool65_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0412 : BasePool := (.node gPool5p65_pool65_part_0396
    gPool5p65_pool65_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0413 : BasePool := (.leaf ⟨((-2345, -4274, -4382), (370,
    4585, -4670), (6110, -1918,
    -1399)), 1, 5, 20, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0414 : BasePool := (.leaf ⟨((1895, 1430, 6110), (-1430,
    6313, -1034), (-6110, -1034,
    2137)), 1, 6, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0415 : BasePool := (.node gPool5p65_pool65_part_0413
    gPool5p65_pool65_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0416 : BasePool := (.leaf ⟨((-6055, -550, 2450), (-1910,
    -3143, -5426), (1630,
    -5726, 2743)), 1, 6, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0417 : BasePool := (.leaf ⟨((2855, -2770, 5210), (4030,
    5143, 526), (-4310, 2974,
    3943)), 1, 6, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0418 : BasePool := (.node gPool5p65_pool65_part_0416
    gPool5p65_pool65_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0419 : BasePool := (.node gPool5p65_pool65_part_0415
    gPool5p65_pool65_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0420 : BasePool := (.leaf ⟨((4055, 50, 5150), (1490,
    6263,
    -1234), (-4930,
    1934, 3863)), 1, 6, 19, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0421 : BasePool := (.leaf ⟨((-2935, -5630, -1630),
    (-2638,
    -359, 5990), (-5234, 3338,
    -2105)), 3, 1, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0422 : BasePool := (.node gPool5p65_pool65_part_0420
    gPool5p65_pool65_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0423 : BasePool := (.leaf ⟨((5959, -2710, -338), (-2662,
    -5945, 734), (-610,
    -530, -6505)), 3, 2, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0424 : BasePool := (.leaf ⟨((-839, -4690, -4502), (-5698,
    -1655, 2786), (-3130,
    4270, -3865)), 3, 2, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0425 : BasePool := (.node gPool5p65_pool65_part_0423
    gPool5p65_pool65_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0426 : BasePool := (.node gPool5p65_pool65_part_0422
    gPool5p65_pool65_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0427 : BasePool := (.node gPool5p65_pool65_part_0419
    gPool5p65_pool65_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0428 : BasePool := (.leaf ⟨((2935, 1454, -5678), (-3170,
    5735, -170), (4930, 2822, 3271)), 3, 5, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0429 : BasePool := (.leaf ⟨((-985, -2966, 5762), (4730,
    3655,
    2690), (-4430, 4562, 1591)), 3, 5, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0430 : BasePool := (.node gPool5p65_pool65_part_0428
    gPool5p65_pool65_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0431 : BasePool := (.leaf ⟨((4535, 3418, -3274), (-170,
    4649,
    4618), (4730, -3110, 3305)), 3, 6, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0432 : BasePool := (.leaf ⟨((775, 5522, 3446), (-6350,
    -121,
    1622),
    (1430, -3530, 5335)), 4, 5, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0433 : BasePool := (.node gPool5p65_pool65_part_0431
    gPool5p65_pool65_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0434 : BasePool := (.node gPool5p65_pool65_part_0430
    gPool5p65_pool65_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0435 : BasePool := (.leaf ⟨((1175, -926, 6382), (-5570,
    -3415, 530), (3250, -5518, -1399)), 4, 5, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0436 : BasePool := (.leaf ⟨((-55, -5090, -4130), (2750,
    -3767,
    4606), (-5950, -1694, 2167)), 4, 6, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0437 : BasePool := (.node gPool5p65_pool65_part_0435
    gPool5p65_pool65_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0438 : BasePool := (.leaf ⟨((-5815, -1070, -2830), (2942,
    -569, -5830), (706, -6442, 985)), 3, 1, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0439 : BasePool := (.leaf ⟨((-5255, -502, -3886), (2710,
    -5161,
    -2998), (-2830, -4010, 4345)), 4, 5, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0440 : BasePool := (.node gPool5p65_pool65_part_0438
    gPool5p65_pool65_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0441 : BasePool := (.node gPool5p65_pool65_part_0437
    gPool5p65_pool65_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0442 : BasePool := (.node gPool5p65_pool65_part_0434
    gPool5p65_pool65_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0443 : BasePool := (.node gPool5p65_pool65_part_0427
    gPool5p65_pool65_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0444 : BasePool := (.node gPool5p65_pool65_part_0412
    gPool5p65_pool65_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0445 : BasePool := (.leaf ⟨((1511, -3050, -5602), (-6298,
    -1625, -814), (-1010, 5570, -3305)), 3, 2, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0446 : BasePool := (.leaf ⟨((4515, 2880, -3780), (-1008,
    -4515, -4644), (-4644, 3780, -2667)), 0, 2, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0447 : BasePool := (.node gPool5p65_pool65_part_0445
    gPool5p65_pool65_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0448 : BasePool := (.leaf ⟨((-3113, 2434, 5230), (-4766,
    2263, -3890), (-3250, -5650, 695)), 1, 4, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0449 : BasePool := (.leaf ⟨((4105, -2534, 4438), (4970,
    3305, -2710), (-1190, 5062, 3991)), 1, 5, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0450 : BasePool := (.node gPool5p65_pool65_part_0448
    gPool5p65_pool65_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0451 : BasePool := (.node gPool5p65_pool65_part_0447
    gPool5p65_pool65_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0452 : BasePool := (.leaf ⟨((5095, 226, -4118), (530,
    6455,
    1010), (4090, -1118, 4999)), 1, 6, 17,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0453 : BasePool := (.leaf ⟨((-1225, -1070, 6350), (6146,
    1735, 1478), (-1922, 6230, 679)), 3, 2, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0454 : BasePool := (.node gPool5p65_pool65_part_0452
    gPool5p65_pool65_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0455 : BasePool := (.leaf ⟨((-3305, 2534, 5062), (4970,
    4105, 1190), (-2710, 4438, -3991)), 3, 5, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0456 : BasePool := (.leaf ⟨((-5305, 2270, 3110), (3586,
    985,
    5398), (1402, 6070, -2039)), 1, 2, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0457 : BasePool := (.node gPool5p65_pool65_part_0455
    gPool5p65_pool65_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0458 : BasePool := (.node gPool5p65_pool65_part_0454
    gPool5p65_pool65_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0459 : BasePool := (.node gPool5p65_pool65_part_0451
    gPool5p65_pool65_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0460 : BasePool := (.leaf ⟨((743, -3626, -5410), (-4774,
    -4007, 2030), (-4430, 3710,
    -3095)), 3, 1, 19, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0461 : BasePool := (.leaf ⟨((-6055, 1630, 1910), (-1214,
    -6265, 1498), (2198, 1030,
    6089)), 3, 2, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0462 : BasePool := (.node gPool5p65_pool65_part_0460
    gPool5p65_pool65_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0463 : BasePool := (.leaf ⟨((3481, 4510, -3242), (3758,
    905,
    5294), (4090, -4670,
    -2105)), 1, 2, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0464 : BasePool := (.leaf ⟨((-4535, 3418, 3274), (-170,
    -4649, 4618), (4730, 3110,
    3305)), 1, 5, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0465 : BasePool := (.node gPool5p65_pool65_part_0463
    gPool5p65_pool65_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0466 : BasePool := (.node gPool5p65_pool65_part_0462
    gPool5p65_pool65_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0467 : BasePool := (.leaf ⟨((295, -1010, -6470), (-4930,
    -4297, 446),
    (-4310, 4846, -953)), 1, 6, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0468 : BasePool := (.leaf ⟨((-2345, 2458, 5606), (5110,
    -2519, 3242), (3370,
    5530, -1015)), 2, 6, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0469 : BasePool := (.node gPool5p65_pool65_part_0467
    gPool5p65_pool65_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0470 : BasePool := (.leaf ⟨((1175, 926, 6382), (5570,
    -3415,
    -530), (3250,
    5518, -1399)), 2, 6, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0471 : BasePool := (.leaf ⟨((-5321, -2350, 3022), (-2578,
    6025, 146), (-2830,
    -1070, -5815)), 3, 2, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0472 : BasePool := (.node gPool5p65_pool65_part_0470
    gPool5p65_pool65_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0473 : BasePool := (.node gPool5p65_pool65_part_0469
    gPool5p65_pool65_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0474 : BasePool := (.node gPool5p65_pool65_part_0466
    gPool5p65_pool65_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0475 : BasePool := (.node gPool5p65_pool65_part_0459
    gPool5p65_pool65_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0476 : BasePool := (.leaf ⟨((-6281, 1310, 1342),
    (-142, 4345, -4906), (-1870, -4730, -4135)), 3, 2, 20, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0477 : BasePool := (.leaf ⟨((-1437, 5616, -3060),
    (4320, 3165, 3780), (4716, -1188, -4395)), 0, 4, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0478 : BasePool := (.node gPool5p65_pool65_part_0476
    gPool5p65_pool65_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0479 : BasePool := (.leaf ⟨((-1063, -1666,
    -6250), (-6034, 2537, 350), (2330, 5810, -1945)), 1, 4, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0480 : BasePool := (.leaf ⟨((3865, -4502, -2786),
    (-3130, 839, -5698), (4270, 4690, -1655)), 1, 5, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0481 : BasePool := (.node gPool5p65_pool65_part_0479
    gPool5p65_pool65_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0482 : BasePool := (.node gPool5p65_pool65_part_0478
    gPool5p65_pool65_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0483 : BasePool := (.leaf ⟨((-6295,
    -1370, -1210), (1510, -6343, -674), (-1030, -926, 6407)), 3, 5, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0484 : BasePool := (.leaf ⟨((6439, 1010,
    -698), (-1202, 5945, -2486), (250, 2570, 6025)), 3, 2, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0485 : BasePool := (.node gPool5p65_pool65_part_0483
    gPool5p65_pool65_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0486 : BasePool := (.leaf ⟨((6265, -470,
    1870), (-154, 6215, 2078), (-1922, -2030, 5929)), 1, 2, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0487 : BasePool := (.leaf ⟨((5959, 338, 2710),
    (-610, 6505, 530), (-2662, -734, 5945)), 3, 4, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0488 : BasePool := (.node gPool5p65_pool65_part_0486
    gPool5p65_pool65_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0489 : BasePool := (.node gPool5p65_pool65_part_0485
    gPool5p65_pool65_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0490 : BasePool := (.node gPool5p65_pool65_part_0482
    gPool5p65_pool65_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0491 : BasePool := (.leaf ⟨((1895,
    6110, 1430), (-6110, 2137, -1034), (-1430, -1034, 6313)), 1, 5, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0492 : BasePool := (.leaf ⟨((-4375, -1018,
    -4774), (4150, -4151, -2918), (-2570, -4970, 3415)), 1, 5, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0493 : BasePool := (.node gPool5p65_pool65_part_0491
    gPool5p65_pool65_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0494 : BasePool := (.leaf ⟨((5255,
    -502, 3886), (2710, 5161, -2998), (-2830, 4010, 4345)), 2, 6, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0495 : BasePool := (.leaf ⟨((-405, 5124,
    -4068), (-4860, 2493, 3624), (4380, 3240, 3645)), 0, 5, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0496 : BasePool := (.node gPool5p65_pool65_part_0494
    gPool5p65_pool65_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0497 : BasePool := (.node gPool5p65_pool65_part_0493
    gPool5p65_pool65_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0498 : BasePool := (.leaf ⟨((-1175, 4570, -4550), (6406,
    295, -1358), (-742, -4690, -4519)), 1, 3, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0499 : BasePool := (.leaf ⟨((505, 1078, -6446), (-6490,
    -679, -622), (-770, 6430, 1015)), 1, 5, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0500 : BasePool := (.node gPool5p65_pool65_part_0498
    gPool5p65_pool65_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0501 : BasePool := (.leaf ⟨((-5495, -1190, 3370), (2710,
    -5417, 2506), (2330, 3494, 5033)), 1, 6, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0502 : BasePool := (.leaf ⟨((-3319, -4858, 2890), (-1030,
    3815, 5230), (-5558, 2194, -2695)), 2, 4, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0503 : BasePool := (.node gPool5p65_pool65_part_0501
    gPool5p65_pool65_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0504 : BasePool := (.node gPool5p65_pool65_part_0500
    gPool5p65_pool65_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0505 : BasePool := (.node gPool5p65_pool65_part_0497
    gPool5p65_pool65_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0506 : BasePool := (.node gPool5p65_pool65_part_0490
    gPool5p65_pool65_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0507 : BasePool := (.node gPool5p65_pool65_part_0475
    gPool5p65_pool65_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0508 : BasePool := (.node gPool5p65_pool65_part_0444
    gPool5p65_pool65_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0509 : BasePool := (.node gPool5p65_pool65_part_0381
    gPool5p65_pool65_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p65_pool65_part_0510 : BasePool := (.node gPool5p65_pool65_part_0254
    gPool5p65_pool65_part_0509)

/-- Generated certificate root. -/
noncomputable def pool65 : BasePool := gPool5p65_pool65_part_0510

theorem pool65_ok : poolValid 19 23 dirs19 dirs23 pool65 = true := by
  decide +kernel

end Sun273568.Quad.Geo5
