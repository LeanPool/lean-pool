/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable5

/-! # Quad Geo Pool5p57 -/

@[expose] public section

namespace Sun273568.Quad.Geo5
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool57` for the quad geo pool5p57 case. -/
noncomputable abbrev gPool5p57_pool57_part_0000 : BasePool := (.leaf ⟨((1895, 6266, -338), (-1430,
    775, 6350), (6110, -1762, 1591)), 2, 6, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0001 : BasePool := (.leaf ⟨((5161, 1370, 3802), (-3302,
    4985,
    2686), (-2330, -4030, 4615)), 3, 3, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0002 : BasePool := (.node gPool5p57_pool57_part_0000
    gPool5p57_pool57_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0003 : BasePool := (.leaf ⟨((3943, -3410, 3974), (1070,
    -4345, -4790), (5126, 3530, -2057)), 2, 2, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0004 : BasePool := (.leaf ⟨((-5305, -3850, -50), (1030,
    -1337,
    -6334), (3710, -5134, 1687)), 2, 6, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0005 : BasePool := (.node gPool5p57_pool57_part_0003
    gPool5p57_pool57_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0006 : BasePool := (.node gPool5p57_pool57_part_0002
    gPool5p57_pool57_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0007 : BasePool := (.leaf ⟨((6215, 2030, -470),
    (-434, -185, -6538), (-2038, 6230, -41)), 2, 3, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0008 : BasePool := (.leaf ⟨((3575, -58, 5494), (3050,
    -5431, -2042), (4570, 3670, -2935)), 2, 6, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0009 : BasePool := (.node gPool5p57_pool57_part_0007
    gPool5p57_pool57_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0010 : BasePool := (.leaf ⟨((295, -4690, 4570),
    (-6530, -553, -146), (490, -4546, -4697)), 3, 6, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0011 : BasePool := (.leaf ⟨((5405, -3220, 1840), (2668,
    5635, 2024), (-2576, -920, 5957)), 2, 2, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0012 : BasePool := (.node gPool5p57_pool57_part_0010
    gPool5p57_pool57_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0013 : BasePool := (.node gPool5p57_pool57_part_0009
    gPool5p57_pool57_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0014 : BasePool := (.node gPool5p57_pool57_part_0006
    gPool5p57_pool57_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0015 : BasePool := (.leaf ⟨((1945, 5210,
    3470), (-5810, 2855, -1030), (-2330, -2770, 5465)), 4, 0, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0016 : BasePool := (.leaf ⟨((1899, -5868, 2220),
    (-2868, 1251, 5760), (-5580, -2640, -2205)), 0, 1, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0017 : BasePool := (.node gPool5p57_pool57_part_0015
    gPool5p57_pool57_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0018 : BasePool := (.leaf ⟨((2667, -4644,
    -3780), (-3780, -4515, 2880), (-4644, 1008, -4515)), 0, 1, 20, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0019 : BasePool := (.leaf ⟨((2085, 4536,
    4248), (-1080, 4677, -4464), (-6120, 720, 2235)), 0, 5, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0020 : BasePool := (.node gPool5p57_pool57_part_0018
    gPool5p57_pool57_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0021 : BasePool := (.node gPool5p57_pool57_part_0017
    gPool5p57_pool57_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0022 : BasePool := (.leaf ⟨((-405,
    -2844, -5892), (5340, 3267, -1944), (3780, -4920, 2115)), 0, 5, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0023 : BasePool := (.leaf ⟨((3625, 4930,
    2350), (-4250, 775, 4930), (3430, -4250, 3625)), 1, 0, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0024 : BasePool := (.node gPool5p57_pool57_part_0022
    gPool5p57_pool57_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0025 : BasePool := (.leaf ⟨((505, 6490,
    770), (4510, -905, 4670), (4730, 170, -4535)), 2, 0, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0026 : BasePool := (.leaf ⟨((-5085, -3780, -1680),
    (-924, -1557, 6300), (-4032, 5124, 675)), 0, 1, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0027 : BasePool := (.node gPool5p57_pool57_part_0025
    gPool5p57_pool57_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0028 : BasePool := (.node gPool5p57_pool57_part_0024
    gPool5p57_pool57_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0029 : BasePool := (.node gPool5p57_pool57_part_0021
    gPool5p57_pool57_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0030 : BasePool := (.node gPool5p57_pool57_part_0014
    gPool5p57_pool57_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0031 : BasePool := (.leaf ⟨((-5379, 2520, -2772), (2520,
    -1155, -5940), (-2772, -5940, -21)), 0, 2, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0032 : BasePool := (.leaf ⟨((-5595, 1944, -2808), (-3240,
    -1317, 5544), (1080, 6120, 2085)), 0, 5, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0033 : BasePool := (.node gPool5p57_pool57_part_0031
    gPool5p57_pool57_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0034 : BasePool := (.leaf ⟨((905, -6490, -170), (4510,
    505,
    4730), (-4670, -770, 4535)), 2, 0, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0035 : BasePool := (.leaf ⟨((6167, -2194, 350), (-1394,
    -3017, 5650), (-1730, -5390, -3305)), 1, 1, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0036 : BasePool := (.node gPool5p57_pool57_part_0034
    gPool5p57_pool57_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0037 : BasePool := (.node gPool5p57_pool57_part_0033
    gPool5p57_pool57_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0038 : BasePool := (.leaf ⟨((1511, -5602, 3050), (1010,
    3305, 5570), (-6298, -814, 1625)), 1, 1, 5,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0039 : BasePool := (.leaf ⟨((3479, 5522, -610), (4690,
    -3305, -3170), (-2978, 1246, -5705)), 1, 1, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0040 : BasePool := (.node gPool5p57_pool57_part_0038
    gPool5p57_pool57_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0041 : BasePool := (.leaf ⟨((-4249, -3682, -3370),
    (-1730,
    -3065, 5530), (-4682, 4474, 1015)), 1, 1, 6,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0042 : BasePool := (.leaf ⟨((-6377, 1114, 1030), (1414,
    5977, 2290), (-550, 2450, -6055)), 1, 1, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0043 : BasePool := (.node gPool5p57_pool57_part_0041
    gPool5p57_pool57_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0044 : BasePool := (.node gPool5p57_pool57_part_0040
    gPool5p57_pool57_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0045 : BasePool := (.node gPool5p57_pool57_part_0037
    gPool5p57_pool57_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0046 : BasePool := (.leaf ⟨((-1625, -4550, -4430), (-902,
    -4361, 4810), (-6286, 1802, 455)),
    1, 1, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0047 : BasePool := (.leaf ⟨((679, -1478, -6350), (6230,
    -1735, 1070), (-1922, -6146, 1225)), 1, 1,
    10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0048 : BasePool := (.node gPool5p57_pool57_part_0046
    gPool5p57_pool57_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0049 : BasePool := (.leaf ⟨((-919, 6158, -2050), (6350,
    425,
    -1570), (-1342, -2206, -6025)), 1,
    1, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0050 : BasePool := (.leaf ⟨((-3319, 5558, -1030), (2890,
    2695, 5230), (4858, 2194, -3815)), 1, 1, 14,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0051 : BasePool := (.node gPool5p57_pool57_part_0049
    gPool5p57_pool57_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0052 : BasePool := (.node gPool5p57_pool57_part_0048
    gPool5p57_pool57_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0053 : BasePool := (.leaf ⟨((-1465, -3670, -5230), (-838,
    -5209, 3890), (-6334, 1538, 695)),
    1, 1, 19, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0054 : BasePool := (.leaf ⟨((601, -5882, 2830), (1370,
    -2665, -5830), (6382, 1126, 985)), 1, 1,
    20, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0055 : BasePool := (.node gPool5p57_pool57_part_0053
    gPool5p57_pool57_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0056 : BasePool := (.leaf ⟨((1511, 4310, -4702), (2998,
    -4745, -3386), (-5630, -1370, -3065)), 1,
    2, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0057 : BasePool := (.leaf ⟨((1367, 3110, 5606), (5770,
    -3095, 310), (2794, 4870, -3383)), 1, 2, 6,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0058 : BasePool := (.node gPool5p57_pool57_part_0056
    gPool5p57_pool57_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0059 : BasePool := (.node gPool5p57_pool57_part_0055
    gPool5p57_pool57_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0060 : BasePool := (.node gPool5p57_pool57_part_0052
    gPool5p57_pool57_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0061 : BasePool := (.node gPool5p57_pool57_part_0045
    gPool5p57_pool57_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0062 : BasePool := (.node gPool5p57_pool57_part_0030
    gPool5p57_pool57_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0063 : BasePool := (.leaf ⟨((4375, -2570, 4150), (-4774,
    -3415,
    2918), (1018, -4970, -4151)), 1, 2, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0064 : BasePool := (.leaf ⟨((679, -6350, -1478), (1922,
    -1225, 6146),
    (-6230, -1070, 1735)), 1, 2, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0065 : BasePool := (.node gPool5p57_pool57_part_0063
    gPool5p57_pool57_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0066 : BasePool := (.leaf ⟨((6377, -550, -1414), (-1030,
    -6055,
    -2290), (-1114, 2450, -5977)), 1, 2, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0067 : BasePool := (.leaf ⟨((1001, 6350, -1282), (3682,
    -1625,
    -5174), (-5330, 70, -3815)), 1, 2, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0068 : BasePool := (.node gPool5p57_pool57_part_0066
    gPool5p57_pool57_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0069 : BasePool := (.node gPool5p57_pool57_part_0065
    gPool5p57_pool57_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0070 : BasePool := (.leaf ⟨((-1303, 3050, 5654),
    (4090, -4055, 3130), (4954, 4150, -1097)), 1, 3, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0071 : BasePool := (.leaf ⟨((-1639, 5990, -2098),
    (-1402, -2455, -5914), (-6190, -1030, 1895)), 1, 3, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0072 : BasePool := (.node gPool5p57_pool57_part_0070
    gPool5p57_pool57_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0073 : BasePool := (.leaf ⟨((4103, -5110,
    146), (5110, 4105, 70), (-146, 70, 6553)), 1, 3, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0074 : BasePool := (.leaf ⟨((4153, -3890, -3254),
    (-3410, -5255, 1930), (-3754, 470, -5353)), 1, 3, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0075 : BasePool := (.node gPool5p57_pool57_part_0073
    gPool5p57_pool57_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0076 : BasePool := (.node gPool5p57_pool57_part_0072
    gPool5p57_pool57_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0077 : BasePool := (.node gPool5p57_pool57_part_0069
    gPool5p57_pool57_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0078 : BasePool := (.leaf ⟨((-2407, -6070, -574), (5110,
    -2345, 3370), (-3326, 790, 5593)), 1, 3, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0079 : BasePool := (.leaf ⟨((-1175, 3250, 5570), (-898,
    -5689, 3130), (6386, -202, 1465)), 2, 1, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0080 : BasePool := (.node gPool5p57_pool57_part_0078
    gPool5p57_pool57_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0081 : BasePool := (.leaf ⟨((-6103, 446, 2350), (754,
    -5753,
    3050), (2270, 3110, 5305)), 2, 1, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0082 : BasePool := (.leaf ⟨((-775,
    4250, 4930), (-442, 4919, -4310), (-6494, -842, -295)), 2, 1, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0083 : BasePool := (.node gPool5p57_pool57_part_0081
    gPool5p57_pool57_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0084 : BasePool := (.node gPool5p57_pool57_part_0080
    gPool5p57_pool57_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0085 : BasePool := (.leaf ⟨((3383, -310, -5606), (-4870,
    3095, -3110), (2794, 5770, 1367)), 2, 2, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0086 : BasePool := (.leaf ⟨((-953, -6470, 446), (-4310,
    295,
    -4930), (4846, -1010, -4297)), 2, 2, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0087 : BasePool := (.node gPool5p57_pool57_part_0085
    gPool5p57_pool57_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0088 : BasePool := (.leaf ⟨((2537, 5810, 1666), (-350,
    1945,
    -6250), (-6034, 2330, 1063)), 2, 2, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0089 : BasePool := (.leaf ⟨((-4375, -4546, -1778),
    (-4430,
    2695, 4010), (-2050, 3878, -4871)), 2, 5, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0090 : BasePool := (.node gPool5p57_pool57_part_0088
    gPool5p57_pool57_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0091 : BasePool := (.node gPool5p57_pool57_part_0087
    gPool5p57_pool57_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0092 : BasePool := (.node gPool5p57_pool57_part_0084
    gPool5p57_pool57_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0093 : BasePool := (.node gPool5p57_pool57_part_0077
    gPool5p57_pool57_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0094 : BasePool := (.leaf ⟨((-1945, 5210, -3470), (-5350,
    503, 3754), (3250, 3946, 4103)),
    2, 5, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0095 : BasePool := (.leaf ⟨((-2345, 3010, 5330), (370,
    5767,
    -3094), (-6110, -806, -2233)), 2, 5,
    7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0096 : BasePool := (.node gPool5p57_pool57_part_0094
    gPool5p57_pool57_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0097 : BasePool := (.leaf ⟨((3305, 5654, -278), (3670,
    -1895, 5090), (4310, -2722, -4121)), 2, 5,
    14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0098 : BasePool := (.leaf ⟨((2855, 5342, 2506), (5810,
    -3031, -158), (1030, 2290, -6055)), 2, 5, 16,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0099 : BasePool := (.node gPool5p57_pool57_part_0097
    gPool5p57_pool57_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0100 : BasePool := (.node gPool5p57_pool57_part_0096
    gPool5p57_pool57_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0101 : BasePool := (.leaf ⟨((-4471, -4178, -2350),
    (-2270,
    -985, 6070), (-4222, 4954,
    -775)), 3, 1, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0102 : BasePool := (.leaf ⟨((-313, -6134, -2290), (2134,
    -2263, 5770), (-6190, -470, 2105)),
    3, 1, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0103 : BasePool := (.node gPool5p57_pool57_part_0101
    gPool5p57_pool57_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0104 : BasePool := (.leaf ⟨((4039, 2402, 4570), (4130,
    -4985, -1030), (3098, 3514, -4585)),
    3, 1, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0105 : BasePool := (.leaf ⟨((41, 2038, 6230), (470,
    -6215,
    2030), (6538, 434, -185)), 3, 1, 14,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0106 : BasePool := (.node gPool5p57_pool57_part_0104
    gPool5p57_pool57_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0107 : BasePool := (.node gPool5p57_pool57_part_0103
    gPool5p57_pool57_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0108 : BasePool := (.node gPool5p57_pool57_part_0100
    gPool5p57_pool57_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0109 : BasePool := (.leaf ⟨((-2087, -5866, 2050), (-6166,
    1687, -1450), (770, -2390,
    -6055)), 3, 1, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0110 : BasePool := (.leaf ⟨((4135, 4730, 1870), (2662,
    41,
    -5990), (-4334, 4538, -1895)),
    3, 1, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0111 : BasePool := (.node gPool5p57_pool57_part_0109
    gPool5p57_pool57_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0112 : BasePool := (.leaf ⟨((-4585, 4570, -1030), (3098,
    4039, 4130), (3514, 2402, -4985)),
    3, 1, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0113 : BasePool := (.leaf ⟨((-4073, 4286, 2830), (4814,
    1927, 4010), (1790, 4570, -4345)), 3, 1,
    16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0114 : BasePool := (.node gPool5p57_pool57_part_0112
    gPool5p57_pool57_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0115 : BasePool := (.node gPool5p57_pool57_part_0111
    gPool5p57_pool57_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0116 : BasePool := (.leaf ⟨((4105, -3010, -4130), (-3122,
    -5671, 1030), (-4046, 1322,
    -4985)), 3, 1, 19, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0117 : BasePool := (.leaf ⟨((-377, 5714, 3190), (6386,
    -377,
    1430), (1430, 3190, -5545)),
    3, 1, 19, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0118 : BasePool := (.node gPool5p57_pool57_part_0116
    gPool5p57_pool57_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0119 : BasePool := (.leaf ⟨((2039, -3110, -5398), (1402,
    -5305, 3586), (-6070, -2270,
    -985)), 3, 2, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0120 : BasePool := (.leaf ⟨((2183, 5650, -2506), (-3170,
    3305, 4690), (5306, -350, 3833)),
    3, 2, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0121 : BasePool := (.node gPool5p57_pool57_part_0119
    gPool5p57_pool57_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0122 : BasePool := (.node gPool5p57_pool57_part_0118
    gPool5p57_pool57_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0123 : BasePool := (.node gPool5p57_pool57_part_0115
    gPool5p57_pool57_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0124 : BasePool := (.node gPool5p57_pool57_part_0108
    gPool5p57_pool57_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0125 : BasePool := (.node gPool5p57_pool57_part_0093
    gPool5p57_pool57_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0126 : BasePool := (.node gPool5p57_pool57_part_0062
    gPool5p57_pool57_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0127 : BasePool := (.leaf ⟨((-4039, 4270, -2902),
    (5102, 3865, -1414), (790, -3130, -5705)), 3, 2, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0128 : BasePool := (.leaf ⟨((2137, 6110, -1034),
    (-6110, 1895, -1430), (-1034, 1430, 6313)), 3, 2, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0129 : BasePool := (.node gPool5p57_pool57_part_0127
    gPool5p57_pool57_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0130 : BasePool := (.leaf ⟨((887, -3050,
    -5734), (-3050, -5305, 2350), (-5734, 2350, -2137)), 3, 2, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0131 : BasePool := (.leaf ⟨((-569, 6050,
    2458), (5042, 1975, -3694), (-4150, 1570, -4825)), 3, 2, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0132 : BasePool := (.node gPool5p57_pool57_part_0130
    gPool5p57_pool57_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0133 : BasePool := (.node gPool5p57_pool57_part_0129
    gPool5p57_pool57_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0134 : BasePool := (.leaf ⟨((215, -6470, -1030), (-3494,
    -985, 5458), (-5542, 370, -3481)), 3, 2, 19, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0135 : BasePool := (.leaf ⟨((-2057, -5230, -3374), (5950,
    -2695, 550), (-1826, -2890, 5593)), 3, 3, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0136 : BasePool := (.node gPool5p57_pool57_part_0134
    gPool5p57_pool57_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0137 : BasePool := (.leaf ⟨((1993, -1450, -6074), (-2710,
    -5945, 530), (-5626, 2350, -2407)), 3, 3, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0138 : BasePool := (.leaf ⟨((-3529, 4030, -3778), (3922,
    4985, 1654), (3890, -1370, -5095)), 3, 3, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0139 : BasePool := (.node gPool5p57_pool57_part_0137
    gPool5p57_pool57_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0140 : BasePool := (.node gPool5p57_pool57_part_0136
    gPool5p57_pool57_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0141 : BasePool := (.node gPool5p57_pool57_part_0133
    gPool5p57_pool57_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0142 : BasePool := (.leaf ⟨((-3655, 1570, 5210), (2690,
    5977, 86), (-4730, 2186, -3977)), 3,
    5, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0143 : BasePool := (.leaf ⟨((4535, -2702, -3886), (-770,
    4889, -4298), (4670, 3430, 3065)), 3, 5, 13,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0144 : BasePool := (.node gPool5p57_pool57_part_0142
    gPool5p57_pool57_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0145 : BasePool := (.leaf ⟨((2759, 5362, -2570), (-4270,
    -185, -4970), (-4138, 3766, 3415)), 4, 1, 1,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0146 : BasePool := (.leaf ⟨((-457, -3326, -5630), (-4226,
    4457, -2290), (4990, 3470, -2455)), 4, 1, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0147 : BasePool := (.node gPool5p57_pool57_part_0145
    gPool5p57_pool57_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0148 : BasePool := (.node gPool5p57_pool57_part_0144
    gPool5p57_pool57_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0149 : BasePool := (.leaf ⟨((-2521, 1822, 5770), (590,
    6295,
    -1730), (-6022, -146, -2585)), 4, 1,
    6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0150 : BasePool := (.leaf ⟨((-1975, 6250, 70), (-3898,
    -1289, 5110), (4886, 1498, 4105)), 4, 1, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0151 : BasePool := (.node gPool5p57_pool57_part_0149
    gPool5p57_pool57_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0152 : BasePool := (.leaf ⟨((5161, -3802, 1370), (2330,
    4615, 4030), (-3302, -2686, 4985)), 4, 1, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0153 : BasePool := (.leaf ⟨((-3529, 3778, 4030), (-3890,
    -5095, 1370), (3922, -1654, 4985)), 4, 1, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0154 : BasePool := (.node gPool5p57_pool57_part_0152
    gPool5p57_pool57_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0155 : BasePool := (.node gPool5p57_pool57_part_0151
    gPool5p57_pool57_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0156 : BasePool := (.node gPool5p57_pool57_part_0148
    gPool5p57_pool57_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0157 : BasePool := (.node gPool5p57_pool57_part_0141
    gPool5p57_pool57_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0158 : BasePool := (.leaf ⟨((-679, -1922, -6230), (-6350,
    -1225, 1070), (-1478, 6146,
    -1735)), 4, 1, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0159 : BasePool := (.leaf ⟨((4535, -770, -4670), (2702,
    -4889, 3430), (-3886, -4298,
    -3065)), 4, 1, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0160 : BasePool := (.node gPool5p57_pool57_part_0158
    gPool5p57_pool57_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0161 : BasePool := (.leaf ⟨((-5641, 1162, 3130), (-70,
    -6185, 2170), (3338, 1834,
    5335)), 4, 1, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0162 : BasePool := (.leaf ⟨((407, 6490, 826), (-6490,
    505,
    -770), (-826, -770, 6457)), 4,
    2, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0163 : BasePool := (.node gPool5p57_pool57_part_0161
    gPool5p57_pool57_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0164 : BasePool := (.node gPool5p57_pool57_part_0160
    gPool5p57_pool57_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0165 : BasePool := (.leaf ⟨((3305, -4730, -3110), (3274,
    4535, -3418), (4618, 170,
    4649)), 4, 2, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0166 : BasePool := (.leaf ⟨((1049, -1790, -6218), (-82,
    6295, -1826), (6470, 370, 985)), 4,
    2, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0167 : BasePool := (.node gPool5p57_pool57_part_0165
    gPool5p57_pool57_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0168 : BasePool := (.leaf ⟨((-455, -5530, -3490), (-2906,
    3305, -4858), (5858, 1210, -2681)),
    4, 2, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0169 : BasePool := (.leaf ⟨((2183, 4870, -3806), (-3190,
    4345, 3730), (5294, 610, 3817)), 4, 2, 11,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0170 : BasePool := (.node gPool5p57_pool57_part_0168
    gPool5p57_pool57_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0171 : BasePool := (.node gPool5p57_pool57_part_0167
    gPool5p57_pool57_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0172 : BasePool := (.node gPool5p57_pool57_part_0164
    gPool5p57_pool57_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0173 : BasePool := (.leaf ⟨((4583, -3110, -3506), (-1850,
    3305, -5350), (4306, 4730,
    1433)), 4, 2, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0174 : BasePool := (.leaf ⟨((-553, 4690, 4546), (-6530,
    -295, -490), (-146, -4570, 4697)),
    4, 2, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0175 : BasePool := (.node gPool5p57_pool57_part_0173
    gPool5p57_pool57_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0176 : BasePool := (.leaf ⟨((2519, -3470, -4958), (-142,
    5335, -3806), (6050, 1570, 1975)),
    4, 2, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0177 : BasePool := (.leaf ⟨((5593, -3370, -574), (-790,
    -2345, 6070), (-3326, -5110, -2407)), 4, 3,
    7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0178 : BasePool := (.node gPool5p57_pool57_part_0176
    gPool5p57_pool57_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0179 : BasePool := (.node gPool5p57_pool57_part_0175
    gPool5p57_pool57_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0180 : BasePool := (.leaf ⟨((4871, -4130, -1478), (-4222,
    -3815, -3254), (1190, 3370,
    -5495)), 4, 3, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0181 : BasePool := (.leaf ⟨((2137, 6110, 1034), (-6110,
    1895, 1430), (1034, -1430, 6313)),
    4, 3, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0182 : BasePool := (.node gPool5p57_pool57_part_0180
    gPool5p57_pool57_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0183 : BasePool := (.leaf ⟨((-1945, -6230, 610), (1414,
    185,
    6398), (-6098, 2030, 1289)),
    4, 3, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0184 : BasePool := (.leaf ⟨((-2953, -4730, -3446),
    (-1510,
    4345, -4670), (5654, -1310, -3047)), 4,
    3, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0185 : BasePool := (.node gPool5p57_pool57_part_0183
    gPool5p57_pool57_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0186 : BasePool := (.node gPool5p57_pool57_part_0182
    gPool5p57_pool57_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0187 : BasePool := (.node gPool5p57_pool57_part_0179
    gPool5p57_pool57_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0188 : BasePool := (.node gPool5p57_pool57_part_0172
    gPool5p57_pool57_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0189 : BasePool := (.node gPool5p57_pool57_part_0157
    gPool5p57_pool57_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0190 : BasePool := (.leaf ⟨((3689, 5410, -302), (-4802,
    3095,
    -3214), (-2510, 2030, 5705)), 4, 3, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0191 : BasePool := (.leaf ⟨((-3929, -4570, -2578), (-422,
    -2935,
    5846), (-5230, 3670, 1465)), 4, 3, 20, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0192 : BasePool := (.node gPool5p57_pool57_part_0190
    gPool5p57_pool57_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0193 : BasePool := (.leaf ⟨((-295, 4930, -4310), (-1010,
    -4297, -4846), (-6470, 446, 953)), 4, 5, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0194 : BasePool := (.leaf ⟨((-1895, -4810, -4030),
    (-4810,
    3817,
    -2294), (4030, 2294, -4633)), 4, 5, 20, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0195 : BasePool := (.node gPool5p57_pool57_part_0193
    gPool5p57_pool57_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0196 : BasePool := (.node gPool5p57_pool57_part_0192
    gPool5p57_pool57_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0197 : BasePool := (.leaf ⟨((-3625, 2534, -4838),
    (-3430, -5575, -350), (-4250, 2338, 4409)), 2, 5, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0198 : BasePool := (.leaf ⟨((-649, 250, 6518), (2582,
    6025, 26), (-5990, 2570, -695)), 3, 2, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0199 : BasePool := (.node gPool5p57_pool57_part_0197
    gPool5p57_pool57_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0200 : BasePool := (.leaf ⟨((3429, 3600, -4272), (1680,
    -5445, -3240), (-5328, 600, -3771)), 0, 3, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0201 : BasePool := (.leaf ⟨((3383, 310, 5606), (4870,
    3095,
    -3110), (-2794, 5770, 1367)), 3, 3, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0202 : BasePool := (.node gPool5p57_pool57_part_0200
    gPool5p57_pool57_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0203 : BasePool := (.node gPool5p57_pool57_part_0199
    gPool5p57_pool57_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0204 : BasePool := (.node gPool5p57_pool57_part_0196
    gPool5p57_pool57_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0205 : BasePool := (.leaf ⟨((-1945, -3470,
    5210), (6046, -2455, 622), (1622, 4990, 3929)), 3, 3, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0206 : BasePool := (.leaf ⟨((-695, -2270, 6110),
    (6470, -985, 370), (790, 6070, 2345)), 2, 0, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0207 : BasePool := (.node gPool5p57_pool57_part_0205
    gPool5p57_pool57_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0208 : BasePool := (.leaf ⟨((-1897, -5146, -3590),
    (5254, -3353, 2030), (-3430, -2290, 5095)), 2, 1, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0209 : BasePool := (.leaf ⟨((649, -6518, -250), (-5990,
    -695, 2570), (-2582, -26, -6025)), 2, 1, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0210 : BasePool := (.node gPool5p57_pool57_part_0208
    gPool5p57_pool57_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0211 : BasePool := (.node gPool5p57_pool57_part_0207
    gPool5p57_pool57_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0212 : BasePool := (.leaf ⟨((-1175, 5570, 3250),
    (-6386, -1465, 202), (898, -3130, 5689)), 3, 2, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0213 : BasePool := (.leaf ⟨((1945, -4030, -4790), (-4226,
    2855, -4118), (4618, 4310, -1751)), 3, 2, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0214 : BasePool := (.node gPool5p57_pool57_part_0212
    gPool5p57_pool57_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0215 : BasePool := (.leaf ⟨((4745, -1370, 4310),
    (-3386, 3065, 4702), (-2998, -5630, 1511)), 3, 2, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0216 : BasePool := (.leaf ⟨((-695, 2270, -6110),
    (-6470, -985, 370), (-790, 6070, 2345)), 3, 0, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0217 : BasePool := (.node gPool5p57_pool57_part_0215
    gPool5p57_pool57_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0218 : BasePool := (.node gPool5p57_pool57_part_0214
    gPool5p57_pool57_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0219 : BasePool := (.node gPool5p57_pool57_part_0211
    gPool5p57_pool57_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0220 : BasePool := (.node gPool5p57_pool57_part_0204
    gPool5p57_pool57_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0221 : BasePool := (.leaf ⟨((505, -6490, -770), (-4510,
    -905, 4670), (-4730, 170, -4535)), 3, 0, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0222 : BasePool := (.leaf ⟨((-405,
    2844, 5892), (-5340, 3267, -1944), (-3780, -4920, 2115)), 0, 5, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0223 : BasePool := (.node gPool5p57_pool57_part_0221
    gPool5p57_pool57_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0224 : BasePool := (.leaf ⟨((3815,
    -1030, -5230), (-746, 6265, -1778), (5278, 1630, 3529)), 1, 2, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0225 : BasePool := (.leaf ⟨((-841, -3010,
    5762), (-5762, -2345, -2066), (3010, -5330, -2345)), 1, 2, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0226 : BasePool := (.node gPool5p57_pool57_part_0224
    gPool5p57_pool57_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0227 : BasePool := (.node gPool5p57_pool57_part_0223
    gPool5p57_pool57_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0228 : BasePool := (.leaf ⟨((-3319, -1030, 5558), (-4858,
    3815, -2194), (-2890, -5230, -2695)), 1, 2, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0229 : BasePool := (.leaf ⟨((1895, 1430, -6110), (-1430,
    6313, 1034), (6110, 1034, 2137)), 2, 5, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0230 : BasePool := (.node gPool5p57_pool57_part_0228
    gPool5p57_pool57_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0231 : BasePool := (.leaf ⟨((-1897, -3590, -5146), (3430,
    -5095, 2290), (-5254, -2030, 3353)), 3, 2, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0232 : BasePool := (.leaf ⟨((1513, 1190, 6266), (-6230,
    1655, 1190), (-1366, -6230, 1513)), 4, 3, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0233 : BasePool := (.node gPool5p57_pool57_part_0231
    gPool5p57_pool57_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0234 : BasePool := (.node gPool5p57_pool57_part_0230
    gPool5p57_pool57_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0235 : BasePool := (.node gPool5p57_pool57_part_0227
    gPool5p57_pool57_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0236 : BasePool := (.leaf ⟨((1511, -4310, 4702), (-2998,
    -4745, -3386), (5630, -1370, -3065)), 4,
    3, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0237 : BasePool := (.leaf ⟨((-3065, 530, 5770), (-5794,
    -215, -3058), (-58, -6530, 569)), 3, 3, 3,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0238 : BasePool := (.node gPool5p57_pool57_part_0236
    gPool5p57_pool57_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0239 : BasePool := (.leaf ⟨((-3319, 1030, -5558), (4858,
    3815, -2194), (2890, -5230, -2695)), 4, 3,
    20, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0240 : BasePool := (.leaf ⟨((2455, -5630, 2290), (-5770,
    -2935, -1030), (1910, -1630, -6055)), 1, 0, 14,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0241 : BasePool := (.node gPool5p57_pool57_part_0239
    gPool5p57_pool57_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0242 : BasePool := (.node gPool5p57_pool57_part_0238
    gPool5p57_pool57_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0243 : BasePool := (.leaf ⟨((985, -5458, -3494), (370,
    -3481, 5542), (-6470, -1030, -215)),
    3, 5, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0244 : BasePool := (.leaf ⟨((3479, -5450, -1078), (-3578,
    -1225, -5354), (4250, 3430, -3625)), 3,
    2, 19, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0245 : BasePool := (.node gPool5p57_pool57_part_0243
    gPool5p57_pool57_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0246 : BasePool := (.leaf ⟨((-2205, -2640, 5580), (-5760,
    -1251, -2868), (2220, -5868,
    -1899)), 0, 5, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0247 : BasePool := (.leaf ⟨((5405, 3220, -1840), (-2668,
    5635, 2024), (2576, -920, 5957)),
    3, 3, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0248 : BasePool := (.node gPool5p57_pool57_part_0246
    gPool5p57_pool57_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0249 : BasePool := (.node gPool5p57_pool57_part_0245
    gPool5p57_pool57_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0250 : BasePool := (.node gPool5p57_pool57_part_0242
    gPool5p57_pool57_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0251 : BasePool := (.node gPool5p57_pool57_part_0235
    gPool5p57_pool57_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0252 : BasePool := (.node gPool5p57_pool57_part_0220
    gPool5p57_pool57_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0253 : BasePool := (.node gPool5p57_pool57_part_0189
    gPool5p57_pool57_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0254 : BasePool := (.node gPool5p57_pool57_part_0126
    gPool5p57_pool57_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0255 : BasePool := (.leaf ⟨((1945, -5210,
    -3470), (5810, 2855, -1030), (2330, -2770, 5465)), 1, 0, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0256 : BasePool := (.leaf ⟨((2667, 4644, 3780),
    (3780, -4515, 2880), (4644, 1008, -4515)), 0, 4, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0257 : BasePool := (.node gPool5p57_pool57_part_0255
    gPool5p57_pool57_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0258 : BasePool := (.leaf ⟨((2205, -6096, 972),
    (-5760, -2403, -2004), (2220, -180, -6165)), 0, 5, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0259 : BasePool := (.leaf ⟨((3625, -4930, -2350),
    (4250, 775, 4930), (-3430, -4250, 3625)), 4, 0, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0260 : BasePool := (.node gPool5p57_pool57_part_0258
    gPool5p57_pool57_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0261 : BasePool := (.node gPool5p57_pool57_part_0257
    gPool5p57_pool57_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0262 : BasePool := (.leaf ⟨((-5379,
    -2520, 2772), (-2520, -1155, -5940), (2772, -5940, -21)), 0, 3, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0263 : BasePool := (.leaf ⟨((-5085, 3780,
    1680), (924, -1557, 6300), (4032, 5124, 675)), 0, 4, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0264 : BasePool := (.node gPool5p57_pool57_part_0262
    gPool5p57_pool57_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0265 : BasePool := (.leaf ⟨((-5595, -1944,
    2808), (3240, -1317, 5544), (-1080, 6120, 2085)), 0, 5, 20, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0266 : BasePool := (.leaf ⟨((905, 6490, 170),
    (-4510, 505, 4730), (4670, -770, 4535)), 3, 0, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0267 : BasePool := (.node gPool5p57_pool57_part_0265
    gPool5p57_pool57_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0268 : BasePool := (.node gPool5p57_pool57_part_0264
    gPool5p57_pool57_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0269 : BasePool := (.node gPool5p57_pool57_part_0261
    gPool5p57_pool57_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0270 : BasePool := (.leaf ⟨((4871, 4130, 1478), (4222,
    -3815, -3254), (-1190, 3370, -5495)), 1, 2, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0271 : BasePool := (.leaf ⟨((5593, 3370, 574), (790,
    -2345,
    6070), (3326, -5110, -2407)), 1, 2, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0272 : BasePool := (.node gPool5p57_pool57_part_0270
    gPool5p57_pool57_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0273 : BasePool := (.leaf ⟨((-1945, 6230, -610), (-1414,
    185, 6398), (6098, 2030, 1289)), 1, 2, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0274 : BasePool := (.leaf ⟨((2137,
    -6110, -1034), (6110, 1895, 1430), (-1034, -1430, 6313)), 1, 2, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0275 : BasePool := (.node gPool5p57_pool57_part_0273
    gPool5p57_pool57_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0276 : BasePool := (.node gPool5p57_pool57_part_0272
    gPool5p57_pool57_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0277 : BasePool := (.leaf ⟨((3689, -5410, 302), (4802,
    3095,
    -3214), (2510, 2030, 5705)), 1, 2, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0278 : BasePool := (.leaf ⟨((-2953, 4730, 3446), (1510,
    4345, -4670), (-5654, -1310, -3047)), 1, 2, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0279 : BasePool := (.node gPool5p57_pool57_part_0277
    gPool5p57_pool57_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0280 : BasePool := (.leaf ⟨((-3929, 4570, 2578), (422,
    -2935, 5846), (5230, 3670, 1465)), 1, 2, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0281 : BasePool := (.leaf ⟨((-455, 5530, 3490), (2906,
    3305,
    -4858), (-5858, 1210, -2681)), 1, 3, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0282 : BasePool := (.node gPool5p57_pool57_part_0280
    gPool5p57_pool57_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0283 : BasePool := (.node gPool5p57_pool57_part_0279
    gPool5p57_pool57_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0284 : BasePool := (.node gPool5p57_pool57_part_0276
    gPool5p57_pool57_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0285 : BasePool := (.node gPool5p57_pool57_part_0269
    gPool5p57_pool57_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0286 : BasePool := (.leaf ⟨((407, -6490, -826), (6490,
    505,
    -770), (826, -770, 6457)), 1, 3,
    2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0287 : BasePool := (.leaf ⟨((3305, 4730, 3110), (-3274,
    4535, -3418), (-4618, 170, 4649)), 1, 3, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0288 : BasePool := (.node gPool5p57_pool57_part_0286
    gPool5p57_pool57_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0289 : BasePool := (.leaf ⟨((1049, 1790, 6218), (82,
    6295,
    -1826), (-6470, 370, 985)), 1, 3, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0290 : BasePool := (.leaf ⟨((2183, -4870, 3806), (3190,
    4345, 3730), (-5294, 610, 3817)), 1, 3, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0291 : BasePool := (.node gPool5p57_pool57_part_0289
    gPool5p57_pool57_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0292 : BasePool := (.node gPool5p57_pool57_part_0288
    gPool5p57_pool57_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0293 : BasePool := (.leaf ⟨((2519, 3470, 4958), (142,
    5335,
    -3806), (-6050, 1570, 1975)), 1, 3, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0294 : BasePool := (.leaf ⟨((-553, -4690, -4546), (6530,
    -295, -490), (146, -4570, 4697)), 1, 3, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0295 : BasePool := (.node gPool5p57_pool57_part_0293
    gPool5p57_pool57_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0296 : BasePool := (.leaf ⟨((4583, 3110, 3506), (1850,
    3305,
    -5350), (-4306, 4730, 1433)), 1, 3, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0297 : BasePool := (.leaf ⟨((-1975, -6250, -70), (3898,
    -1289, 5110), (-4886, 1498, 4105)), 1, 4, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0298 : BasePool := (.node gPool5p57_pool57_part_0296
    gPool5p57_pool57_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0299 : BasePool := (.node gPool5p57_pool57_part_0295
    gPool5p57_pool57_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0300 : BasePool := (.node gPool5p57_pool57_part_0292
    gPool5p57_pool57_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0301 : BasePool := (.leaf ⟨((-2521, -1822, -5770), (-590,
    6295, -1730), (6022, -146, -2585)), 1, 4,
    3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0302 : BasePool := (.leaf ⟨((-457, 3326, 5630), (4226,
    4457,
    -2290), (-4990, 3470, -2455)), 1, 4, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0303 : BasePool := (.node gPool5p57_pool57_part_0301
    gPool5p57_pool57_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0304 : BasePool := (.leaf ⟨((2759, -5362, 2570), (4270,
    -185, -4970), (4138, 3766, 3415)), 1, 4, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0305 : BasePool := (.leaf ⟨((5161, 3802, -1370), (-2330,
    4615, 4030), (3302, -2686, 4985)), 1, 4, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0306 : BasePool := (.node gPool5p57_pool57_part_0304
    gPool5p57_pool57_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0307 : BasePool := (.node gPool5p57_pool57_part_0303
    gPool5p57_pool57_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0308 : BasePool := (.leaf ⟨((-5641, -1162, -3130), (70,
    -6185, 2170), (-3338, 1834, 5335)), 1, 4,
    14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0309 : BasePool := (.leaf ⟨((4535, 770, 4670), (-2702,
    -4889, 3430), (3886, -4298, -3065)), 1, 4, 15,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0310 : BasePool := (.node gPool5p57_pool57_part_0308
    gPool5p57_pool57_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0311 : BasePool := (.leaf ⟨((-3529, -3778, -4030), (3890,
    -5095, 1370), (-3922, -1654, 4985)), 1, 4,
    16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0312 : BasePool := (.leaf ⟨((-679, 1922, 6230), (6350,
    -1225, 1070), (1478, 6146, -1735)), 1, 4, 16,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0313 : BasePool := (.node gPool5p57_pool57_part_0311
    gPool5p57_pool57_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0314 : BasePool := (.node gPool5p57_pool57_part_0310
    gPool5p57_pool57_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0315 : BasePool := (.node gPool5p57_pool57_part_0307
    gPool5p57_pool57_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0316 : BasePool := (.node gPool5p57_pool57_part_0300
    gPool5p57_pool57_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0317 : BasePool := (.node gPool5p57_pool57_part_0285
    gPool5p57_pool57_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0318 : BasePool := (.leaf ⟨((-295, -4930, 4310), (1010,
    -4297,
    -4846), (6470, 446, 953)), 1, 5, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0319 : BasePool := (.leaf ⟨((-1895, 4810, 4030), (4810,
    3817, -2294),
    (-4030, 2294, -4633)), 1, 5, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0320 : BasePool := (.node gPool5p57_pool57_part_0318
    gPool5p57_pool57_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0321 : BasePool := (.leaf ⟨((1993, 1450, 6074), (2710,
    -5945, 530),
    (5626, 2350, -2407)), 2, 2, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0322 : BasePool := (.leaf ⟨((2183, -5650, 2506), (3170,
    3305, 4690), (-5306,
    -350, 3833)), 2, 3, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0323 : BasePool := (.node gPool5p57_pool57_part_0321
    gPool5p57_pool57_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0324 : BasePool := (.node gPool5p57_pool57_part_0320
    gPool5p57_pool57_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0325 : BasePool := (.leaf ⟨((2039, 3110, 5398), (-1402,
    -5305, 3586),
    (6070, -2270, -985)), 2, 3, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0326 : BasePool := (.leaf ⟨((2137, -6110, 1034), (6110,
    1895, -1430), (1034,
    1430, 6313)), 2, 3, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0327 : BasePool := (.node gPool5p57_pool57_part_0325
    gPool5p57_pool57_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0328 : BasePool := (.leaf ⟨((-4039, -4270, 2902), (-5102,
    3865, -1414),
    (-790, -3130, -5705)), 2, 3, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0329 : BasePool := (.leaf ⟨((887, 3050, 5734), (3050,
    -5305,
    2350), (5734,
    2350, -2137)), 2, 3, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0330 : BasePool := (.node gPool5p57_pool57_part_0328
    gPool5p57_pool57_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0331 : BasePool := (.node gPool5p57_pool57_part_0327
    gPool5p57_pool57_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0332 : BasePool := (.node gPool5p57_pool57_part_0324
    gPool5p57_pool57_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0333 : BasePool := (.leaf ⟨((215, 6470, 1030), (3494,
    -985,
    5458), (5542, 370, -3481)), 2, 3, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0334 : BasePool := (.leaf ⟨((-569, -6050, -2458), (-5042,
    1975,
    -3694), (4150, 1570, -4825)), 2, 3, 19, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0335 : BasePool := (.node gPool5p57_pool57_part_0333
    gPool5p57_pool57_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0336 : BasePool := (.leaf ⟨((4039, -2402, -4570), (-4130,
    -4985, -1030), (-3098, 3514, -4585)), 2, 4, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0337 : BasePool := (.leaf ⟨((-4471, 4178, 2350), (2270,
    -985,
    6070), (4222, 4954, -775)), 2, 4, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0338 : BasePool := (.node gPool5p57_pool57_part_0336
    gPool5p57_pool57_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0339 : BasePool := (.node gPool5p57_pool57_part_0335
    gPool5p57_pool57_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0340 : BasePool := (.leaf ⟨((-313, 6134, 2290), (-2134,
    -2263, 5770), (6190, -470, 2105)), 2, 4, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0341 : BasePool := (.leaf ⟨((55, -5090, 4130), (4942,
    -2681,
    -3370), (4306, 3142, 3815)), 2, 4, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0342 : BasePool := (.node gPool5p57_pool57_part_0340
    gPool5p57_pool57_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0343 : BasePool := (.leaf ⟨((-4073, -4286, -2830),
    (-4814,
    1927, 4010), (-1790, 4570, -4345)), 2, 4, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0344 : BasePool := (.leaf ⟨((4135, -4730, -1870), (-2662,
    41,
    -5990), (4334, 4538, -1895)), 2, 4, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0345 : BasePool := (.node gPool5p57_pool57_part_0343
    gPool5p57_pool57_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0346 : BasePool := (.node gPool5p57_pool57_part_0342
    gPool5p57_pool57_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0347 : BasePool := (.node gPool5p57_pool57_part_0339
    gPool5p57_pool57_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0348 : BasePool := (.node gPool5p57_pool57_part_0332
    gPool5p57_pool57_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0349 : BasePool := (.leaf ⟨((-4585,
    -4570, 1030), (-3098, 4039, 4130), (-3514, 2402, -4985)), 2, 4, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0350 : BasePool := (.leaf ⟨((-2087,
    5866, -2050), (6166, 1687, -1450), (-770, -2390, -6055)), 2, 4, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0351 : BasePool := (.node gPool5p57_pool57_part_0349
    gPool5p57_pool57_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0352 : BasePool := (.leaf ⟨((41,
    -2038, -6230), (-470, -6215, 2030), (-6538, 434, -185)), 2, 4, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0353 : BasePool := (.leaf ⟨((4105, 3010,
    4130), (3122, -5671, 1030), (4046, 1322, -4985)), 2, 4, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0354 : BasePool := (.node gPool5p57_pool57_part_0352
    gPool5p57_pool57_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0355 : BasePool := (.node gPool5p57_pool57_part_0351
    gPool5p57_pool57_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0356 : BasePool := (.leaf ⟨((-3655, -1570, -5210),
    (-2690,
    5977, 86), (4730, 2186, -3977)), 2, 5, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0357 : BasePool := (.leaf ⟨((4535,
    2702, 3886), (770, 4889, -4298), (-4670, 3430, 3065)), 2, 5, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0358 : BasePool := (.node gPool5p57_pool57_part_0356
    gPool5p57_pool57_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0359 : BasePool := (.leaf ⟨((-953,
    6470, -446), (4310, 295, -4930), (-4846, -1010, -4297)), 3, 3, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0360 : BasePool := (.leaf ⟨((2537, -5810,
    -1666), (350, 1945, -6250), (6034, 2330, 1063)), 3, 3, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0361 : BasePool := (.node gPool5p57_pool57_part_0359
    gPool5p57_pool57_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0362 : BasePool := (.node gPool5p57_pool57_part_0358
    gPool5p57_pool57_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0363 : BasePool := (.node gPool5p57_pool57_part_0355
    gPool5p57_pool57_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0364 : BasePool := (.leaf ⟨((-1175, -3250, -5570), (898,
    -5689, 3130), (-6386, -202, 1465)), 3, 4, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0365 : BasePool := (.leaf ⟨((-6103, -446, -2350), (-754,
    -5753, 3050), (-2270, 3110, 5305)), 3, 4, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0366 : BasePool := (.node gPool5p57_pool57_part_0364
    gPool5p57_pool57_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0367 : BasePool := (.leaf ⟨((-775, -4250, -4930), (442,
    4919, -4310), (6494, -842, -295)), 3, 4, 19, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0368 : BasePool := (.leaf ⟨((-2345, -3010, -5330), (-370,
    5767, -3094), (6110, -806, -2233)), 3, 5, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0369 : BasePool := (.node gPool5p57_pool57_part_0367
    gPool5p57_pool57_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0370 : BasePool := (.node gPool5p57_pool57_part_0366
    gPool5p57_pool57_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0371 : BasePool := (.leaf ⟨((-1945, -5210, 3470), (5350,
    503, 3754), (-3250, 3946, 4103)), 3, 5, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0372 : BasePool := (.leaf ⟨((-4375, 4546, 1778), (4430,
    2695, 4010), (2050, 3878, -4871)), 3, 5, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0373 : BasePool := (.node gPool5p57_pool57_part_0371
    gPool5p57_pool57_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0374 : BasePool := (.leaf ⟨((2855, -5342, -2506), (-5810,
    -3031, -158), (-1030, 2290, -6055)), 3, 5, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0375 : BasePool := (.leaf ⟨((3305, -5654, 278), (-3670,
    -1895, 5090), (-4310, -2722, -4121)), 3, 5, 15,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0376 : BasePool := (.node gPool5p57_pool57_part_0374
    gPool5p57_pool57_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0377 : BasePool := (.node gPool5p57_pool57_part_0373
    gPool5p57_pool57_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0378 : BasePool := (.node gPool5p57_pool57_part_0370
    gPool5p57_pool57_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0379 : BasePool := (.node gPool5p57_pool57_part_0363
    gPool5p57_pool57_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0380 : BasePool := (.node gPool5p57_pool57_part_0348
    gPool5p57_pool57_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0381 : BasePool := (.node gPool5p57_pool57_part_0317
    gPool5p57_pool57_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0382 : BasePool := (.leaf ⟨((-295, -6530, -490), (4690,
    -553, 4546), (-4570, -146, 4697)), 3, 5, 20, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0383 : BasePool := (.leaf ⟨((4103, 5110, -146), (-5110,
    4105,
    70), (146, 70, 6553)), 4, 2, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0384 : BasePool := (.node gPool5p57_pool57_part_0382
    gPool5p57_pool57_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0385 : BasePool := (.leaf ⟨((-1639, -5990, 2098), (1402,
    -2455,
    -5914), (6190, -1030, 1895)), 4, 2, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0386 : BasePool := (.leaf ⟨((-1303, -3050, -5654),
    (-4090,
    -4055,
    3130), (-4954, 4150, -1097)), 4, 2, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0387 : BasePool := (.node gPool5p57_pool57_part_0385
    gPool5p57_pool57_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0388 : BasePool := (.node gPool5p57_pool57_part_0384
    gPool5p57_pool57_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0389 : BasePool := (.leaf ⟨((4153, 3890, 3254),
    (3410, -5255, 1930), (3754, 470, -5353)), 4, 2, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0390 : BasePool := (.leaf ⟨((-2407, 6070, 574), (-5110,
    -2345, 3370), (3326, 790, 5593)), 4, 2, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0391 : BasePool := (.node gPool5p57_pool57_part_0389
    gPool5p57_pool57_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0392 : BasePool := (.leaf ⟨((4375, 2570, -4150), (4774,
    -3415, 2918), (-1018, -4970, -4151)), 4, 3, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0393 : BasePool := (.leaf ⟨((1367, -3110, -5606), (-5770,
    -3095, 310), (-2794, 4870, -3383)), 4, 3, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0394 : BasePool := (.node gPool5p57_pool57_part_0392
    gPool5p57_pool57_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0395 : BasePool := (.node gPool5p57_pool57_part_0391
    gPool5p57_pool57_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0396 : BasePool := (.node gPool5p57_pool57_part_0388
    gPool5p57_pool57_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0397 : BasePool := (.leaf ⟨((679, 6350,
    1478), (-1922, -1225, 6146), (6230, -1070, 1735)), 4, 3, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0398 : BasePool := (.leaf ⟨((1001, -6350,
    1282), (-3682, -1625, -5174), (5330, 70, -3815)), 4, 3, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0399 : BasePool := (.node gPool5p57_pool57_part_0397
    gPool5p57_pool57_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0400 : BasePool := (.leaf ⟨((6377, 550,
    1414), (1030, -6055, -2290), (1114, 2450, -5977)), 4, 3, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0401 : BasePool := (.leaf ⟨((-6377, -1114,
    -1030), (-1414, 5977, 2290), (550, 2450, -6055)), 4, 4, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0402 : BasePool := (.node gPool5p57_pool57_part_0400
    gPool5p57_pool57_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0403 : BasePool := (.node gPool5p57_pool57_part_0399
    gPool5p57_pool57_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0404 : BasePool := (.leaf ⟨((-1625, 4550, 4430), (902,
    -4361, 4810), (6286, 1802, 455)), 4, 4, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0405 : BasePool := (.leaf ⟨((3479,
    -5522, 610), (-4690, -3305, -3170), (2978, 1246, -5705)), 4, 4, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0406 : BasePool := (.node gPool5p57_pool57_part_0404
    gPool5p57_pool57_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0407 : BasePool := (.leaf ⟨((-4249, 3682, 3370), (1730,
    -3065, 5530), (4682, 4474, 1015)), 4, 4, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0408 : BasePool := (.leaf ⟨((1511,
    5602, -3050), (-1010, 3305, 5570), (6298, -814, 1625)), 4, 4, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0409 : BasePool := (.node gPool5p57_pool57_part_0407
    gPool5p57_pool57_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0410 : BasePool := (.node gPool5p57_pool57_part_0406
    gPool5p57_pool57_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0411 : BasePool := (.node gPool5p57_pool57_part_0403
    gPool5p57_pool57_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0412 : BasePool := (.node gPool5p57_pool57_part_0396
    gPool5p57_pool57_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0413 : BasePool := (.leaf ⟨((6167, 2194, -350), (1394,
    -3017, 5650), (1730, -5390, -3305)), 4, 4, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0414 : BasePool := (.leaf ⟨((-919, -6158, 2050), (-6350,
    425, -1570), (1342, -2206, -6025)), 4, 4, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0415 : BasePool := (.node gPool5p57_pool57_part_0413
    gPool5p57_pool57_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0416 : BasePool := (.leaf ⟨((679, 1478, 6350), (-6230,
    -1735, 1070), (1922, -6146, 1225)), 4, 4, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0417 : BasePool := (.leaf ⟨((-3319, -5558, 1030), (-2890,
    2695, 5230), (-4858, 2194, -3815)), 4, 4, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0418 : BasePool := (.node gPool5p57_pool57_part_0416
    gPool5p57_pool57_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0419 : BasePool := (.node gPool5p57_pool57_part_0415
    gPool5p57_pool57_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0420 : BasePool := (.leaf ⟨((601, 5882, -2830), (-1370,
    -2665, -5830), (-6382, 1126, 985)), 4, 4,
    17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0421 : BasePool := (.leaf ⟨((-1465, 3670, 5230), (838,
    -5209, 3890), (6334, 1538, 695)), 4, 4, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0422 : BasePool := (.node gPool5p57_pool57_part_0420
    gPool5p57_pool57_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0423 : BasePool := (.leaf ⟨((3865, 4930, -1930), (-5294,
    3625, -1342), (58, 2350, 6119)), 2, 2, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0424 : BasePool := (.leaf ⟨((-2205, 2640, -5580), (5760,
    -1251, -2868), (-2220, -5868, -1899)), 0, 5, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0425 : BasePool := (.node gPool5p57_pool57_part_0423
    gPool5p57_pool57_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0426 : BasePool := (.node gPool5p57_pool57_part_0422
    gPool5p57_pool57_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0427 : BasePool := (.node gPool5p57_pool57_part_0419
    gPool5p57_pool57_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0428 : BasePool := (.leaf ⟨((-649, -250, -6518), (-2582,
    6025, 26), (5990, 2570, -695)), 2,
    3, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0429 : BasePool := (.leaf ⟨((1513, -1190, -6266), (6230,
    1655, 1190), (1366, -6230, 1513)), 1, 2, 7,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0430 : BasePool := (.node gPool5p57_pool57_part_0428
    gPool5p57_pool57_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0431 : BasePool := (.leaf ⟨((-1897, 3590, 5146), (-3430,
    -5095, 2290), (5254, -2030, 3353)), 2, 3,
    6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0432 : BasePool := (.leaf ⟨((-1175, -5570, -3250), (6386,
    -1465, 202), (-898, -3130, 5689)), 2, 3, 8,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0433 : BasePool := (.node gPool5p57_pool57_part_0431
    gPool5p57_pool57_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0434 : BasePool := (.node gPool5p57_pool57_part_0430
    gPool5p57_pool57_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0435 : BasePool := (.leaf ⟨((1895, -1430, 6110), (1430,
    6313, 1034), (-6110, 1034, 2137)),
    3, 5, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0436 : BasePool := (.leaf ⟨((-841, 3010, -5762), (5762,
    -2345, -2066), (-3010, -5330, -2345)), 4, 3,
    5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0437 : BasePool := (.node gPool5p57_pool57_part_0435
    gPool5p57_pool57_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0438 : BasePool := (.leaf ⟨((3815, 1030, 5230), (746,
    6265,
    -1778), (-5278, 1630, 3529)), 4, 3, 7,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0439 : BasePool := (.leaf ⟨((2455, 5630, -2290), (5770,
    -2935, -1030), (-1910, -1630, -6055)), 4, 0, 15,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0440 : BasePool := (.node gPool5p57_pool57_part_0438
    gPool5p57_pool57_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0441 : BasePool := (.node gPool5p57_pool57_part_0437
    gPool5p57_pool57_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0442 : BasePool := (.node gPool5p57_pool57_part_0434
    gPool5p57_pool57_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0443 : BasePool := (.node gPool5p57_pool57_part_0427
    gPool5p57_pool57_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0444 : BasePool := (.node gPool5p57_pool57_part_0412
    gPool5p57_pool57_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0445 : BasePool := (.leaf ⟨((985, 5458, 3494), (-370,
    -3481,
    5542),
    (6470, -1030, -215)), 2, 5, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0446 : BasePool := (.leaf ⟨((-3065, -530, -5770), (5794,
    -215, -3058), (58,
    -6530, 569)), 2, 2, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0447 : BasePool := (.node gPool5p57_pool57_part_0445
    gPool5p57_pool57_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0448 : BasePool := (.leaf ⟨((3429, -3600, 4272), (-1680,
    -5445, -3240),
    (5328, 600, -3771)), 0, 2, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0449 : BasePool := (.leaf ⟨((1945, 4030, 4790), (4226,
    2855,
    -4118), (-4618,
    4310, -1751)), 2, 3, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0450 : BasePool := (.node gPool5p57_pool57_part_0448
    gPool5p57_pool57_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0451 : BasePool := (.node gPool5p57_pool57_part_0447
    gPool5p57_pool57_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0452 : BasePool := (.leaf ⟨((4745, 1370, -4310), (3386,
    3065, 4702),
    (2998, -5630, 1511)), 2, 3, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0453 : BasePool := (.leaf ⟨((649, 6518, 250), (5990,
    -695,
    2570), (2582, -26,
    -6025)), 3, 4, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0454 : BasePool := (.node gPool5p57_pool57_part_0452
    gPool5p57_pool57_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0455 : BasePool := (.leaf ⟨((-1897, 5146, 3590), (-5254,
    -3353, 2030), (3430,
    -2290, 5095)), 3, 4, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0456 : BasePool := (.leaf ⟨((-3625, -2534, 4838), (3430,
    -5575, -350), (4250, 2338,
    4409)), 3, 5, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0457 : BasePool := (.node gPool5p57_pool57_part_0455
    gPool5p57_pool57_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0458 : BasePool := (.node gPool5p57_pool57_part_0454
    gPool5p57_pool57_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0459 : BasePool := (.node gPool5p57_pool57_part_0451
    gPool5p57_pool57_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0460 : BasePool := (.leaf ⟨((3065, 4702, 3386), (5630,
    -1511,
    -2998), (-1370, 4310, -4745)), 3, 5, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0461 : BasePool := (.leaf ⟨((-1945, 3470, -5210), (-6046,
    -2455,
    622), (-1622, 4990, 3929)), 2, 2, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0462 : BasePool := (.node gPool5p57_pool57_part_0460
    gPool5p57_pool57_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0463 : BasePool := (.leaf ⟨((1045, -3572, 5396), (4940,
    3971,
    1672), (-4180, 3800, 3325)), 2, 6, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0464 : BasePool := (.leaf ⟨((4579, 2128, -4180), (3040,
    -5795, 380),
    (-3572, -2204, -5035)), 2, 4, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0465 : BasePool := (.node gPool5p57_pool57_part_0463
    gPool5p57_pool57_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0466 : BasePool := (.node gPool5p57_pool57_part_0462
    gPool5p57_pool57_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0467 : BasePool := (.leaf ⟨((-3747, 2304, -4860), (-3600,
    -5475, 180), (-3996, 2772, 4395)), 0, 1, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0468 : BasePool := (.leaf ⟨((-4395, -4860, 180), (3780,
    -3261,
    4248), (-3060, 2952, 4989)), 0, 6, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0469 : BasePool := (.node gPool5p57_pool57_part_0467
    gPool5p57_pool57_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0470 : BasePool := (.leaf ⟨((1625, 3050, -5570), (-6298,
    1511,
    -1010), (814, 5602, 3305)), 2, 1, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0471 : BasePool := (.leaf ⟨((5161, 2998, -2710), (-4010,
    4345, -2830),
    (502, 3886, 5255)), 2, 1, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0472 : BasePool := (.node gPool5p57_pool57_part_0470
    gPool5p57_pool57_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0473 : BasePool := (.node gPool5p57_pool57_part_0469
    gPool5p57_pool57_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0474 : BasePool := (.node gPool5p57_pool57_part_0466
    gPool5p57_pool57_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0475 : BasePool := (.node gPool5p57_pool57_part_0459
    gPool5p57_pool57_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0476 : BasePool := (.leaf ⟨((-1625, -4550,
    4430), (-902, -4361, -4810), (6286, -1802, 455)), 2, 1, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0477 : BasePool := (.leaf ⟨((-985, 6470, 370),
    (-6218, -1049, 1790), (1826, -82, 6295)), 2, 1, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0478 : BasePool := (.node gPool5p57_pool57_part_0476
    gPool5p57_pool57_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0479 : BasePool := (.leaf ⟨((-3991, -4438,
    2710), (1190, -4105, -4970), (5062, -2534, 3305)), 2, 1, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0480 : BasePool := (.leaf ⟨((4265, 2270,
    -4430), (4514, 695, 4702), (2098, -6110, -1111)), 2, 2, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0481 : BasePool := (.node gPool5p57_pool57_part_0479
    gPool5p57_pool57_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0482 : BasePool := (.node gPool5p57_pool57_part_0478
    gPool5p57_pool57_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0483 : BasePool := (.leaf ⟨((4103,
    -5110, -146), (5110, 4105, -70), (146, -70, 6553)), 2, 2, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0484 : BasePool := (.leaf ⟨((-185, -4970,
    -4270), (-3766, -3415, 4138), (-5362, 2570, -2759)), 2, 3, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0485 : BasePool := (.node gPool5p57_pool57_part_0483
    gPool5p57_pool57_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0486 : BasePool := (.leaf ⟨((-1721,
    6070, 1778), (6278, 1415, 1246), (770, 2030, -6185)), 2, 3, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0487 : BasePool := (.leaf ⟨((-5767, -3094,
    370), (806, -2233, -6110), (3010, -5330, 2345)), 2, 4, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0488 : BasePool := (.node gPool5p57_pool57_part_0486
    gPool5p57_pool57_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0489 : BasePool := (.node gPool5p57_pool57_part_0485
    gPool5p57_pool57_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0490 : BasePool := (.node gPool5p57_pool57_part_0482
    gPool5p57_pool57_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0491 : BasePool := (.leaf ⟨((217, -6506, 770), (5594,
    -217,
    -3410), (3410, 770, 5545)), 2, 4, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0492 : BasePool := (.leaf ⟨((-2087,
    6166, 770), (5866, 1687, 2390), (2050, 1450, -6055)), 2, 4, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0493 : BasePool := (.node gPool5p57_pool57_part_0491
    gPool5p57_pool57_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0494 : BasePool := (.leaf ⟨((6265,
    1630, -1030), (1778, -3529, 5230), (746, -5278, -3815)), 2, 4, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0495 : BasePool := (.leaf ⟨((-1465,
    -5230, 3670), (2578, -3929, -4570), (5846, 422, 2935)), 2, 4, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0496 : BasePool := (.node gPool5p57_pool57_part_0494
    gPool5p57_pool57_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0497 : BasePool := (.node gPool5p57_pool57_part_0493
    gPool5p57_pool57_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0498 : BasePool := (.leaf ⟨((-3305, 3274, -4618), (4730,
    4535, -170), (3110, -3418, -4649)), 2, 5, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0499 : BasePool := (.leaf ⟨((-775, 6494, 442), (-4930,
    -295,
    -4310), (-4250, -842, 4919)), 2, 5, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0500 : BasePool := (.node gPool5p57_pool57_part_0498
    gPool5p57_pool57_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0501 : BasePool := (.leaf ⟨((695, 2570, -5990), (-6250,
    -1447, -1346), (-1850, 5854, 2297)), 2, 5, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0502 : BasePool := (.leaf ⟨((-1625, 5122, -3754), (-6050,
    -71, 2522), (1930, 4090, 4745)), 2, 5, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0503 : BasePool := (.node gPool5p57_pool57_part_0501
    gPool5p57_pool57_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0504 : BasePool := (.node gPool5p57_pool57_part_0500
    gPool5p57_pool57_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0505 : BasePool := (.node gPool5p57_pool57_part_0497
    gPool5p57_pool57_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0506 : BasePool := (.node gPool5p57_pool57_part_0490
    gPool5p57_pool57_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0507 : BasePool := (.node gPool5p57_pool57_part_0475
    gPool5p57_pool57_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0508 : BasePool := (.node gPool5p57_pool57_part_0444
    gPool5p57_pool57_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0509 : BasePool := (.node gPool5p57_pool57_part_0381
    gPool5p57_pool57_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p57_pool57_part_0510 : BasePool := (.node gPool5p57_pool57_part_0254
    gPool5p57_pool57_part_0509)

/-- Generated certificate root. -/
noncomputable def pool57 : BasePool := gPool5p57_pool57_part_0510

theorem pool57_ok : poolValid 19 23 dirs19 dirs23 pool57 = true := by
  decide +kernel

end Sun273568.Quad.Geo5
