/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable5

/-! # Quad Geo Pool5p62 -/

@[expose] public section

namespace Sun273568.Quad.Geo5
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool62` for the quad geo pool5p62 case. -/
noncomputable abbrev gPool5p62_pool62_part_0000 : BasePool := (.leaf ⟨((-4105, -4130, -3010), (4130,
    -407, -5074), (3010, -5074, 2857)), 3, 6, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0001 : BasePool := (.leaf ⟨((-2119, -4430, 4342), (-3842,
    -2665, -4594), (4870, -4030, -1735)), 4, 3, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0002 : BasePool := (.node gPool5p62_pool62_part_0000
    gPool5p62_pool62_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0003 : BasePool := (.leaf ⟨((4825, -1234, 4262),
    (-4430, -985, 4730), (-250, -6362, -1559)), 4, 6, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0004 : BasePool := (.leaf ⟨((-2633, 5990, 394), (-4090,
    -2105, 4670), (4394, 1630, 4583)), 3, 3, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0005 : BasePool := (.node gPool5p62_pool62_part_0003
    gPool5p62_pool62_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0006 : BasePool := (.node gPool5p62_pool62_part_0002
    gPool5p62_pool62_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0007 : BasePool := (.leaf ⟨((4873, -1210,
    -4214), (-4150, -3305, -3850), (-1414, 5530, -3223)), 3, 3, 20, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0008 : BasePool := (.leaf ⟨((-6457, 826,
    770), (-826, -407, -6490), (-770, -6490, 505)), 3, 4, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0009 : BasePool := (.node gPool5p62_pool62_part_0007
    gPool5p62_pool62_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0010 : BasePool := (.leaf ⟨((5095, 2954,
    2878), (3430, -5575, -350), (2290, 1778, -5879)), 3, 6, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0011 : BasePool := (.leaf ⟨((-569, 6358, -1490),
    (4250, -775, -4930), (-4958, -1394, -4055)), 1, 1, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0012 : BasePool := (.node gPool5p62_pool62_part_0010
    gPool5p62_pool62_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0013 : BasePool := (.node gPool5p62_pool62_part_0009
    gPool5p62_pool62_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0014 : BasePool := (.node gPool5p62_pool62_part_0006
    gPool5p62_pool62_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0015 : BasePool := (.leaf ⟨((-3017, 5650, -1394), (-5390,
    -3305, -1730), (-2194, 350, 6167)), 1, 3, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0016 : BasePool := (.leaf ⟨((-55, -4306, -4942), (-4130,
    -3815, 3370), (-5090, 3142, -2681)), 1, 6, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0017 : BasePool := (.node gPool5p62_pool62_part_0015
    gPool5p62_pool62_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0018 : BasePool := (.leaf ⟨((679, -1478, 6350), (6230,
    -1735, -1070), (1922, 6146, 1225)), 2, 1, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0019 : BasePool := (.leaf ⟨((5255, -898, 3814), (3890,
    1961,
    -4898), (-470, 6190, 2105)), 2, 6, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0020 : BasePool := (.node gPool5p62_pool62_part_0018
    gPool5p62_pool62_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0021 : BasePool := (.node gPool5p62_pool62_part_0017
    gPool5p62_pool62_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0022 : BasePool := (.leaf ⟨((5335, 3530, 1430), (-2854,
    5335, -2522), (-2522, 1430, 5879)), 4, 2, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0023 : BasePool := (.leaf ⟨((-1895, -1870, 5990), (-4334,
    -4135, -2662), (4538, -4730, -41)), 4, 2, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0024 : BasePool := (.node gPool5p62_pool62_part_0022
    gPool5p62_pool62_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0025 : BasePool := (.leaf ⟨((1897, 6230, 746), (6250,
    -1945,
    350), (554, 610, -6503)), 4, 2, 20, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0026 : BasePool := (.leaf ⟨((-5255, 3590, -1570), (2710,
    1433, -5794), (-2830, -5294, -2633)), 4, 6, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0027 : BasePool := (.node gPool5p62_pool62_part_0025
    gPool5p62_pool62_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0028 : BasePool := (.node gPool5p62_pool62_part_0024
    gPool5p62_pool62_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0029 : BasePool := (.node gPool5p62_pool62_part_0021
    gPool5p62_pool62_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0030 : BasePool := (.node gPool5p62_pool62_part_0014
    gPool5p62_pool62_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0031 : BasePool := (.leaf ⟨((55, -3110, 5770), (5390,
    3305,
    1730), (-3730, 4730, 2585)), 1,
    0, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0032 : BasePool := (.leaf ⟨((2105, -2290, -5770), (-4090,
    -5095, 530), (-4670, 3430, -3065)), 1, 0,
    17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0033 : BasePool := (.node gPool5p62_pool62_part_0031
    gPool5p62_pool62_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0034 : BasePool := (.leaf ⟨((6055, 2050, 1450), (770,
    2087,
    -6166), (-2390, 5866, 1687)), 1, 6,
    4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0035 : BasePool := (.leaf ⟨((1415, -6070, 2030), (-2954,
    1225, 5722), (-5678, -2150, -2471)), 1, 3, 8,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0036 : BasePool := (.node gPool5p62_pool62_part_0034
    gPool5p62_pool62_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0037 : BasePool := (.node gPool5p62_pool62_part_0033
    gPool5p62_pool62_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0038 : BasePool := (.leaf ⟨((-6055, 2450, -550), (1630,
    2743, -5726), (-1910, -5426,
    -3143)), 1, 5, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0039 : BasePool := (.leaf ⟨((2695, 3130, -5090), (-5450,
    3577, -686), (2450, 4514, 4073)),
    1, 6, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0040 : BasePool := (.node gPool5p62_pool62_part_0038
    gPool5p62_pool62_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0041 : BasePool := (.leaf ⟨((4279, -3730, -3278), (2078,
    -2585, 5654), (-4510, -4730,
    -505)), 3, 2, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0042 : BasePool := (.leaf ⟨((-6281, 1310, -1342), (-142,
    4345, 4906), (1870, 4730,
    -4135)), 4, 3, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0043 : BasePool := (.node gPool5p62_pool62_part_0041
    gPool5p62_pool62_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0044 : BasePool := (.node gPool5p62_pool62_part_0040
    gPool5p62_pool62_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0045 : BasePool := (.node gPool5p62_pool62_part_0037
    gPool5p62_pool62_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0046 : BasePool := (.leaf ⟨((-2695, 5830, 1310), (5866,
    2855,
    -638), (-1138, 910, -6391)), 3, 3, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0047 : BasePool := (.leaf ⟨((-2759, -2350, 5462), (-5938,
    775, -2666),
    (310, -6070, -2455)), 4, 3, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0048 : BasePool := (.node gPool5p62_pool62_part_0046
    gPool5p62_pool62_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0049 : BasePool := (.leaf ⟨((-4055, 4090, 3130), (-1490,
    -4745,
    4270), (4930, 1930, 3865)), 1, 0, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0050 : BasePool := (.leaf ⟨((-3481, 5042, -2330), (5410,
    2455, -2770),
    (-1258, -3394, -5465)), 2, 1, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0051 : BasePool := (.node gPool5p62_pool62_part_0049
    gPool5p62_pool62_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0052 : BasePool := (.node gPool5p62_pool62_part_0048
    gPool5p62_pool62_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0053 : BasePool := (.leaf ⟨((-631, 842, -6470), (-4870,
    4265, 1030), (4342, 4906, 215)), 2, 1, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0054 : BasePool := (.leaf ⟨((-1511, -6350, -602), (-5998,
    1625,
    -2086), (2170, 70, -6185)), 1, 3, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0055 : BasePool := (.node gPool5p62_pool62_part_0053
    gPool5p62_pool62_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0056 : BasePool := (.leaf ⟨((455, 2330, -6110), (4430,
    -4615,
    -1430), (-4810, -4030, -1895)), 2, 0, 20, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0057 : BasePool := (.leaf ⟨((1625, -6350, -70), (-1930,
    -425,
    -6250), (6050, 1570, -1975)), 3, 0, 19, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0058 : BasePool := (.node gPool5p62_pool62_part_0056
    gPool5p62_pool62_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0059 : BasePool := (.node gPool5p62_pool62_part_0055
    gPool5p62_pool62_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0060 : BasePool := (.node gPool5p62_pool62_part_0052
    gPool5p62_pool62_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0061 : BasePool := (.node gPool5p62_pool62_part_0045
    gPool5p62_pool62_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0062 : BasePool := (.node gPool5p62_pool62_part_0030
    gPool5p62_pool62_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0063 : BasePool := (.leaf ⟨((-2105, -5294, -3242), (4670,
    905, -4510), (4090, -3758, 3481)), 1, 5, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0064 : BasePool := (.leaf ⟨((-601, -1370, 6382), (-5882,
    -2665, -1126), (2830, -5830, -985)), 4, 2, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0065 : BasePool := (.node gPool5p62_pool62_part_0063
    gPool5p62_pool62_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0066 : BasePool := (.leaf ⟨((-503, -5830, 2954), (-1030,
    -2855, -5810), (6454, -910, -697)), 4, 3, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0067 : BasePool := (.leaf ⟨((295, 6494, 842), (4930,
    -775,
    4250), (4310, 442, -4919)), 4, 5, 19, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0068 : BasePool := (.node gPool5p62_pool62_part_0066
    gPool5p62_pool62_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0069 : BasePool := (.node gPool5p62_pool62_part_0065
    gPool5p62_pool62_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0070 : BasePool := (.leaf ⟨((695, 3250, -5650), (-2270,
    5447, 2854), (6110, 1654, 1703)), 3, 6, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0071 : BasePool := (.leaf ⟨((-3655, 1870, -5110), (4990,
    -1303, -4046), (-2170, -6146, -697)), 3, 6, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0072 : BasePool := (.node gPool5p62_pool62_part_0070
    gPool5p62_pool62_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0073 : BasePool := (.leaf ⟨((-775, -6070, -2350), (-2666,
    2455, -5462), (5938, 310, -2759)), 1, 3, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0074 : BasePool := (.leaf ⟨((-1755, 1560, 6120), (216,
    6363,
    -1560), (-6312, -216, -1755)), 0, 1, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0075 : BasePool := (.node gPool5p62_pool62_part_0073
    gPool5p62_pool62_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0076 : BasePool := (.node gPool5p62_pool62_part_0072
    gPool5p62_pool62_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0077 : BasePool := (.node gPool5p62_pool62_part_0069
    gPool5p62_pool62_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0078 : BasePool := (.leaf ⟨((-6361, -1570, -202), (1202,
    -5335, 3614), (-1030, 3470, 5465)),
    1, 3, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0079 : BasePool := (.leaf ⟨((-4105, 1190, 4970), (-1190,
    5977, -2414), (-4970, -2414, -3527)), 1,
    5, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0080 : BasePool := (.node gPool5p62_pool62_part_0078
    gPool5p62_pool62_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0081 : BasePool := (.leaf ⟨((455, -4430, 4810), (6286,
    1625,
    902), (-1802, 4550, 4361)), 4,
    3, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0082 : BasePool := (.leaf ⟨((3645, -4920, -2340), (-5112,
    -2115, -3516), (1884, 3780, -5013)), 0, 2,
    5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0083 : BasePool := (.node gPool5p62_pool62_part_0081
    gPool5p62_pool62_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0084 : BasePool := (.node gPool5p62_pool62_part_0080
    gPool5p62_pool62_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0085 : BasePool := (.leaf ⟨((3271, -2522, -5090), (4810,
    -1895, 4030), (-3022, -5746,
    905)), 1, 1, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0086 : BasePool := (.leaf ⟨((-3271, -4810, -3022),
    (-2522,
    -1895, 5746), (-5090, 4030,
    -905)), 1, 3, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0087 : BasePool := (.node gPool5p62_pool62_part_0085
    gPool5p62_pool62_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0088 : BasePool := (.leaf ⟨((-6313, 1430, 1034), (-1430,
    -1895, -6110), (-1034,
    -6110, 2137)), 1, 3, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0089 : BasePool := (.leaf ⟨((-2855, 2770, -5210), (5266,
    -1415, -3638), (-2662,
    -5770, -1609)), 1, 3, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0090 : BasePool := (.node gPool5p62_pool62_part_0088
    gPool5p62_pool62_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0091 : BasePool := (.node gPool5p62_pool62_part_0087
    gPool5p62_pool62_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0092 : BasePool := (.node gPool5p62_pool62_part_0084
    gPool5p62_pool62_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0093 : BasePool := (.node gPool5p62_pool62_part_0077
    gPool5p62_pool62_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0094 : BasePool := (.leaf ⟨((4745, -4310, -1370),
    (-4090, -4937, 1366), (-1930, -134, -6263)), 4, 6, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0095 : BasePool := (.leaf ⟨((-2455, -2290, -5630),
    (3470, 4457, -3326), (4990, -4226, -457)), 2, 6, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0096 : BasePool := (.node gPool5p62_pool62_part_0094
    gPool5p62_pool62_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0097 : BasePool := (.leaf ⟨((695, -6518, -26),
    (-5990, -649, 2582), (-2570, -250, -6025)), 4, 6, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0098 : BasePool := (.leaf ⟨((5013, -2340, -3516),
    (-1884, 3645, -5112), (3780, 4920, 2115)), 0, 2, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0099 : BasePool := (.node gPool5p62_pool62_part_0097
    gPool5p62_pool62_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0100 : BasePool := (.node gPool5p62_pool62_part_0096
    gPool5p62_pool62_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0101 : BasePool := (.leaf ⟨((-41, 2662,
    -5990), (4730, -4135, -1870), (-4538, -4334, -1895)), 1, 1, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0102 : BasePool := (.leaf ⟨((359, 5990,
    -2638), (3338, 2105, 5234), (5630, -1630, -2935)), 1, 2, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0103 : BasePool := (.node gPool5p62_pool62_part_0101
    gPool5p62_pool62_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0104 : BasePool := (.leaf ⟨((-569,
    4150, -5042), (2458, 4825, 3694), (6050, -1570, -1975)), 1, 2, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0105 : BasePool := (.leaf ⟨((2777, 530,
    -5914), (-3890, 5095, -1370), (4486, 4090, 2473)), 1, 2, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0106 : BasePool := (.node gPool5p62_pool62_part_0104
    gPool5p62_pool62_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0107 : BasePool := (.node gPool5p62_pool62_part_0103
    gPool5p62_pool62_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0108 : BasePool := (.node gPool5p62_pool62_part_0100
    gPool5p62_pool62_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0109 : BasePool := (.leaf ⟨((4937, 4310, 134), (4090,
    -4745,
    1930), (1366, -1370, -6263)), 1, 3, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0110 : BasePool := (.leaf ⟨((5815, -1070, 2830), (146,
    -6025, -2578), (3022, 2350, -5321)), 1, 3, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0111 : BasePool := (.node gPool5p62_pool62_part_0109
    gPool5p62_pool62_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0112 : BasePool := (.leaf ⟨((1415, -2770, -5770), (-5266,
    2855, -2662), (3638, 5210, -1609)), 1, 3, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0113 : BasePool := (.leaf ⟨((601, -350, -6518), (-6418,
    -1225, -526), (-1190, 6430, -455)), 1, 3, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0114 : BasePool := (.node gPool5p62_pool62_part_0112
    gPool5p62_pool62_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0115 : BasePool := (.node gPool5p62_pool62_part_0111
    gPool5p62_pool62_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0116 : BasePool := (.leaf ⟨((5735, 3170, 170), (-2302,
    3911,
    4730), (2186, -4198, 4535)), 1, 4, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0117 : BasePool := (.leaf ⟨((2855, 5210, -2770), (-2662,
    -1609, -5770), (-5266, 3638, 1415)), 1, 4, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0118 : BasePool := (.node gPool5p62_pool62_part_0116
    gPool5p62_pool62_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0119 : BasePool := (.leaf ⟨((1129, 778, -6410), (1510,
    6295,
    1030), (6278, -1654, 905)), 1, 4, 20, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0120 : BasePool := (.leaf ⟨((1895, 6266, 338), (-1430,
    775,
    -6350), (-6110, 1762, 1591)), 1, 5, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0121 : BasePool := (.node gPool5p62_pool62_part_0119
    gPool5p62_pool62_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0122 : BasePool := (.node gPool5p62_pool62_part_0118
    gPool5p62_pool62_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0123 : BasePool := (.node gPool5p62_pool62_part_0115
    gPool5p62_pool62_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0124 : BasePool := (.node gPool5p62_pool62_part_0108
    gPool5p62_pool62_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0125 : BasePool := (.node gPool5p62_pool62_part_0093
    gPool5p62_pool62_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0126 : BasePool := (.node gPool5p62_pool62_part_0062
    gPool5p62_pool62_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0127 : BasePool := (.leaf ⟨((-6185, -1694, -1358), (770,
    -5545, 3410),
    (-2030, 3058, 5431)), 1, 6, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0128 : BasePool := (.leaf ⟨((-2345, -5606, 2458), (-3370,
    -1015, -5530),
    (5110, -3242, -2519)), 1, 6, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0129 : BasePool := (.node gPool5p62_pool62_part_0127
    gPool5p62_pool62_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0130 : BasePool := (.leaf ⟨((3017, 5306, -2390), (-4906,
    3767,
    2170), (3130, 790, 5705)), 2, 1, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0131 : BasePool := (.leaf ⟨((-3913, -3934, 3490), (-2834,
    -2087, -5530),
    (4430, -4810, -455)), 2, 1, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0132 : BasePool := (.node gPool5p62_pool62_part_0130
    gPool5p62_pool62_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0133 : BasePool := (.node gPool5p62_pool62_part_0129
    gPool5p62_pool62_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0134 : BasePool := (.leaf ⟨((2951, -3682, -4550), (910,
    -4745, 4430), (-5782, -2626, -1625)), 2, 1, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0135 : BasePool := (.leaf ⟨((4633, 4030, 2294), (-4030,
    1895, 4810), (2294, -4810, 3817)), 2, 2, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0136 : BasePool := (.node gPool5p62_pool62_part_0134
    gPool5p62_pool62_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0137 : BasePool := (.leaf ⟨((937, -530, -6466), (-530,
    6505, -610), (6466, 610, 887)), 2, 3, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0138 : BasePool := (.leaf ⟨((6055, -2450, -550), (-2290,
    -5977,
    1414), (-1030, -1114, -6377)), 2, 5, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0139 : BasePool := (.node gPool5p62_pool62_part_0137
    gPool5p62_pool62_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0140 : BasePool := (.node gPool5p62_pool62_part_0136
    gPool5p62_pool62_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0141 : BasePool := (.node gPool5p62_pool62_part_0133
    gPool5p62_pool62_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0142 : BasePool := (.leaf ⟨((1655, 602,
    -6314), (-1190, 6439, 302), (6230, 1070, 1735)), 2, 5, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0143 : BasePool := (.leaf ⟨((-6505, -790, -170),
    (-790, 5927, 2686), (-170, 2686, -5977)), 2, 5, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0144 : BasePool := (.node gPool5p62_pool62_part_0142
    gPool5p62_pool62_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0145 : BasePool := (.leaf ⟨((2455, 5914, -1402),
    (-1030, 1895, 6190), (5990, -2098, 1639)), 2, 6, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0146 : BasePool := (.leaf ⟨((4265, -4906, -842), (-1030,
    215, -6470), (4870, 4342, -631)), 2, 6, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0147 : BasePool := (.node gPool5p62_pool62_part_0145
    gPool5p62_pool62_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0148 : BasePool := (.node gPool5p62_pool62_part_0144
    gPool5p62_pool62_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0149 : BasePool := (.leaf ⟨((5305, -3050, -2350),
    (-3050, -887, -5734), (2350, 5734, -2137)), 2, 6, 20, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0150 : BasePool := (.leaf ⟨((3767, 2170, -4906), (790,
    5705, 3130), (5306, -2390, 3017)), 3, 3, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0151 : BasePool := (.node gPool5p62_pool62_part_0149
    gPool5p62_pool62_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0152 : BasePool := (.leaf ⟨((3031, 5810, -158), (5342,
    -2855, -2506), (-2290, 1030, -6055)), 3, 3, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0153 : BasePool := (.leaf ⟨((4649, 3418, 3110), (-170,
    4535,
    -4730), (-4618, 3274, 3305)), 3, 4, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0154 : BasePool := (.node gPool5p62_pool62_part_0152
    gPool5p62_pool62_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0155 : BasePool := (.node gPool5p62_pool62_part_0151
    gPool5p62_pool62_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0156 : BasePool := (.node gPool5p62_pool62_part_0148
    gPool5p62_pool62_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0157 : BasePool := (.node gPool5p62_pool62_part_0141
    gPool5p62_pool62_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0158 : BasePool := (.leaf ⟨((-4871,
    1778, -4010), (-2050, 4375, 4430), (3878, 4546, -2695)), 3, 4, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0159 : BasePool := (.leaf ⟨((55, 6482,
    -974), (5390, -599, -3682), (-3730, -770, -5335)), 3, 5, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0160 : BasePool := (.node gPool5p62_pool62_part_0158
    gPool5p62_pool62_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0161 : BasePool := (.leaf ⟨((3305,
    -1850, -5350), (-3110, 4583, -3506), (4730, 4306, 1433)), 3, 5, 20, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0162 : BasePool := (.leaf ⟨((-185,
    -5362, 3766), (4270, 2759, 4138), (-4970, 2570, 3415)), 3, 6, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0163 : BasePool := (.node gPool5p62_pool62_part_0161
    gPool5p62_pool62_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0164 : BasePool := (.node gPool5p62_pool62_part_0160
    gPool5p62_pool62_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0165 : BasePool := (.leaf ⟨((6215, -434, -2038), (2030,
    -185, 6230), (-470, -6538, -41)), 3, 6, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0166 : BasePool := (.leaf ⟨((-3751, -1430, 5182), (-4282,
    4615, -1826), (-3250, -4430, -3575)), 4, 2, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0167 : BasePool := (.node gPool5p62_pool62_part_0165
    gPool5p62_pool62_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0168 : BasePool := (.leaf ⟨((-6329, 530, 1622), (1678,
    3065,
    5546), (-310, 5770, -3095)), 4, 3, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0169 : BasePool := (.leaf ⟨((695, -2270, -6110), (4514,
    -4265, 2098), (-4702, -4430, 1111)), 4, 3, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0170 : BasePool := (.node gPool5p62_pool62_part_0168
    gPool5p62_pool62_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0171 : BasePool := (.node gPool5p62_pool62_part_0167
    gPool5p62_pool62_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0172 : BasePool := (.node gPool5p62_pool62_part_0164
    gPool5p62_pool62_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0173 : BasePool := (.leaf ⟨((-5335, 1570, -3470), (3806,
    1975, -4958), (-142, -6050, -2519)), 4, 3,
    10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0174 : BasePool := (.leaf ⟨((6343, 1370, 926), (-1510,
    6295,
    1030), (-674, -1210, 6407)), 4, 3, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0175 : BasePool := (.node gPool5p62_pool62_part_0173
    gPool5p62_pool62_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0176 : BasePool := (.leaf ⟨((6551, -218, 70), (70, 3815,
    5330), (-218, -5326, 3815)), 4, 4, 20, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0177 : BasePool := (.leaf ⟨((5495, -1478, -3254), (-1190,
    4871, -4222), (3370, 4130, 3815)), 4, 5, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0178 : BasePool := (.node gPool5p62_pool62_part_0176
    gPool5p62_pool62_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0179 : BasePool := (.node gPool5p62_pool62_part_0175
    gPool5p62_pool62_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0180 : BasePool := (.leaf ⟨((-6055, -2450, 550), (-1630,
    2743, -5726), (1910, -5426, -3143)), 4, 5, 11,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0181 : BasePool := (.leaf ⟨((-6185, 1778, -1246), (-770,
    1721, 6278), (2030, 6070, -1415)), 4, 5, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0182 : BasePool := (.node gPool5p62_pool62_part_0180
    gPool5p62_pool62_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0183 : BasePool := (.leaf ⟨((-3305, -1246, 5522), (-3170,
    5705, -610), (-4690, -2978, -3479)), 4, 5, 14,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0184 : BasePool := (.leaf ⟨((4105, 4046, 3122), (4130,
    -4985, 1030), (3010, 1322, -5671)), 4, 6, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0185 : BasePool := (.node gPool5p62_pool62_part_0183
    gPool5p62_pool62_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0186 : BasePool := (.node gPool5p62_pool62_part_0182
    gPool5p62_pool62_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0187 : BasePool := (.node gPool5p62_pool62_part_0179
    gPool5p62_pool62_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0188 : BasePool := (.node gPool5p62_pool62_part_0172
    gPool5p62_pool62_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0189 : BasePool := (.node gPool5p62_pool62_part_0157
    gPool5p62_pool62_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0190 : BasePool := (.leaf ⟨((-3325, -5320, 1900), (-5624,
    3325, -532), (-532,
    -1900, -6251)), 2, 2, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0191 : BasePool := (.leaf ⟨((-667, 6256, 1840), (1840,
    1955,
    -5980), (-6256, -92,
    -1955)), 4, 4, 20, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0192 : BasePool := (.node gPool5p62_pool62_part_0190
    gPool5p62_pool62_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0193 : BasePool := (.leaf ⟨((3575, 4430, 3250), (-1826,
    4615, -4282), (-5182,
    1430, 3751)), 2, 3, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0194 : BasePool := (.leaf ⟨((1609, 5770, -2662), (-3638,
    -1415, -5266), (-5210, 2770,
    2855)), 2, 3, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0195 : BasePool := (.node gPool5p62_pool62_part_0193
    gPool5p62_pool62_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0196 : BasePool := (.node gPool5p62_pool62_part_0192
    gPool5p62_pool62_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0197 : BasePool := (.leaf ⟨((-6185, 2170, -70), (-1834,
    -5335, -3338),
    (-1162, -3130, 5641)), 2, 3, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0198 : BasePool := (.leaf ⟨((-5305, -2350, -3050), (2350,
    2137, -5734),
    (3050, -5734, -887)), 2, 5, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0199 : BasePool := (.node gPool5p62_pool62_part_0197
    gPool5p62_pool62_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0200 : BasePool := (.leaf ⟨((-455, 6430, 1190), (6110,
    -7,
    2374),
    (2330, 1274, -5993)), 2, 5, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0201 : BasePool := (.leaf ⟨((-4745, -4310, 1370), (-4090,
    4937, 1366),
    (-1930, 134, -6263)), 2, 5, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0202 : BasePool := (.node gPool5p62_pool62_part_0200
    gPool5p62_pool62_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0203 : BasePool := (.node gPool5p62_pool62_part_0199
    gPool5p62_pool62_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0204 : BasePool := (.node gPool5p62_pool62_part_0196
    gPool5p62_pool62_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0205 : BasePool := (.leaf ⟨((6265, 1778, -746),
    (1630, -3529, 5278), (1030, -5230, -3815)), 3, 5, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0206 : BasePool := (.leaf ⟨((-1799, -6250, 818), (5782,
    -1975, -2374), (2510, 70, 6055)), 4, 2, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0207 : BasePool := (.node gPool5p62_pool62_part_0205
    gPool5p62_pool62_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0208 : BasePool := (.leaf ⟨((3305, 3850, 4150), (5530,
    -3223, -1414), (1210, 4214, -4873)), 4, 5, 20, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0209 : BasePool := (.leaf ⟨((455, -6110, 2330), (-4810,
    -1895, -4030), (4430, -1430, -4615)), 3, 0, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0210 : BasePool := (.node gPool5p62_pool62_part_0208
    gPool5p62_pool62_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0211 : BasePool := (.node gPool5p62_pool62_part_0207
    gPool5p62_pool62_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0212 : BasePool := (.leaf ⟨((-457, -4990,
    -4226), (5630, -2455, 2290), (-3326, -3470, 4457)), 2, 2, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0213 : BasePool := (.leaf ⟨((1975, -6250, 70),
    (5782, 1799, -2510), (2374, 818, 6055)), 3, 4, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0214 : BasePool := (.node gPool5p62_pool62_part_0212
    gPool5p62_pool62_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0215 : BasePool := (.leaf ⟨((2057, -1826, 5950),
    (3374, 5593, 550), (-5230, 2890, 2695)), 4, 4, 19, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0216 : BasePool := (.leaf ⟨((455, 6110, -2330), (4810,
    -1895, -4030), (-4430, -1430, -4615)), 2, 0, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0217 : BasePool := (.node gPool5p62_pool62_part_0215
    gPool5p62_pool62_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0218 : BasePool := (.node gPool5p62_pool62_part_0214
    gPool5p62_pool62_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0219 : BasePool := (.node gPool5p62_pool62_part_0211
    gPool5p62_pool62_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0220 : BasePool := (.node gPool5p62_pool62_part_0204
    gPool5p62_pool62_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0221 : BasePool := (.leaf ⟨((-985, -370, 6470), (-6070,
    2345, -790), (-2270, -6110, -695)), 1, 0, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0222 : BasePool := (.leaf ⟨((-3913, 4430, 2834), (-3490,
    455, -5530), (-3934, -4810, 2087)), 1, 3, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0223 : BasePool := (.node gPool5p62_pool62_part_0221
    gPool5p62_pool62_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0224 : BasePool := (.leaf ⟨((-3929, 1622, 4990), (5210,
    1945, 3470), (-622, 6046, -2455)), 3, 4, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0225 : BasePool := (.leaf ⟨((-1897, -3590, 5146), (3430,
    -5095, -2290), (5254, 2030, 3353)), 4, 3, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0226 : BasePool := (.node gPool5p62_pool62_part_0224
    gPool5p62_pool62_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0227 : BasePool := (.node gPool5p62_pool62_part_0223
    gPool5p62_pool62_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0228 : BasePool := (.leaf ⟨((4541, -380, -4712), (2812,
    -5035, 3116), (-3800, -4180, -3325)), 4, 2, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0229 : BasePool := (.leaf ⟨((-1609, 5210, 3638), (2662,
    -2855, 5266), (5770, 2770, -1415)), 1, 2, 20, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0230 : BasePool := (.node gPool5p62_pool62_part_0228
    gPool5p62_pool62_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0231 : BasePool := (.leaf ⟨((-3833, 4690, 2506), (-350,
    -3305, 5650), (5306, 3170, 2183)), 1, 2, 20, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0232 : BasePool := (.leaf ⟨((5063, -334, -4150), (-2834,
    -5063, -3050), (-3050, 4150, -4055)), 1, 4, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0233 : BasePool := (.node gPool5p62_pool62_part_0231
    gPool5p62_pool62_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0234 : BasePool := (.node gPool5p62_pool62_part_0230
    gPool5p62_pool62_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0235 : BasePool := (.node gPool5p62_pool62_part_0227
    gPool5p62_pool62_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0236 : BasePool := (.leaf ⟨((3815, 5330, -70), (-1282,
    1001,
    6350), (5174, -3682, 1625)), 1,
    4, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0237 : BasePool := (.leaf ⟨((-3143, 550, 5726), (-1910,
    6055, -1630), (-5426, -2450, -2743)), 2, 2,
    16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0238 : BasePool := (.node gPool5p62_pool62_part_0236
    gPool5p62_pool62_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0239 : BasePool := (.leaf ⟨((-3337, 4670, 3166), (5090,
    905,
    4030), (2434, 4510, -4087)), 2, 3,
    4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0240 : BasePool := (.leaf ⟨((6025, 2206, -1342), (-1570,
    425, -6350), (-2050, 6158, 919)), 2, 5, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0241 : BasePool := (.node gPool5p62_pool62_part_0239
    gPool5p62_pool62_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0242 : BasePool := (.node gPool5p62_pool62_part_0238
    gPool5p62_pool62_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0243 : BasePool := (.leaf ⟨((3095, 434, -5762), (4430,
    -4375, 2050), (-3710, -4862, -2359)), 2, 6,
    19, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0244 : BasePool := (.leaf ⟨((-2105, 5294, -3242), (-4670,
    905, 4510), (4090, 3758, 3481)), 3, 6, 10,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0245 : BasePool := (.node gPool5p62_pool62_part_0243
    gPool5p62_pool62_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0246 : BasePool := (.leaf ⟨((-905, 5090, -4030), (4670,
    3337, 3166), (4510, -2434, -4087)), 4, 5,
    12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0247 : BasePool := (.leaf ⟨((1771, 5060, 3772), (3220,
    2645,
    -5060), (-5428, 3220, -1771)), 3, 3, 19,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0248 : BasePool := (.node gPool5p62_pool62_part_0246
    gPool5p62_pool62_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0249 : BasePool := (.node gPool5p62_pool62_part_0245
    gPool5p62_pool62_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0250 : BasePool := (.node gPool5p62_pool62_part_0242
    gPool5p62_pool62_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0251 : BasePool := (.node gPool5p62_pool62_part_0235
    gPool5p62_pool62_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0252 : BasePool := (.node gPool5p62_pool62_part_0220
    gPool5p62_pool62_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0253 : BasePool := (.node gPool5p62_pool62_part_0189
    gPool5p62_pool62_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0254 : BasePool := (.node gPool5p62_pool62_part_0126
    gPool5p62_pool62_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0255 : BasePool := (.leaf ⟨((-5733, 1344, 2880),
    (-2880, 315, -5880), (-1344, -6408, 315)), 0, 4, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0256 : BasePool := (.leaf ⟨((1511, 1490, 6202), (3998,
    4745, -2114), (-4970, 4270, 185)), 2, 3, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0257 : BasePool := (.node gPool5p62_pool62_part_0255
    gPool5p62_pool62_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0258 : BasePool := (.leaf ⟨((6055, 2450, 550), (2290,
    -5977, 1414), (1030, -1114, -6377)), 3, 5, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0259 : BasePool := (.leaf ⟨((-4345, -4010, 2830), (-1310,
    -2695, -5830), (4730, -4430, 985)), 4, 0, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0260 : BasePool := (.node gPool5p62_pool62_part_0258
    gPool5p62_pool62_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0261 : BasePool := (.node gPool5p62_pool62_part_0257
    gPool5p62_pool62_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0262 : BasePool := (.leaf ⟨((939, -5220, 3852),
    (6300, -195, -1800), (1548, 3960, 4989)), 0, 2, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0263 : BasePool := (.leaf ⟨((-1769, 2350, -5858), (5458,
    3625, -194), (3170, -4930, -2935)), 1, 3, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0264 : BasePool := (.node gPool5p62_pool62_part_0262
    gPool5p62_pool62_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0265 : BasePool := (.leaf ⟨((-5623, 2414, -2350),
    (-3214, -2473, 5150), (1010, 5570, 3305)), 1, 4, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0266 : BasePool := (.leaf ⟨((887, -6190, 1966), (5090,
    1895, 3670), (-4034, 1030, 5063)), 2, 2, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0267 : BasePool := (.node gPool5p62_pool62_part_0265
    gPool5p62_pool62_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0268 : BasePool := (.node gPool5p62_pool62_part_0264
    gPool5p62_pool62_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0269 : BasePool := (.node gPool5p62_pool62_part_0261
    gPool5p62_pool62_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0270 : BasePool := (.leaf ⟨((-313, -866,
    6490), (-6466, 1063, -170), (-1030, -6410, -905)), 4, 4, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0271 : BasePool := (.leaf ⟨((-3017, -5390,
    2194), (-5650, 3305, 350), (-1394, -1730, -6167)), 1, 2, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0272 : BasePool := (.node gPool5p62_pool62_part_0270
    gPool5p62_pool62_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0273 : BasePool := (.leaf ⟨((-2233,
    -3730, -4906), (5950, 55, -2750), (1606, -5390, 3367)), 1, 3, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0274 : BasePool := (.leaf ⟨((-3353, -2030,
    -5254), (2290, 5095, -3430), (5146, -3590, -1897)), 2, 2, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0275 : BasePool := (.node gPool5p62_pool62_part_0273
    gPool5p62_pool62_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0276 : BasePool := (.node gPool5p62_pool62_part_0272
    gPool5p62_pool62_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0277 : BasePool := (.leaf ⟨((-4825, -1234, -4262), (4430,
    -985, -4730), (250, -6362, 1559)), 2, 5, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0278 : BasePool := (.leaf ⟨((-4745, -3386, -2998),
    (-1370,
    -3065, 5630), (-4310, 4702, 1511)), 2, 5, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0279 : BasePool := (.node gPool5p62_pool62_part_0277
    gPool5p62_pool62_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0280 : BasePool := (.leaf ⟨((-5945, -2050, 1850), (2750,
    -4793, 3526), (250, 3974, 5207)), 4, 5, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0281 : BasePool := (.leaf ⟨((1031, 6350, 1258), (-3842,
    -425, 5294), (5210, -1570, 3655)), 2, 2, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0282 : BasePool := (.node gPool5p62_pool62_part_0280
    gPool5p62_pool62_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0283 : BasePool := (.node gPool5p62_pool62_part_0279
    gPool5p62_pool62_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0284 : BasePool := (.node gPool5p62_pool62_part_0276
    gPool5p62_pool62_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0285 : BasePool := (.node gPool5p62_pool62_part_0269
    gPool5p62_pool62_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0286 : BasePool := (.leaf ⟨((-3625, -1342, 5294), (-2350,
    6119, -58), (-4930, -1930,
    -3865)), 1, 5, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0287 : BasePool := (.leaf ⟨((-5705, 3226, 118), (2170,
    3655,
    4990), (2390, 4382, -4249)),
    1, 5, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0288 : BasePool := (.node gPool5p62_pool62_part_0286
    gPool5p62_pool62_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0289 : BasePool := (.leaf ⟨((-1175, 2506, -5942), (4570,
    4585, 1030), (4550, -3958,
    -2569)), 1, 5, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0290 : BasePool := (.leaf ⟨((-5305, 3682, 1126), (3710,
    5401, -182), (-1030, 490,
    -6455)), 4, 5, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0291 : BasePool := (.node gPool5p62_pool62_part_0289
    gPool5p62_pool62_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0292 : BasePool := (.node gPool5p62_pool62_part_0288
    gPool5p62_pool62_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0293 : BasePool := (.leaf ⟨((5255, 898, 3814), (-3890,
    1961,
    4898), (-470,
    -6190, 2105)), 4, 5, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0294 : BasePool := (.leaf ⟨((-4121, 4622, -2150), (4430,
    4615, 1430), (2522, -554,
    -6025)), 3, 1, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0295 : BasePool := (.node gPool5p62_pool62_part_0293
    gPool5p62_pool62_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0296 : BasePool := (.leaf ⟨((-4615, -4622, 554), (4430,
    -4121, 2522), (-1430,
    2150, 6025)), 3, 5, 20, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0297 : BasePool := (.leaf ⟨((-1771, 5428, -3220), (-3772,
    1771, 5060), (5060, 3220,
    2645)), 3, 4, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0298 : BasePool := (.node gPool5p62_pool62_part_0296
    gPool5p62_pool62_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0299 : BasePool := (.node gPool5p62_pool62_part_0295
    gPool5p62_pool62_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0300 : BasePool := (.node gPool5p62_pool62_part_0292
    gPool5p62_pool62_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0301 : BasePool := (.leaf ⟨((455, -2330, 6110), (-4430,
    -4615,
    -1430), (4810, -4030, -1895)), 3, 0, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0302 : BasePool := (.leaf ⟨((-6455, 530, -1010), (-1030,
    -215,
    6470), (490, 6530, 295)), 3, 0, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0303 : BasePool := (.node gPool5p62_pool62_part_0301
    gPool5p62_pool62_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0304 : BasePool := (.leaf ⟨((3655, -5210, 1570), (-1258,
    1031,
    6350), (-5294, -3842, -425)), 1, 1, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0305 : BasePool := (.leaf ⟨((1687, -2390, 5866), (1450,
    6055, 2050),
    (-6166, 770, 2087)), 1, 2, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0306 : BasePool := (.node gPool5p62_pool62_part_0304
    gPool5p62_pool62_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0307 : BasePool := (.node gPool5p62_pool62_part_0303
    gPool5p62_pool62_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0308 : BasePool := (.leaf ⟨((4825, -4430, 250), (-3746,
    -4265,
    -3278), (2378, 2270, -5671)), 1, 2, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0309 : BasePool := (.leaf ⟨((3065, -3430, 4670), (-4934,
    1225,
    4138), (-3038, -5450, -2009)), 1, 2, 19, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0310 : BasePool := (.node gPool5p62_pool62_part_0308
    gPool5p62_pool62_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0311 : BasePool := (.leaf ⟨((743, 5630, -3274), (2350,
    -3305, -5150), (-6074, -590, -2393)), 1, 3, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0312 : BasePool := (.leaf ⟨((-1639, 4802, -4150), (-4670,
    -3815, -2570), (-4298, 2314, 4375)), 1, 4, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0313 : BasePool := (.node gPool5p62_pool62_part_0311
    gPool5p62_pool62_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0314 : BasePool := (.node gPool5p62_pool62_part_0310
    gPool5p62_pool62_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0315 : BasePool := (.node gPool5p62_pool62_part_0307
    gPool5p62_pool62_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0316 : BasePool := (.node gPool5p62_pool62_part_0300
    gPool5p62_pool62_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0317 : BasePool := (.node gPool5p62_pool62_part_0285
    gPool5p62_pool62_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0318 : BasePool := (.leaf ⟨((-775, 6494, -442), (-4930,
    -295, 4310), (4250, 842, 4919)), 1, 6, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0319 : BasePool := (.leaf ⟨((6265, 1498, -1214), (1030,
    -6089, -2198), (-1630, 1910, -6055)), 1, 6, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0320 : BasePool := (.node gPool5p62_pool62_part_0318
    gPool5p62_pool62_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0321 : BasePool := (.leaf ⟨((6281, -142, 1870), (1310,
    -4345, -4730), (1342, 4906, -4135)), 2, 1, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0322 : BasePool := (.leaf ⟨((5959, -338, -2710), (610,
    6505,
    530), (2662, -734, 5945)), 2, 1, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0323 : BasePool := (.node gPool5p62_pool62_part_0321
    gPool5p62_pool62_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0324 : BasePool := (.node gPool5p62_pool62_part_0320
    gPool5p62_pool62_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0325 : BasePool := (.leaf ⟨((4649, -3418, -3110), (170,
    4535, -4730), (4618, 3274, 3305)), 2, 1, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0326 : BasePool := (.leaf ⟨((4535, 4730, -170), (4198,
    -3911, 3170), (2186, -2302, -5735)), 2, 1, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0327 : BasePool := (.node gPool5p62_pool62_part_0325
    gPool5p62_pool62_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0328 : BasePool := (.leaf ⟨((5353, -3746, 530), (-3646,
    -5353, -1010), (1010, 530, -6455)), 2, 1, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0329 : BasePool := (.leaf ⟨((631,
    -6470, 842), (-4342, 215, 4906), (-4870, -1030, -4265)), 2, 3, 20, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0330 : BasePool := (.node gPool5p62_pool62_part_0328
    gPool5p62_pool62_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0331 : BasePool := (.node gPool5p62_pool62_part_0327
    gPool5p62_pool62_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0332 : BasePool := (.node gPool5p62_pool62_part_0324
    gPool5p62_pool62_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0333 : BasePool := (.leaf ⟨((-5465, -2330, -2770),
    (-1258,
    -3481, 5410), (-3394, 5042, 2455)), 2, 4, 2,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0334 : BasePool := (.leaf ⟨((-6439, 302, -1190), (-1070,
    1735, 6230), (602, 6314, -1655)), 2, 4, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0335 : BasePool := (.node gPool5p62_pool62_part_0333
    gPool5p62_pool62_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0336 : BasePool := (.leaf ⟨((4391, 4262, 2350), (4790,
    -4345, -1070), (862, 2434, -6025)), 2, 4, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0337 : BasePool := (.leaf ⟨((1511, -5998, 2170), (-6350,
    -1625, -70), (602, -2086, -6185)), 2, 4, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0338 : BasePool := (.node gPool5p62_pool62_part_0336
    gPool5p62_pool62_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0339 : BasePool := (.node gPool5p62_pool62_part_0335
    gPool5p62_pool62_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0340 : BasePool := (.leaf ⟨((-2935, 5678, -1454), (-4930,
    -3271, -2822), (-3170, -170, 5735)), 2,
    6, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0341 : BasePool := (.leaf ⟨((-185, 5362, -3766), (-4270,
    2759, 4138), (4970, 2570, 3415)), 2, 6, 11,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0342 : BasePool := (.node gPool5p62_pool62_part_0340
    gPool5p62_pool62_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0343 : BasePool := (.leaf ⟨((905, 806, 6442), (170,
    -6505,
    790), (6490, 58, -919)), 2, 6, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0344 : BasePool := (.leaf ⟨((1687, -6334, -50), (-5134,
    -1337, -3850), (3710, 1030, -5305)), 3, 1, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0345 : BasePool := (.node gPool5p62_pool62_part_0343
    gPool5p62_pool62_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0346 : BasePool := (.node gPool5p62_pool62_part_0342
    gPool5p62_pool62_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0347 : BasePool := (.node gPool5p62_pool62_part_0339
    gPool5p62_pool62_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0348 : BasePool := (.node gPool5p62_pool62_part_0332
    gPool5p62_pool62_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0349 : BasePool := (.leaf ⟨((4457, 2290, 4226), (3470,
    2455,
    -4990), (-3326, 5630,
    457)), 3, 2, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0350 : BasePool := (.leaf ⟨((4727, -2750, 3614), (2350,
    5945, 1450), (-3886, 250, 5273)), 3,
    3, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0351 : BasePool := (.node gPool5p62_pool62_part_0349
    gPool5p62_pool62_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0352 : BasePool := (.leaf ⟨((5879, 2878, 350), (-2290,
    5095,
    -3430), (-1778, 2954, 5575)), 3,
    4, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0353 : BasePool := (.leaf ⟨((-6103, 754, 2270), (446,
    -5753,
    3110), (2350, 3050, 5305)), 3, 4, 19,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0354 : BasePool := (.node gPool5p62_pool62_part_0352
    gPool5p62_pool62_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0355 : BasePool := (.node gPool5p62_pool62_part_0351
    gPool5p62_pool62_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0356 : BasePool := (.leaf ⟨((-4345, 4870, -610), (3190,
    2183, -5294), (-3730, -3806,
    -3817)), 3, 6, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0357 : BasePool := (.leaf ⟨((-4105, 70, -5110), (-70,
    6553,
    146), (5110, 146, -4103)), 3,
    6, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0358 : BasePool := (.node gPool5p62_pool62_part_0356
    gPool5p62_pool62_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0359 : BasePool := (.leaf ⟨((-3305, -2710, -4970), (3850,
    3143, -4274), (4150, -5074, 7)), 3,
    6, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0360 : BasePool := (.leaf ⟨((5063, 334, 4150), (2834,
    -5063,
    -3050), (3050, 4150, -4055)), 4, 1, 11,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0361 : BasePool := (.node gPool5p62_pool62_part_0359
    gPool5p62_pool62_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0362 : BasePool := (.node gPool5p62_pool62_part_0358
    gPool5p62_pool62_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0363 : BasePool := (.node gPool5p62_pool62_part_0355
    gPool5p62_pool62_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0364 : BasePool := (.leaf ⟨((-4727, -3886, -2350),
    (-3614,
    5273, -1450), (2750, 250,
    -5945)), 4, 1, 20, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0365 : BasePool := (.leaf ⟨((-2585, 4730, -3730), (5654,
    505, -3278), (-2078, -4510,
    -4279)), 4, 2, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0366 : BasePool := (.node gPool5p62_pool62_part_0364
    gPool5p62_pool62_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0367 : BasePool := (.leaf ⟨((5095, 530, -4090), (226,
    6455,
    1118), (4118, -1010,
    4999)), 4, 2, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0368 : BasePool := (.leaf ⟨((3193, -4510, -3526), (-4510,
    505, -4730), (3526, 4730,
    -2857)), 4, 2, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0369 : BasePool := (.node gPool5p62_pool62_part_0367
    gPool5p62_pool62_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0370 : BasePool := (.node gPool5p62_pool62_part_0366
    gPool5p62_pool62_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0371 : BasePool := (.leaf ⟨((-4265, 3278, 3746), (-2270,
    -5671, 2378),
    (4430, 250, 4825)), 4, 6, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0372 : BasePool := (.leaf ⟨((6455, -530, -1010), (1010,
    5353, 3646), (530,
    -3746, 5353)), 4, 6, 19, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0373 : BasePool := (.node gPool5p62_pool62_part_0371
    gPool5p62_pool62_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0374 : BasePool := (.leaf ⟨((1063, -170, 6466), (-6410,
    -905, 1030), (866,
    -6490, -313)), 1, 3, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0375 : BasePool := (.leaf ⟨((-1975, 6250, -70), (-3898,
    -1289, -5110), (-4886,
    -1498, 4105)), 3, 1, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0376 : BasePool := (.node gPool5p62_pool62_part_0374
    gPool5p62_pool62_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0377 : BasePool := (.node gPool5p62_pool62_part_0373
    gPool5p62_pool62_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0378 : BasePool := (.node gPool5p62_pool62_part_0370
    gPool5p62_pool62_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0379 : BasePool := (.node gPool5p62_pool62_part_0363
    gPool5p62_pool62_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0380 : BasePool := (.node gPool5p62_pool62_part_0348
    gPool5p62_pool62_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0381 : BasePool := (.node gPool5p62_pool62_part_0317
    gPool5p62_pool62_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0382 : BasePool := (.leaf ⟨((-6439,
    -1190, 302), (602, -1655, 6314), (-1070, 6230, 1735)), 3, 3, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0383 : BasePool := (.leaf ⟨((2105, -4670,
    -4090), (-5294, 905, -3758), (3242, 4510, -3481)), 3, 3, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0384 : BasePool := (.node gPool5p62_pool62_part_0382
    gPool5p62_pool62_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0385 : BasePool := (.leaf ⟨((-3481,
    -4090, 3758), (3242, 2105, 5294), (-4510, 4670, 905)), 1, 3, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0386 : BasePool := (.leaf ⟨((-425, -1570,
    -6350), (-5294, -3655, 1258), (-3842, 5210, -1031)), 3, 2, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0387 : BasePool := (.node gPool5p62_pool62_part_0385
    gPool5p62_pool62_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0388 : BasePool := (.node gPool5p62_pool62_part_0384
    gPool5p62_pool62_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0389 : BasePool := (.leaf ⟨((-2875, -3680, 4600), (5888,
    -1955, 2116), (184, 5060, 4163)), 4, 3, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0390 : BasePool := (.leaf ⟨((1225,
    2150, -6070), (-1070, -6025, -2350), (-6350, 1430, -775)), 4, 0, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0391 : BasePool := (.node gPool5p62_pool62_part_0389
    gPool5p62_pool62_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0392 : BasePool := (.leaf ⟨((-2115, 4920, 3780), (1944,
    -3267, 5340), (5892, 2844, -405)), 0, 4, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0393 : BasePool := (.leaf ⟨((2455, -1030, 5990), (-5914,
    -1895, 2098), (1402, -6190, -1639)), 4, 2, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0394 : BasePool := (.node gPool5p62_pool62_part_0392
    gPool5p62_pool62_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0395 : BasePool := (.node gPool5p62_pool62_part_0391
    gPool5p62_pool62_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0396 : BasePool := (.node gPool5p62_pool62_part_0388
    gPool5p62_pool62_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0397 : BasePool := (.leaf ⟨((4585, -370, 4670), (4274,
    -2345, -4382), (1918, 6110, -1399)), 4, 3,
    14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0398 : BasePool := (.leaf ⟨((-3337, -5090, 2434), (-4670,
    905, -4510), (3166, -4030, -4087)), 4, 2, 9,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0399 : BasePool := (.node gPool5p62_pool62_part_0397
    gPool5p62_pool62_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0400 : BasePool := (.leaf ⟨((4395, 2772, -3996), (-180,
    5475, 3600), (4860, -2304, 3747)), 0, 6, 6,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0401 : BasePool := (.leaf ⟨((-3529, 1778, -5230), (1630,
    6265, 1030), (5278, -746, -3815)), 1, 1, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0402 : BasePool := (.node gPool5p62_pool62_part_0400
    gPool5p62_pool62_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0403 : BasePool := (.node gPool5p62_pool62_part_0399
    gPool5p62_pool62_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0404 : BasePool := (.leaf ⟨((-5095, 1370, 3890), (1654,
    -4985, 3922), (3778, 4030, 3529)), 1, 2,
    17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0405 : BasePool := (.leaf ⟨((3655, 1870, 5110), (-686,
    6265,
    -1802), (-5398, 470, 3689)), 1, 3, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0406 : BasePool := (.node gPool5p62_pool62_part_0404
    gPool5p62_pool62_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0407 : BasePool := (.leaf ⟨((-3353, 2030, 5254), (-2290,
    5095, -3430), (-5146, -3590, -1897)), 3, 3, 3,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0408 : BasePool := (.leaf ⟨((2951, -5390, -2282), (-1918,
    -3305, 5326), (-5530, -1730, -3065)), 4, 2, 2,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0409 : BasePool := (.node gPool5p62_pool62_part_0407
    gPool5p62_pool62_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0410 : BasePool := (.node gPool5p62_pool62_part_0406
    gPool5p62_pool62_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0411 : BasePool := (.node gPool5p62_pool62_part_0403
    gPool5p62_pool62_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0412 : BasePool := (.node gPool5p62_pool62_part_0396
    gPool5p62_pool62_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0413 : BasePool := (.leaf ⟨((569, -6530, -58), (3058,
    215,
    5794), (-5770,
    -530, 3065)), 3, 2, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0414 : BasePool := (.leaf ⟨((-4151, 4670, -1982), (-3682,
    -4535, -2974), (-3490, -770,
    5495)), 3, 3, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0415 : BasePool := (.node gPool5p62_pool62_part_0413
    gPool5p62_pool62_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0416 : BasePool := (.leaf ⟨((-3929, -2578, 4570), (5230,
    -1465, 3670), (-422,
    5846, 2935)), 3, 4, 19, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0417 : BasePool := (.leaf ⟨((-3943, -3410, -3974), (1070,
    4345, -4790), (5126,
    -3530, -2057)), 4, 2, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0418 : BasePool := (.node gPool5p62_pool62_part_0416
    gPool5p62_pool62_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0419 : BasePool := (.node gPool5p62_pool62_part_0415
    gPool5p62_pool62_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0420 : BasePool := (.leaf ⟨((-1349, 1520, -6232), (-5168,
    3515,
    1976), (3800, 5320, 475)), 4, 2, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0421 : BasePool := (.leaf ⟨((3325, -4712, 3116), (-3800,
    -4541, -2812),
    (4180, -380, -5035)), 2, 6, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0422 : BasePool := (.node gPool5p62_pool62_part_0420
    gPool5p62_pool62_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0423 : BasePool := (.leaf ⟨((-2261, 5548, 2660), (1900,
    3325, -5320),
    (-5852, -1064, -2755)), 2, 4, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0424 : BasePool := (.leaf ⟨((2493, -5124, 3240), (-4860,
    405, 4380),
    (-3624, -4068, -3645)), 0, 4, 19, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0425 : BasePool := (.node gPool5p62_pool62_part_0423
    gPool5p62_pool62_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0426 : BasePool := (.node gPool5p62_pool62_part_0422
    gPool5p62_pool62_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0427 : BasePool := (.node gPool5p62_pool62_part_0419
    gPool5p62_pool62_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0428 : BasePool := (.leaf ⟨((7, -4970, -4274),
    (4150, -3305, 3850), (-5074, -2710, 3143)), 1, 2, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0429 : BasePool := (.leaf ⟨((-2569, -1030, 5942),
    (-3958, -4585, -2506), (4550, -4570, 1175)), 1, 3, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0430 : BasePool := (.node gPool5p62_pool62_part_0428
    gPool5p62_pool62_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0431 : BasePool := (.leaf ⟨((-3577, 2510,
    4886), (3170, 5705, -610), (-4486, 2030, -4327)), 1, 3, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0432 : BasePool := (.leaf ⟨((-4681, 3590, 2858),
    (1958, 5255, -3394), (-4150, -1570, -4825)), 1, 3, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0433 : BasePool := (.node gPool5p62_pool62_part_0431
    gPool5p62_pool62_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0434 : BasePool := (.node gPool5p62_pool62_part_0430
    gPool5p62_pool62_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0435 : BasePool := (.leaf ⟨((-5143,
    -526, -4030), (2974, 3943, -4310), (2770, -5210, -2855)), 1, 4, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0436 : BasePool := (.leaf ⟨((-5735, 3130,
    -530), (2038, 2791, -5570), (-2434, -5038, -3415)), 1, 4, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0437 : BasePool := (.node gPool5p62_pool62_part_0435
    gPool5p62_pool62_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0438 : BasePool := (.leaf ⟨((2665,
    -5882, 1126), (-1370, 601, 6382), (-5830, -2830, -985)), 1, 6, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0439 : BasePool := (.leaf ⟨((-2935, 5846,
    422), (3670, 1465, 5230), (4570, 2578, -3929)), 1, 6, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0440 : BasePool := (.node gPool5p62_pool62_part_0438
    gPool5p62_pool62_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0441 : BasePool := (.node gPool5p62_pool62_part_0437
    gPool5p62_pool62_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0442 : BasePool := (.node gPool5p62_pool62_part_0434
    gPool5p62_pool62_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0443 : BasePool := (.node gPool5p62_pool62_part_0427
    gPool5p62_pool62_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0444 : BasePool := (.node gPool5p62_pool62_part_0412
    gPool5p62_pool62_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0445 : BasePool := (.leaf ⟨((-4871, -1778, 4010), (2050,
    4375, 4430), (-3878, 4546, -2695)), 2, 1, 13,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0446 : BasePool := (.leaf ⟨((4615, -4430, 1430), (-4622,
    -4121, 2150), (-554, -2522, -6025)), 2, 1, 15,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0447 : BasePool := (.node gPool5p62_pool62_part_0445
    gPool5p62_pool62_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0448 : BasePool := (.leaf ⟨((-3065, -1370, 5630), (-3386,
    -4745, -2998), (4702, -4310, 1511)), 2, 2,
    4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0449 : BasePool := (.leaf ⟨((3815, 2570, -4670), (-2314,
    -4375, -4298), (-4802, 4150, -1639)), 2, 3, 4,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0450 : BasePool := (.node gPool5p62_pool62_part_0448
    gPool5p62_pool62_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0451 : BasePool := (.node gPool5p62_pool62_part_0447
    gPool5p62_pool62_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0452 : BasePool := (.leaf ⟨((1927, -1850, -5986), (2570,
    5945, -1010), (5714, -2050, 2473)),
    2, 3, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0453 : BasePool := (.leaf ⟨((-5735, -170, 3170), (-2822,
    3271, -4930), (-1454, -5678, -2935)), 2,
    4, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0454 : BasePool := (.node gPool5p62_pool62_part_0452
    gPool5p62_pool62_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0455 : BasePool := (.leaf ⟨((-4345, 4010, 2830), (2998,
    5161, -2710), (-3886, -502, -5255)),
    2, 4, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0456 : BasePool := (.leaf ⟨((2455, -5630, -2290), (4990,
    457, 4226), (-3470, -3326, 4457)), 2, 5,
    18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0457 : BasePool := (.node gPool5p62_pool62_part_0455
    gPool5p62_pool62_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0458 : BasePool := (.node gPool5p62_pool62_part_0454
    gPool5p62_pool62_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0459 : BasePool := (.node gPool5p62_pool62_part_0451
    gPool5p62_pool62_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0460 : BasePool := (.leaf ⟨((4745, -2998, -3386), (4310,
    1511, 4702), (-1370,
    -5630, 3065)), 2, 6, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0461 : BasePool := (.leaf ⟨((-55, 5390, 3730), (-2750,
    3367,
    -4906), (-5950, -1606,
    2233)), 2, 6, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0462 : BasePool := (.node gPool5p62_pool62_part_0460
    gPool5p62_pool62_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0463 : BasePool := (.leaf ⟨((1975, -5042, -3694), (-6050,
    -569, -2458), (1570,
    4150, -4825)), 2, 6, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0464 : BasePool := (.leaf ⟨((5047, -4054, 1030), (-4154,
    -5047, 490), (490, -1030,
    -6455)), 3, 1, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0465 : BasePool := (.node gPool5p62_pool62_part_0463
    gPool5p62_pool62_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0466 : BasePool := (.node gPool5p62_pool62_part_0462
    gPool5p62_pool62_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0467 : BasePool := (.leaf ⟨((5161, 2330, -3302), (-3802,
    4615, -2686),
    (1370, 4030, 4985)), 3, 2, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0468 : BasePool := (.leaf ⟨((-4937, -3130, -2966),
    (-1910,
    -2455, 5770),
    (-3866, 5210, 937)), 3, 2, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0469 : BasePool := (.node gPool5p62_pool62_part_0467
    gPool5p62_pool62_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0470 : BasePool := (.leaf ⟨((-2233, 5950, -1606), (-3730,
    55, 5390),
    (4906, 2750, 3367)), 3, 3, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0471 : BasePool := (.leaf ⟨((697, -5110, -4046), (2170,
    -3655, 4990), (-6146,
    -1870, 1303)), 3, 3, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0472 : BasePool := (.node gPool5p62_pool62_part_0470
    gPool5p62_pool62_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0473 : BasePool := (.node gPool5p62_pool62_part_0469
    gPool5p62_pool62_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0474 : BasePool := (.node gPool5p62_pool62_part_0466
    gPool5p62_pool62_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0475 : BasePool := (.node gPool5p62_pool62_part_0459
    gPool5p62_pool62_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0476 : BasePool := (.leaf ⟨((2455, -6070, 310),
    (-2666, -775, 5938), (-5462, -2350, -2759)), 3, 3, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0477 : BasePool := (.leaf ⟨((695, -6110, 2270), (4702,
    -1111, -4430), (4514, 2098, 4265)), 3, 4, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0478 : BasePool := (.node gPool5p62_pool62_part_0476
    gPool5p62_pool62_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0479 : BasePool := (.leaf ⟨((-1063, -866, 6410), (6466,
    -313, 1030), (170, 6490, 905)), 3, 4, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0480 : BasePool := (.leaf ⟨((-4745, 1490, 4270), (910,
    6377,
    -1214), (-4430, -286, -4823)), 3, 5, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0481 : BasePool := (.node gPool5p62_pool62_part_0479
    gPool5p62_pool62_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0482 : BasePool := (.node gPool5p62_pool62_part_0478
    gPool5p62_pool62_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0483 : BasePool := (.leaf ⟨((-775, 6358, 1394),
    (-4250, 569, -4958), (-4930, -1490, 4055)), 3, 5, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0484 : BasePool := (.leaf ⟨((4535, -2186, -4198),
    (-170, 5735, -3170), (4730, 2302, 3911)), 3, 5, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0485 : BasePool := (.node gPool5p62_pool62_part_0483
    gPool5p62_pool62_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0486 : BasePool := (.leaf ⟨((-905, 6278, 1654),
    (-6410, -1129, 778), (1030, -1510, 6295)), 3, 5, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0487 : BasePool := (.leaf ⟨((-6505, -806, -58), (-170,
    905, 6490), (-790, 6442, -919)), 3, 5, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0488 : BasePool := (.node gPool5p62_pool62_part_0486
    gPool5p62_pool62_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0489 : BasePool := (.node gPool5p62_pool62_part_0485
    gPool5p62_pool62_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0490 : BasePool := (.node gPool5p62_pool62_part_0482
    gPool5p62_pool62_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0491 : BasePool := (.leaf ⟨((2695, -4546,
    -3878), (-4430, -4375, 2050), (-4010, 1778, -4871)), 3, 5, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0492 : BasePool := (.leaf ⟨((-55, -5390,
    -3730), (2750, 3367, -4906), (5950, -1606, 2233)), 3, 6, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0493 : BasePool := (.node gPool5p62_pool62_part_0491
    gPool5p62_pool62_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0494 : BasePool := (.leaf ⟨((-2473,
    5986, -1010), (5714, 1927, -2570), (-2050, -1850, -5945)), 4, 1, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0495 : BasePool := (.leaf ⟨((-3529, 5278,
    1630), (5230, 3815, -1030), (-1778, 746, -6265)), 4, 1, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0496 : BasePool := (.node gPool5p62_pool62_part_0494
    gPool5p62_pool62_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0497 : BasePool := (.node gPool5p62_pool62_part_0493
    gPool5p62_pool62_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0498 : BasePool := (.leaf ⟨((4999, 2882, 3110), (-4030,
    1735, 4870), (1318, -5626, 3095)), 4, 1, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0499 : BasePool := (.leaf ⟨((3815,
    -5330, 70), (1282, 1001, 6350), (-5174, -3682, 1625)), 4, 1, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0500 : BasePool := (.node gPool5p62_pool62_part_0498
    gPool5p62_pool62_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0501 : BasePool := (.leaf ⟨((2057,
    -3974, -4790), (-5126, -3943, 1070), (-3530, 3410, -4345)), 4, 1, 20, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0502 : BasePool := (.leaf ⟨((3529,
    -3922, 3890), (-4030, -4985, -1370), (3778, -1654, -5095)), 4, 4, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0503 : BasePool := (.node gPool5p62_pool62_part_0501
    gPool5p62_pool62_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0504 : BasePool := (.node gPool5p62_pool62_part_0500
    gPool5p62_pool62_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0505 : BasePool := (.node gPool5p62_pool62_part_0497
    gPool5p62_pool62_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0506 : BasePool := (.node gPool5p62_pool62_part_0490
    gPool5p62_pool62_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0507 : BasePool := (.node gPool5p62_pool62_part_0475
    gPool5p62_pool62_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0508 : BasePool := (.node gPool5p62_pool62_part_0444
    gPool5p62_pool62_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0509 : BasePool := (.node gPool5p62_pool62_part_0381
    gPool5p62_pool62_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p62_pool62_part_0510 : BasePool := (.node gPool5p62_pool62_part_0254
    gPool5p62_pool62_part_0509)

/-- Generated certificate root. -/
noncomputable def pool62 : BasePool := gPool5p62_pool62_part_0510

theorem pool62_ok : poolValid 19 23 dirs19 dirs23 pool62 = true := by
  decide +kernel

end Sun273568.Quad.Geo5
