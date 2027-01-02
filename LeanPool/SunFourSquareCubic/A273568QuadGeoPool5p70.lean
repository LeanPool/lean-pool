/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable5

/-! # Quad Geo Pool5p70 -/

@[expose] public section

namespace Sun273568.Quad.Geo5
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool70` for the quad geo pool5p70 case. -/
noncomputable abbrev gPool5p70_pool70Part0000 : BasePool := (.leaf ⟨((2297, -1346, -5990), (-5854,
    1447, -2570), (1850, 6250, -695)), 4, 4, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0001 : BasePool := (.leaf ⟨((1895, -1430, -6110), (1430,
    6313,
    -1034), (6110, -1034, 2137)), 4, 6, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0002 : BasePool := (.node gPool5p70_pool70Part0000
    gPool5p70_pool70Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0003 : BasePool := (.leaf ⟨((1063, 170, -6466), (6410,
    -905,
    1030), (-866, -6490, -313)), 4, 2, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0004 : BasePool := (.leaf ⟨((1735, -4030, -4870), (2882,
    4999, -3110),
    (5626, -1318, 3095)), 4, 4, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0005 : BasePool := (.node gPool5p70_pool70Part0003
    gPool5p70_pool70Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0006 : BasePool := (.node gPool5p70_pool70Part0002
    gPool5p70_pool70Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0007 : BasePool := (.leaf ⟨((-5063, 1030, -4034), (3670,
    -1895, -5090), (-1966, -6190, 887)), 1, 2, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0008 : BasePool := (.leaf ⟨((6215, -1906, 842), (-1570,
    -6025,
    -2050), (1370, 1742, -6169)), 1, 5, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0009 : BasePool := (.node gPool5p70_pool70Part0007
    gPool5p70_pool70Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0010 : BasePool := (.leaf ⟨((-6263, -50, 1934), (-1490,
    -4055, -4930), (1234, -5150, 3863)), 2, 3, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0011 : BasePool := (.leaf ⟨((5095, -3778, -1654), (3890,
    3529,
    3922), (-1370, -4030, 4985)), 4, 5, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0012 : BasePool := (.node gPool5p70_pool70Part0010
    gPool5p70_pool70Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0013 : BasePool := (.node gPool5p70_pool70Part0009
    gPool5p70_pool70Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0014 : BasePool := (.node gPool5p70_pool70Part0006
    gPool5p70_pool70Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0015 : BasePool := (.leaf ⟨((-3689, 5398,
    -470), (-5110, -3655, -1870), (-1802, -686, 6265)), 1, 1, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0016 : BasePool := (.leaf ⟨((3065, 1370, 5630),
    (-3386, -4745, 2998), (4702, -4310, -1511)), 1, 3, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0017 : BasePool := (.node gPool5p70_pool70Part0015
    gPool5p70_pool70Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0018 : BasePool := (.leaf ⟨((601, -6518, 350),
    (-1190, -455, -6430), (6418, 526, -1225)), 2, 4, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0019 : BasePool := (.leaf ⟨((6551, 218, -70), (-70,
    3815, 5330), (218, -5326, 3815)), 1, 1, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0020 : BasePool := (.node gPool5p70_pool70Part0018
    gPool5p70_pool70Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0021 : BasePool := (.node gPool5p70_pool70Part0017
    gPool5p70_pool70Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0022 : BasePool := (.leaf ⟨((-1897, 5146, -3590),
    (-5254, -3353, -2030), (-3430, 2290, 5095)), 4, 4, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0023 : BasePool := (.leaf ⟨((-3319, -2890, -4858),
    (5558, -2695, -2194), (-1030, -5230, 3815)), 1, 3, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0024 : BasePool := (.node gPool5p70_pool70Part0022
    gPool5p70_pool70Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0025 : BasePool := (.leaf ⟨((-2329, 1910,
    5822), (5878, 2455, 1546), (-1730, 5770, -2585)), 1, 3, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0026 : BasePool := (.leaf ⟨((4937, -4090, -1366),
    (-4310, -4745, -1370), (-134, 1930, -6263)), 1, 3, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0027 : BasePool := (.node gPool5p70_pool70Part0025
    gPool5p70_pool70Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0028 : BasePool := (.node gPool5p70_pool70Part0024
    gPool5p70_pool70Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0029 : BasePool := (.node gPool5p70_pool70Part0021
    gPool5p70_pool70Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0030 : BasePool := (.node gPool5p70_pool70Part0014
    gPool5p70_pool70Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0031 : BasePool := (.leaf ⟨((-2455, -4174, 4418), (4670,
    -4345, -1510), (3890, 2582, 4601)), 1, 5, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0032 : BasePool := (.leaf ⟨((-1097, 4954, -4150), (5654,
    -1303, -3050), (-3130, -4090, -4055)), 2, 1, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0033 : BasePool := (.node gPool5p70_pool70Part0031
    gPool5p70_pool70Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0034 : BasePool := (.leaf ⟨((2855, 4310, 4030), (4118,
    1751,
    -4790), (-4226, 4618, -1945)), 2, 4, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0035 : BasePool := (.leaf ⟨((-295, -4930, -4310), (1010,
    -4297, 4846), (-6470, -446, 953)), 2, 6, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0036 : BasePool := (.node gPool5p70_pool70Part0034
    gPool5p70_pool70Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0037 : BasePool := (.node gPool5p70_pool70Part0033
    gPool5p70_pool70Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0038 : BasePool := (.leaf ⟨((649, 5990, -2582), (6518,
    -695,
    26), (-250, -2570, -6025)), 3, 3, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0039 : BasePool := (.leaf ⟨((-2585, 3578, 4846), (-4730,
    -4471, 778), (3730, -3190, 4345)), 3, 6, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0040 : BasePool := (.node gPool5p70_pool70Part0038
    gPool5p70_pool70Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0041 : BasePool := (.leaf ⟨((-5353, -3254, 1930), (-3754,
    4153, -3410), (470, -3890, -5255)), 4, 1, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0042 : BasePool := (.leaf ⟨((-3017, 5390, -2194), (5650,
    3305, 350), (1394, -1730, -6167)), 4, 3, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0043 : BasePool := (.node gPool5p70_pool70Part0041
    gPool5p70_pool70Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0044 : BasePool := (.node gPool5p70_pool70Part0040
    gPool5p70_pool70Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0045 : BasePool := (.node gPool5p70_pool70Part0037
    gPool5p70_pool70Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0046 : BasePool := (.leaf ⟨((-6263, -1366, 1370), (-134,
    4937, 4310), (-1930, 4090, -4745)), 4, 4,
    9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0047 : BasePool := (.leaf ⟨((7, 4274, 4970), (-5074,
    -3143,
    2710), (4150, -3850, 3305)), 4, 4, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0048 : BasePool := (.node gPool5p70_pool70Part0046
    gPool5p70_pool70Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0049 : BasePool := (.leaf ⟨((4105, -3262, -3934), (4690,
    4409, 1238), (2030, -3590, 5095)), 4, 6, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0050 : BasePool := (.leaf ⟨((1175, 6382, -926), (3250,
    -1399, -5518), (-5570, 530, -3415)), 4, 6, 20, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0051 : BasePool := (.node gPool5p70_pool70Part0049
    gPool5p70_pool70Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0052 : BasePool := (.node gPool5p70_pool70Part0048
    gPool5p70_pool70Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0053 : BasePool := (.leaf ⟨((-3751, 1430, -5182), (4282,
    4615, -1826), (3250, -4430, -3575)), 1, 3,
    12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0054 : BasePool := (.leaf ⟨((985, -3586, 5398), (-2270,
    -5305, -3110), (6070, -1402, -2039)), 3, 6, 19,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0055 : BasePool := (.node gPool5p70_pool70Part0053
    gPool5p70_pool70Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0056 : BasePool := (.leaf ⟨((2183, 5294, 3190), (-3806,
    3817, -3730), (-4870, -610, 4345)), 2, 1, 3,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0057 : BasePool := (.leaf ⟨((55, -6410, 1370), (250,
    -1367,
    -6406), (6550, 106, 233)), 2, 5, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0058 : BasePool := (.node gPool5p70_pool70Part0056
    gPool5p70_pool70Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0059 : BasePool := (.node gPool5p70_pool70Part0055
    gPool5p70_pool70Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0060 : BasePool := (.node gPool5p70_pool70Part0052
    gPool5p70_pool70Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0061 : BasePool := (.node gPool5p70_pool70Part0045
    gPool5p70_pool70Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0062 : BasePool := (.node gPool5p70_pool70Part0030
    gPool5p70_pool70Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0063 : BasePool := (.leaf ⟨((6215, 470, 2030), (154,
    6265,
    -1922), (-2078,
    1870, 5929)), 1, 3, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0064 : BasePool := (.leaf ⟨((-3655, -2690, -4730), (4562,
    1591, -4430), (2966,
    -5762, 985)), 4, 1, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0065 : BasePool := (.node gPool5p70_pool70Part0063
    gPool5p70_pool70Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0066 : BasePool := (.leaf ⟨((-2473, -3214, 5150), (2414,
    -5623, -2350),
    (5570, 1010, 3305)), 1, 1, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0067 : BasePool := (.leaf ⟨((-2455, 3470, -4990), (-6046,
    -1945, 1622), (-622,
    5210, 3929)), 1, 2, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0068 : BasePool := (.node gPool5p70_pool70Part0066
    gPool5p70_pool70Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0069 : BasePool := (.node gPool5p70_pool70Part0065
    gPool5p70_pool70Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0070 : BasePool := (.leaf ⟨((5161, 4030, -302), (-2402,
    2665,
    -5486), (-3250, 4430, 3575)), 1, 2, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0071 : BasePool := (.leaf ⟨((-6265, -1630, -1030),
    (-1214,
    6055,
    -2198), (1498, -1910, -6089)), 1, 3, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0072 : BasePool := (.node gPool5p70_pool70Part0070
    gPool5p70_pool70Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0073 : BasePool := (.leaf ⟨((1625, -6286, 902), (4430,
    455,
    -4810), (4550, 1802, 4361)), 1, 5, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0074 : BasePool := (.leaf ⟨((985, 4954, -4178), (6070,
    775,
    2350),
    (2270, -4222, -4471)), 1, 5, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0075 : BasePool := (.node gPool5p70_pool70Part0073
    gPool5p70_pool70Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0076 : BasePool := (.node gPool5p70_pool70Part0072
    gPool5p70_pool70Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0077 : BasePool := (.node gPool5p70_pool70Part0069
    gPool5p70_pool70Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0078 : BasePool := (.leaf ⟨((-1895, -2522, 5746),
    (4810, 3271, 3022), (-4030, 5090, 905)), 1, 6, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0079 : BasePool := (.leaf ⟨((-4583, -4670, -394), (-1630,
    2105, -5990), (4394, -4090, -2633)), 2, 2, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0080 : BasePool := (.node gPool5p70_pool70Part0078
    gPool5p70_pool70Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0081 : BasePool := (.leaf ⟨((-4681, -4150, -1958),
    (2858, -4825, 3394), (-3590, 1570, 5255)), 2, 2, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0082 : BasePool := (.leaf ⟨((4087, 4690, 2066), (-4270,
    1655, 4690), (2834, -4270, 4087)), 2, 2, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0083 : BasePool := (.node gPool5p70_pool70Part0081
    gPool5p70_pool70Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0084 : BasePool := (.node gPool5p70_pool70Part0080
    gPool5p70_pool70Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0085 : BasePool := (.leaf ⟨((-2105, -4898,
    -3814), (-6190, 1961, 898), (470, 3890, -5255)), 2, 5, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0086 : BasePool := (.leaf ⟨((-905, -6278, -1654),
    (6410, -1129, 778), (-1030, -1510, 6295)), 2, 5, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0087 : BasePool := (.node gPool5p70_pool70Part0085
    gPool5p70_pool70Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0088 : BasePool := (.leaf ⟨((-4615, 4622, -554),
    (-4430, -4121, 2522), (1430, 2150, 6025)), 2, 5, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0089 : BasePool := (.leaf ⟨((-905, 4510, 4670), (-4030,
    -4087, 3166), (5090, -2434, 3337)), 2, 6, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0090 : BasePool := (.node gPool5p70_pool70Part0088
    gPool5p70_pool70Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0091 : BasePool := (.node gPool5p70_pool70Part0087
    gPool5p70_pool70Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0092 : BasePool := (.node gPool5p70_pool70Part0084
    gPool5p70_pool70Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0093 : BasePool := (.node gPool5p70_pool70Part0077
    gPool5p70_pool70Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0094 : BasePool := (.leaf ⟨((-3319, 2890, -4858), (-5558,
    -2695, 2194), (-1030, 5230, 3815)), 3, 3, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0095 : BasePool := (.leaf ⟨((1655, 5698, 2786), (4690,
    839,
    -4502), (-4270, 3130, -3865)), 3, 6, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0096 : BasePool := (.node gPool5p70_pool70Part0094
    gPool5p70_pool70Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0097 : BasePool := (.leaf ⟨((-1735, 5626, -2882), (-4870,
    -3095, -3110), (-4030, 1318, 4999)), 4, 5, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0098 : BasePool := (.leaf ⟨((-5801, 1282, -2770), (2290,
    -2105, -5770), (-2018, -6074, 1415)), 2, 1, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0099 : BasePool := (.node gPool5p70_pool70Part0097
    gPool5p70_pool70Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0100 : BasePool := (.node gPool5p70_pool70Part0096
    gPool5p70_pool70Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0101 : BasePool := (.leaf ⟨((5255, 3890, -470), (898,
    -1961,
    -6190), (-3814, 4898, -2105)), 2, 1, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0102 : BasePool := (.leaf ⟨((-3065, -4474, 3682), (5530,
    -1015, 3370), (-1730, 4682, 4249)), 3, 6, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0103 : BasePool := (.node gPool5p70_pool70Part0101
    gPool5p70_pool70Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0104 : BasePool := (.leaf ⟨((4745, 4310, 1370), (4090,
    -4937, 1366), (1930, -134, -6263)), 1, 6, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0105 : BasePool := (.leaf ⟨((4153, 3890, -3254), (3410,
    -5255, -1930), (-3754, -470, -5353)), 3, 3, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0106 : BasePool := (.node gPool5p70_pool70Part0104
    gPool5p70_pool70Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0107 : BasePool := (.node gPool5p70_pool70Part0103
    gPool5p70_pool70Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0108 : BasePool := (.node gPool5p70_pool70Part0100
    gPool5p70_pool70Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0109 : BasePool := (.leaf ⟨((889, 5810, -2902), (5902,
    -1945, -2086), (-2710, -2330,
    -5495)), 4, 3, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0110 : BasePool := (.leaf ⟨((5095, -3590, -2030), (-3430,
    -1897, -5254), (2290, 5146,
    -3353)), 1, 6, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0111 : BasePool := (.node gPool5p70_pool70Part0109
    gPool5p70_pool70Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0112 : BasePool := (.leaf ⟨((-1609, -2662, 5770), (5210,
    2855, 2770), (-3638,
    5266, 1415)), 2, 1, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0113 : BasePool := (.leaf ⟨((1289, -1498, 6250), (-5110,
    -4105, 70), (3898, -4886,
    -1975)), 2, 1, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0114 : BasePool := (.node gPool5p70_pool70Part0112
    gPool5p70_pool70Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0115 : BasePool := (.node gPool5p70_pool70Part0111
    gPool5p70_pool70Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0116 : BasePool := (.leaf ⟨((887, 6190, -1966), (-5090,
    1895, 3670), (4034,
    1030, 5063)), 3, 3, 20, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0117 : BasePool := (.leaf ⟨((4345, -4570, 1790), (4010,
    1927, -4814), (2830, 4286,
    4073)), 4, 5, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0118 : BasePool := (.node gPool5p70_pool70Part0116
    gPool5p70_pool70Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0119 : BasePool := (.leaf ⟨((4345, -4174, 2582), (4670,
    2455, -3890), (1510, 4418,
    4601)), 4, 6, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0120 : BasePool := (.leaf ⟨((3305, -2906, 4858), (5530,
    455,
    -3490), (1210, 5858, 2681)),
    4, 6, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0121 : BasePool := (.node gPool5p70_pool70Part0119
    gPool5p70_pool70Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0122 : BasePool := (.node gPool5p70_pool70Part0118
    gPool5p70_pool70Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0123 : BasePool := (.node gPool5p70_pool70Part0115
    gPool5p70_pool70Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0124 : BasePool := (.node gPool5p70_pool70Part0108
    gPool5p70_pool70Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0125 : BasePool := (.node gPool5p70_pool70Part0093
    gPool5p70_pool70Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0126 : BasePool := (.node gPool5p70_pool70Part0062
    gPool5p70_pool70Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0127 : BasePool := (.leaf ⟨((-3305, 3850, 4150),
    (-2710, 3143, -5074), (-4970, -4274, 7)), 1, 6, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0128 : BasePool := (.leaf ⟨((775, -6070, 2350), (-4954,
    985, 4178), (-4222, -2270, -4471)), 3, 2, 20, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0129 : BasePool := (.node gPool5p70_pool70Part0127
    gPool5p70_pool70Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0130 : BasePool := (.leaf ⟨((-5815, 2830, 1070), (-706,
    985, -6442), (-2942, -5830, -569)), 3, 3, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0131 : BasePool := (.leaf ⟨((-569, 1070, 6442), (2942,
    5815,
    -706), (-5830, 2830, -985)), 3, 3, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0132 : BasePool := (.node gPool5p70_pool70Part0130
    gPool5p70_pool70Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0133 : BasePool := (.node gPool5p70_pool70Part0129
    gPool5p70_pool70Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0134 : BasePool := (.leaf ⟨((919, -6490, 58), (-6442,
    -905, 806), (-790, -170, -6505)), 3, 3, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0135 : BasePool := (.leaf ⟨((3337, -3166, -4670), (-2434,
    4087,
    -4510), (5090, 4030, 905)), 3, 4, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0136 : BasePool := (.node gPool5p70_pool70Part0134
    gPool5p70_pool70Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0137 : BasePool := (.leaf ⟨((4135, -1342, -4906), (1870,
    6281,
    -142), (4730, -1310, 4345)), 4, 5, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0138 : BasePool := (.leaf ⟨((6505, -610, 530), (-610,
    -887,
    6466),
    (-530, -6466, -937)), 4, 6, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0139 : BasePool := (.node gPool5p70_pool70Part0137
    gPool5p70_pool70Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0140 : BasePool := (.node gPool5p70_pool70Part0136
    gPool5p70_pool70Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0141 : BasePool := (.node gPool5p70_pool70Part0133
    gPool5p70_pool70Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0142 : BasePool := (.leaf ⟨((3817, -3730, -3806),
    (-610, 4345, -4870), (5294, 3190, 2183)), 3, 3, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0143 : BasePool := (.leaf ⟨((-1993, -5626, 2710), (6074,
    -2407, -530), (1450, 2350, 5945)), 2, 4, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0144 : BasePool := (.node gPool5p70_pool70Part0142
    gPool5p70_pool70Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0145 : BasePool := (.leaf ⟨((3047, -4670, 3446), (-1310,
    -4345, -4730), (5654, 1510, -2953)), 3, 2, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0146 : BasePool := (.leaf ⟨((2407, -5110, -3326), (6070,
    2345,
    790), (574, -3370, 5593)), 3, 3, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0147 : BasePool := (.node gPool5p70_pool70Part0145
    gPool5p70_pool70Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0148 : BasePool := (.node gPool5p70_pool70Part0144
    gPool5p70_pool70Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0149 : BasePool := (.leaf ⟨((4249, 2390, 4382), (118,
    5705, -3226), (-4990, 2170, 3655)), 4, 2, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0150 : BasePool := (.leaf ⟨((1751, -4118, -4790), (-4310,
    2855,
    -4030), (4618, 4226, -1945)), 4, 4, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0151 : BasePool := (.node gPool5p70_pool70Part0149
    gPool5p70_pool70Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0152 : BasePool := (.leaf ⟨((-2105, 5294, 3242), (-4670,
    905, -4510), (-4090, -3758, 3481)), 4, 5, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0153 : BasePool := (.leaf ⟨((-2407, -3326, -5110), (-574,
    5593,
    -3370), (6070, -790, -2345)), 3, 1, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0154 : BasePool := (.node gPool5p70_pool70Part0152
    gPool5p70_pool70Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0155 : BasePool := (.node gPool5p70_pool70Part0151
    gPool5p70_pool70Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0156 : BasePool := (.node gPool5p70_pool70Part0148
    gPool5p70_pool70Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0157 : BasePool := (.node gPool5p70_pool70Part0141
    gPool5p70_pool70Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0158 : BasePool := (.leaf ⟨((-905,
    6490, -170), (-6442, -919, -790), (-806, 58, 6505)), 1, 4, 20, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0159 : BasePool := (.leaf ⟨((4153, -3890,
    3254), (-3410, -5255, -1930), (3754, -470, -5353)), 2, 2, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0160 : BasePool := (.node gPool5p70_pool70Part0158
    gPool5p70_pool70Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0161 : BasePool := (.leaf ⟨((553,
    -4690, 4546), (-6530, -295, 490), (-146, -4570, -4697)), 3, 3, 19, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0162 : BasePool := (.leaf ⟨((1289, 1498,
    -6250), (5110, -4105, 70), (-3898, -4886, -1975)), 3, 4, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0163 : BasePool := (.node gPool5p70_pool70Part0161
    gPool5p70_pool70Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0164 : BasePool := (.node gPool5p70_pool70Part0160
    gPool5p70_pool70Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0165 : BasePool := (.leaf ⟨((-3353, -5146, 2290), (-5254,
    1897, -3430), (2030, -3590, -5095)), 3, 4, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0166 : BasePool := (.leaf ⟨((2105, -5234, -3338), (-1630,
    2935, -5630), (5990, 2638, -359)), 4, 6, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0167 : BasePool := (.node gPool5p70_pool70Part0165
    gPool5p70_pool70Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0168 : BasePool := (.leaf ⟨((6295, 1370, -1210), (566,
    2665,
    5962), (1738, -5830, 2441)), 4, 3, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0169 : BasePool := (.leaf ⟨((-4153, -3410, -3754),
    (-3890,
    5255, -470), (3254, 1930, -5353)), 3, 2, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0170 : BasePool := (.node gPool5p70_pool70Part0168
    gPool5p70_pool70Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0171 : BasePool := (.node gPool5p70_pool70Part0167
    gPool5p70_pool70Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0172 : BasePool := (.node gPool5p70_pool70Part0164
    gPool5p70_pool70Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0173 : BasePool := (.leaf ⟨((-3193, 5174, 2450), (-3626,
    343, -5450), (-4430, -4010, 2695)), 1, 4,
    3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0174 : BasePool := (.leaf ⟨((-679, 6490, 622), (-1078,
    505,
    -6446), (-6430, -770, 1015)), 4, 3, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0175 : BasePool := (.node gPool5p70_pool70Part0173
    gPool5p70_pool70Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0176 : BasePool := (.leaf ⟨((2263, -4766, -3890), (2434,
    -3113, 5230), (-5650, -3250, 695)), 1, 1, 19,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0177 : BasePool := (.leaf ⟨((-1687, 3710, -5134), (-50,
    5305, 3850), (6334, 1030, -1337)), 1, 3, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0178 : BasePool := (.node gPool5p70_pool70Part0176
    gPool5p70_pool70Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0179 : BasePool := (.node gPool5p70_pool70Part0175
    gPool5p70_pool70Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0180 : BasePool := (.leaf ⟨((-743, 4430, 4774), (-5410,
    -3095, 2030), (3626, -3710, 4007)), 3, 3,
    18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0181 : BasePool := (.leaf ⟨((5095, -3778, 1654), (3890,
    3529, -3922), (1370, 4030, 4985)), 3, 6, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0182 : BasePool := (.node gPool5p70_pool70Part0180
    gPool5p70_pool70Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0183 : BasePool := (.leaf ⟨((4135, 1870, -4730), (-4334,
    -1895, -4538), (-2662, 5990, 41)), 1, 3, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0184 : BasePool := (.leaf ⟨((-55, -4942, -4306), (-5090,
    -2681, 3142), (-4130, 3370, -3815)), 1, 5, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0185 : BasePool := (.node gPool5p70_pool70Part0183
    gPool5p70_pool70Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0186 : BasePool := (.node gPool5p70_pool70Part0182
    gPool5p70_pool70Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0187 : BasePool := (.node gPool5p70_pool70Part0179
    gPool5p70_pool70Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0188 : BasePool := (.node gPool5p70_pool70Part0172
    gPool5p70_pool70Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0189 : BasePool := (.node gPool5p70_pool70Part0157
    gPool5p70_pool70Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0190 : BasePool := (.leaf ⟨((-4585, -3958, -2506),
    (-1030,
    -2569, 5942),
    (-4570, 4550, 1175)), 1, 6, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0191 : BasePool := (.leaf ⟨((5447, 3250, -1654), (2270,
    -695, 6110), (2854,
    -5650, -1703)), 3, 2, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0192 : BasePool := (.node gPool5p70_pool70Part0190
    gPool5p70_pool70Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0193 : BasePool := (.leaf ⟨((-3577, -3170, -4486),
    (-2510,
    5705, -2030),
    (4886, 610, -4327)), 3, 2, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0194 : BasePool := (.leaf ⟨((-6055, -1910, -1630), (-550,
    -3143, 5726),
    (-2450, 5426, 2743)), 3, 5, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0195 : BasePool := (.node gPool5p70_pool70Part0193
    gPool5p70_pool70Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0196 : BasePool := (.node gPool5p70_pool70Part0192
    gPool5p70_pool70Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0197 : BasePool := (.leaf ⟨((4345, -142, 4906), (1310,
    -6281, -1342), (4730, 1870, -4135)), 3, 6, 19, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0198 : BasePool := (.leaf ⟨((5353, 1930, -3254), (-470,
    -5255,
    -3890), (-3754, 3410, -4153)), 1, 3, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0199 : BasePool := (.node gPool5p70_pool70Part0197
    gPool5p70_pool70Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0200 : BasePool := (.leaf ⟨((41, 6230, -2038), (6538,
    -185,
    -434), (-470, -2030, -6215)), 1, 3, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0201 : BasePool := (.leaf ⟨((2935, -4286, -3998), (5630,
    3305, 590),
    (1630, -3698, 5161)), 1, 5, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0202 : BasePool := (.node gPool5p70_pool70Part0200
    gPool5p70_pool70Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0203 : BasePool := (.node gPool5p70_pool70Part0199
    gPool5p70_pool70Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0204 : BasePool := (.node gPool5p70_pool70Part0196
    gPool5p70_pool70Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0205 : BasePool := (.leaf ⟨((-455, 6286, -1802),
    (-4430, -1625, -4550), (-4810, 902, 4361)), 1, 5, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0206 : BasePool := (.leaf ⟨((1175, -6382, 926),
    (-3250, -1399, -5518), (5570, 530, -3415)), 1, 6, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0207 : BasePool := (.node gPool5p70_pool70Part0205
    gPool5p70_pool70Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0208 : BasePool := (.leaf ⟨((-6439, -1190,
    -302), (602, -1655, -6314), (1070, -6230, 1735)), 4, 2, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0209 : BasePool := (.leaf ⟨((-1225, -6350, 1070),
    (-1922, -679, -6230), (6146, -1478, -1735)), 3, 4, 19, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0210 : BasePool := (.node gPool5p70_pool70Part0208
    gPool5p70_pool70Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0211 : BasePool := (.node gPool5p70_pool70Part0207
    gPool5p70_pool70Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0212 : BasePool := (.leaf ⟨((-4375,
    4774, -1018), (2570, 3415, 4970), (4150, 2918, -4151)), 3, 5, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0213 : BasePool := (.leaf ⟨((-3193, -4430,
    -3626), (2450, 2695, -5450), (5174, -4010, 343)), 4, 3, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0214 : BasePool := (.node gPool5p70_pool70Part0212
    gPool5p70_pool70Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0215 : BasePool := (.leaf ⟨((-5159,
    1562, -3730), (-2390, -6055, 770), (-3262, 1966, 5335)), 4, 4, 19, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0216 : BasePool := (.leaf ⟨((2695, 5230,
    2890), (2194, -3815, 4858), (5558, -1030, -3319)), 1, 3, 19, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0217 : BasePool := (.node gPool5p70_pool70Part0215
    gPool5p70_pool70Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0218 : BasePool := (.node gPool5p70_pool70Part0214
    gPool5p70_pool70Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0219 : BasePool := (.node gPool5p70_pool70Part0211
    gPool5p70_pool70Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0220 : BasePool := (.node gPool5p70_pool70Part0204
    gPool5p70_pool70Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0221 : BasePool := (.leaf ⟨((-4265, 1030, 4870), (-4906,
    215, -4342), (-842, -6470, 631)), 1, 3, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0222 : BasePool := (.leaf ⟨((-2345, -3962, 4666), (790,
    4759, 4438), (-6070, 2150, -1225)), 1, 6, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0223 : BasePool := (.node gPool5p70_pool70Part0221
    gPool5p70_pool70Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0224 : BasePool := (.leaf ⟨((1799, -2510, 5782), (818,
    6055,
    2374), (-6250, 70, 1975)), 4, 2, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0225 : BasePool := (.leaf ⟨((-215, -6530, -530), (-4706,
    -215, 4558), (-4558, 530, -4681)), 1, 3, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0226 : BasePool := (.node gPool5p70_pool70Part0224
    gPool5p70_pool70Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0227 : BasePool := (.node gPool5p70_pool70Part0223
    gPool5p70_pool70Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0228 : BasePool := (.leaf ⟨((679, 6350, -1478), (-1922,
    -1225, -6146), (-6230, 1070, 1735)), 3, 2, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0229 : BasePool := (.leaf ⟨((1975, -2374, 5782), (-70,
    6055,
    2510), (-6250, -818, 1799)), 3, 6, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0230 : BasePool := (.node gPool5p70_pool70Part0228
    gPool5p70_pool70Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0231 : BasePool := (.leaf ⟨((4073, -4814, -1790), (4286,
    1927, 4570), (-2830, -4010, 4345)), 4, 4, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0232 : BasePool := (.leaf ⟨((4375, -4546, 1778), (4430,
    2695, -4010), (2050, 3878, 4871)), 4, 6, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0233 : BasePool := (.node gPool5p70_pool70Part0231
    gPool5p70_pool70Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0234 : BasePool := (.node gPool5p70_pool70Part0230
    gPool5p70_pool70Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0235 : BasePool := (.node gPool5p70_pool70Part0227
    gPool5p70_pool70Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0236 : BasePool := (.leaf ⟨((-185, 2114, -6202), (4270,
    4745, 1490), (4970, -3998, -1511)), 4, 6,
    2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0237 : BasePool := (.leaf ⟨((4055, 4838, 1766), (-4090,
    4391, -2638), (-3130, 530, 5735)), 1, 6, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0238 : BasePool := (.node gPool5p70_pool70Part0236
    gPool5p70_pool70Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0239 : BasePool := (.leaf ⟨((-2407, 5626, -2350), (6074,
    1993, -1450), (-530, -2710, -5945)), 3, 4, 3,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0240 : BasePool := (.leaf ⟨((3415, -2570, -4970), (4774,
    4375, 1018), (2918, -4150, 4151)), 1, 3, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0241 : BasePool := (.node gPool5p70_pool70Part0239
    gPool5p70_pool70Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0242 : BasePool := (.node gPool5p70_pool70Part0238
    gPool5p70_pool70Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0243 : BasePool := (.leaf ⟨((1895, -3670, 5090), (-5654,
    -3305, -278), (2722, -4310, -4121)), 1, 3,
    17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0244 : BasePool := (.leaf ⟨((-4409, 3262, -3590), (-4690,
    -4105, 2030), (-1238, 3934, 5095)), 1, 4, 6,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0245 : BasePool := (.node gPool5p70_pool70Part0243
    gPool5p70_pool70Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0246 : BasePool := (.leaf ⟨((-3305, -1850, 5350), (-3670,
    5417, -394), (-4310, -3194, -3767)), 1, 5,
    16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0247 : BasePool := (.leaf ⟨((1927, -2570, 5714), (1850,
    5945, 2050), (-5986, 1010, 2473)), 2, 3, 12,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0248 : BasePool := (.node gPool5p70_pool70Part0246
    gPool5p70_pool70Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0249 : BasePool := (.node gPool5p70_pool70Part0245
    gPool5p70_pool70Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0250 : BasePool := (.node gPool5p70_pool70Part0242
    gPool5p70_pool70Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0251 : BasePool := (.node gPool5p70_pool70Part0235
    gPool5p70_pool70Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0252 : BasePool := (.node gPool5p70_pool70Part0220
    gPool5p70_pool70Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0253 : BasePool := (.node gPool5p70_pool70Part0189
    gPool5p70_pool70Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0254 : BasePool := (.node gPool5p70_pool70Part0126
    gPool5p70_pool70Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0255 : BasePool := (.leaf ⟨((-4535, -170, 4730),
    (-3418, 4649, -3110), (-3274, -4618, -3305)), 2, 4, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0256 : BasePool := (.leaf ⟨((-985, 2966, -5762),
    (-4730, 3655, 2690), (4430, 4562, 1591)), 2, 5, 20, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0257 : BasePool := (.node gPool5p70_pool70Part0255
    gPool5p70_pool70Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0258 : BasePool := (.leaf ⟨((743, 3274, -5630),
    (6074, -2393, -590), (-2350, -5150, -3305)), 4, 1, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0259 : BasePool := (.leaf ⟨((-1111, -4430, 4702),
    (2098, 4265, 4514), (-6110, 2270, 695)), 4, 2, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0260 : BasePool := (.node gPool5p70_pool70Part0258
    gPool5p70_pool70Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0261 : BasePool := (.node gPool5p70_pool70Part0257
    gPool5p70_pool70Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0262 : BasePool := (.leaf ⟨((-4535, -3418,
    -3274), (170, -4649, 4618), (-4730, 3110, 3305)), 4, 5, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0263 : BasePool := (.leaf ⟨((-4265, -2270, -4430),
    (3278, -5671, -250), (-3746, -2378, 4825)), 1, 1, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0264 : BasePool := (.node gPool5p70_pool70Part0262
    gPool5p70_pool70Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0265 : BasePool := (.leaf ⟨((-1225, -4666,
    -4438), (6070, -2345, 790), (-2150, -3962, 4759)), 1, 5, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0266 : BasePool := (.leaf ⟨((-4265, 2098,
    -4514), (-4430, 1111, 4702), (2270, 6110, 695)), 1, 6, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0267 : BasePool := (.node gPool5p70_pool70Part0265
    gPool5p70_pool70Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0268 : BasePool := (.node gPool5p70_pool70Part0264
    gPool5p70_pool70Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0269 : BasePool := (.node gPool5p70_pool70Part0261
    gPool5p70_pool70Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0270 : BasePool := (.leaf ⟨((-185, 3766, -5362), (-4970,
    3415, 2570), (4270, 4138, 2759)), 2, 5, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0271 : BasePool := (.leaf ⟨((6265, -1498, 1214), (-1030,
    -6089, -2198), (1630, 1910, -6055)), 4, 6, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0272 : BasePool := (.node gPool5p70_pool70Part0270
    gPool5p70_pool70Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0273 : BasePool := (.leaf ⟨((3943, 526, -5210), (2974,
    5143,
    2770), (4310, -4030, 2855)), 1, 4, 20, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0274 : BasePool := (.leaf ⟨((-185, -2114, -6202), (-4270,
    4745, -1490), (4970, 3998, -1511)), 2, 5, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0275 : BasePool := (.node gPool5p70_pool70Part0273
    gPool5p70_pool70Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0276 : BasePool := (.node gPool5p70_pool70Part0272
    gPool5p70_pool70Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0277 : BasePool := (.leaf ⟨((4345, 142, -4906), (-1310,
    -6281, -1342), (-4730, 1870, -4135)), 2, 6, 18,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0278 : BasePool := (.leaf ⟨((3863, 1234, -5150), (-1934,
    6263, 50), (4930, 1490, 4055)), 4, 1, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0279 : BasePool := (.node gPool5p70_pool70Part0277
    gPool5p70_pool70Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0280 : BasePool := (.leaf ⟨((1751, 4118, 4790), (4310,
    2855,
    -4030), (-4618, 4226, -1945)), 1, 1, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0281 : BasePool := (.leaf ⟨((-1303, -4090, -4954), (3050,
    4055, -4150), (5654, -3130, 1097)), 1, 2, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0282 : BasePool := (.node gPool5p70_pool70Part0280
    gPool5p70_pool70Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0283 : BasePool := (.node gPool5p70_pool70Part0279
    gPool5p70_pool70Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0284 : BasePool := (.node gPool5p70_pool70Part0276
    gPool5p70_pool70Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0285 : BasePool := (.node gPool5p70_pool70Part0269
    gPool5p70_pool70Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0286 : BasePool := (.leaf ⟨((-2759, 2350, -5462), (5938,
    775, -2666), (-310, -6070, -2455)),
    1, 2, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0287 : BasePool := (.leaf ⟨((-1945, -5902, -2086),
    (-5810,
    889, 2902), (-2330, 2710, -5495)), 1,
    5, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0288 : BasePool := (.node gPool5p70_pool70Part0286
    gPool5p70_pool70Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0289 : BasePool := (.leaf ⟨((-985, 4730, -4430), (-2966,
    3655, 4562), (5762, 2690, 1591)), 2,
    2, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0290 : BasePool := (.leaf ⟨((505, -770, -6490), (-770,
    6457,
    -826), (6490, 826, 407)), 2, 6, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0291 : BasePool := (.node gPool5p70_pool70Part0289
    gPool5p70_pool70Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0292 : BasePool := (.node gPool5p70_pool70Part0288
    gPool5p70_pool70Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0293 : BasePool := (.leaf ⟨((-1673, 2486, -5830), (6314,
    1177, -1310), (550, -5950, -2695)), 4, 1,
    10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0294 : BasePool := (.leaf ⟨((-5417, 1190, 3494), (-2710,
    -5495, -2330), (2506, -3370, 5033)), 4, 2, 3,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0295 : BasePool := (.node gPool5p70_pool70Part0293
    gPool5p70_pool70Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0296 : BasePool := (.leaf ⟨((1927, 4814, 4010), (4286,
    -4073, 2830), (4570, 1790, -4345)), 4, 4, 14,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0297 : BasePool := (.leaf ⟨((2935, -1630, 5630), (-3998,
    -5161, 590), (4286, -3698, -3305)), 4, 4, 15,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0298 : BasePool := (.node gPool5p70_pool70Part0296
    gPool5p70_pool70Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0299 : BasePool := (.node gPool5p70_pool70Part0295
    gPool5p70_pool70Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0300 : BasePool := (.node gPool5p70_pool70Part0292
    gPool5p70_pool70Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0301 : BasePool := (.leaf ⟨((4345, -142, -4906), (1310,
    -6281, 1342), (-4730, -1870,
    -4135)), 4, 5, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0302 : BasePool := (.leaf ⟨((-2471, 5722, -2030), (2150,
    -1225, -6070), (-5678, -2954,
    -1415)), 1, 1, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0303 : BasePool := (.node gPool5p70_pool70Part0301
    gPool5p70_pool70Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0304 : BasePool := (.leaf ⟨((-3655, -4562, -2966), (2690,
    1591, -5762), (4730,
    -4430, 985)), 4, 5, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0305 : BasePool := (.leaf ⟨((1895, -2098, -5914), (-6190,
    -1639, -1402), (-1030,
    5990, -2455)), 1, 5, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0306 : BasePool := (.node gPool5p70_pool70Part0304
    gPool5p70_pool70Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0307 : BasePool := (.node gPool5p70_pool70Part0303
    gPool5p70_pool70Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0308 : BasePool := (.leaf ⟨((2567, 5990, -706), (2890,
    -1895,
    -5570), (-5294, 1870, -3383)), 1, 3, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0309 : BasePool := (.leaf ⟨((-4681, 2858, 3590), (-4150,
    -4825,
    -1570), (1958, -3394, 5255)), 1, 4, 20, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0310 : BasePool := (.node gPool5p70_pool70Part0308
    gPool5p70_pool70Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0311 : BasePool := (.leaf ⟨((4007, 3626, -3710), (4774,
    -743,
    4430), (2030, -5410, -3095)), 2, 1, 19, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0312 : BasePool := (.leaf ⟨((5431, -2030, -3058), (-1358,
    -6185,
    1694), (-3410, -770, -5545)), 2, 3, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0313 : BasePool := (.node gPool5p70_pool70Part0311
    gPool5p70_pool70Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0314 : BasePool := (.node gPool5p70_pool70Part0310
    gPool5p70_pool70Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0315 : BasePool := (.node gPool5p70_pool70Part0307
    gPool5p70_pool70Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0316 : BasePool := (.node gPool5p70_pool70Part0300
    gPool5p70_pool70Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0317 : BasePool := (.node gPool5p70_pool70Part0285
    gPool5p70_pool70Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0318 : BasePool := (.leaf ⟨((-2105, 470, -6190), (-3814,
    -5255, 898), (-4898, 3890, 1961)), 4, 2, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0319 : BasePool := (.leaf ⟨((-3481, 4090, -3758), (-3242,
    2105, 5294), (4510, 4670, 905)), 4, 2, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0320 : BasePool := (.node gPool5p70_pool70Part0318
    gPool5p70_pool70Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0321 : BasePool := (.leaf ⟨((-3017, 3130, 4906), (-2390,
    -5705, 2170), (5306, -790, 3767)), 1, 3, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0322 : BasePool := (.leaf ⟨((-4889, 3430, 2702), (4298,
    3065, 3886), (770, 4670, -4535)), 2, 3, 19, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0323 : BasePool := (.node gPool5p70_pool70Part0321
    gPool5p70_pool70Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0324 : BasePool := (.node gPool5p70_pool70Part0320
    gPool5p70_pool70Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0325 : BasePool := (.leaf ⟨((-3319, 1030, 5558), (4858,
    3815, 2194), (-2890, 5230, -2695)), 3, 2, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0326 : BasePool := (.leaf ⟨((5447, 2854, -2270), (-1654,
    -1703, -6110), (-3250, 5650, -695)), 4, 4, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0327 : BasePool := (.node gPool5p70_pool70Part0325
    gPool5p70_pool70Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0328 : BasePool := (.leaf ⟨((-1945, 1414, -6098), (6230,
    -185, -2030), (-610, -6398, -1289)), 4, 5, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0329 : BasePool := (.leaf ⟨((-6025, -2486, -698), (2570,
    -5945, -1010), (-250, -1202, 6439)), 4, 5, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0330 : BasePool := (.node gPool5p70_pool70Part0328
    gPool5p70_pool70Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0331 : BasePool := (.node gPool5p70_pool70Part0327
    gPool5p70_pool70Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0332 : BasePool := (.node gPool5p70_pool70Part0324
    gPool5p70_pool70Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0333 : BasePool := (.leaf ⟨((4985, 4130, 1030), (-2402,
    4039, -4570), (-3514, 3098, 4585)),
    2, 1, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0334 : BasePool := (.leaf ⟨((-1433, 4730, -4306), (-5350,
    -3305, -1850), (-3506, 3110, 4583)), 4,
    3, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0335 : BasePool := (.node gPool5p70_pool70Part0333
    gPool5p70_pool70Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0336 : BasePool := (.leaf ⟨((-2263, -2134, -5770), (6134,
    -313, -2290), (470, -6190, 2105)),
    1, 1, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0337 : BasePool := (.leaf ⟨((-1367, -6410, 106), (-250,
    -55,
    -6550), (6406, -1370, -233)), 1, 3,
    16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0338 : BasePool := (.node gPool5p70_pool70Part0336
    gPool5p70_pool70Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0339 : BasePool := (.node gPool5p70_pool70Part0335
    gPool5p70_pool70Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0340 : BasePool := (.leaf ⟨((-1241, 4138, 4930), (-6250,
    425, -1930), (-1538, -5066,
    3865)), 1, 4, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0341 : BasePool := (.leaf ⟨((-6089, -2198, 1030), (-1910,
    6055, 1630), (-1498, 1214,
    -6265)), 1, 4, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0342 : BasePool := (.node gPool5p70_pool70Part0340
    gPool5p70_pool70Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0343 : BasePool := (.leaf ⟨((-3479, -4250, 3578), (1078,
    3625, 5354), (-5450,
    3430, -1225)), 2, 2, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0344 : BasePool := (.leaf ⟨((1961, -3890, 4898), (898,
    5255,
    3814), (-6190, -470,
    2105)), 3, 2, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0345 : BasePool := (.node gPool5p70_pool70Part0343
    gPool5p70_pool70Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0346 : BasePool := (.node gPool5p70_pool70Part0342
    gPool5p70_pool70Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0347 : BasePool := (.node gPool5p70_pool70Part0339
    gPool5p70_pool70Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0348 : BasePool := (.node gPool5p70_pool70Part0332
    gPool5p70_pool70Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0349 : BasePool := (.leaf ⟨((1303, -1870, 6146), (-4990,
    3655, 2170), (-4046, -5110, -697)), 4, 3, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0350 : BasePool := (.leaf ⟨((4999, 1118, -4090), (1010,
    -6455,
    -530), (-4118, -226, -5095)), 4, 4, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0351 : BasePool := (.node gPool5p70_pool70Part0349
    gPool5p70_pool70Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0352 : BasePool := (.leaf ⟨((-4873, 4214, 1210), (1414,
    3223, -5530), (-4150, -3850, -3305)), 2, 4, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0353 : BasePool := (.leaf ⟨((-4087, 2066, 4690), (2834,
    -4087, 4270), (4270, 4690, 1655)), 2, 4, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0354 : BasePool := (.node gPool5p70_pool70Part0352
    gPool5p70_pool70Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0355 : BasePool := (.node gPool5p70_pool70Part0351
    gPool5p70_pool70Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0356 : BasePool := (.leaf ⟨((-1289, -3898,
    5110), (6250, -1975, 70), (1498, 4886, 4105)), 3, 4, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0357 : BasePool := (.leaf ⟨((-121, -3530, -5522),
    (-1622, -5335, 3446), (-6350, 1430, -775)), 4, 3, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0358 : BasePool := (.node gPool5p70_pool70Part0356
    gPool5p70_pool70Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0359 : BasePool := (.leaf ⟨((4265, -4430,
    -2270), (3746, 4825, -2378), (3278, 250, 5671)), 4, 3, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0360 : BasePool := (.leaf ⟨((295, 3074, 5782),
    (-6530, -295, 490), (490, -5782, 3049)), 3, 5, 19, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0361 : BasePool := (.node gPool5p70_pool70Part0359
    gPool5p70_pool70Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0362 : BasePool := (.node gPool5p70_pool70Part0358
    gPool5p70_pool70Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0363 : BasePool := (.node gPool5p70_pool70Part0355
    gPool5p70_pool70Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0364 : BasePool := (.leaf ⟨((-1895, 1870, -5990), (4334,
    -4135, -2662), (-4538, -4730, -41)), 1, 3, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0365 : BasePool := (.leaf ⟨((3031, -158, 5810), (-2290,
    -6055, 1030), (5342, -2506, -2855)), 2, 4, 20, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0366 : BasePool := (.node gPool5p70_pool70Part0364
    gPool5p70_pool70Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0367 : BasePool := (.leaf ⟨((-4519, -1358, 4550), (4690,
    -295, 4570), (-742, 6406, 1175)), 3, 4, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0368 : BasePool := (.leaf ⟨((-1559, 4262, -4730), (250,
    -4825, -4430), (-6362, -1234, 985)), 3, 4, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0369 : BasePool := (.node gPool5p70_pool70Part0367
    gPool5p70_pool70Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0370 : BasePool := (.node gPool5p70_pool70Part0366
    gPool5p70_pool70Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0371 : BasePool := (.leaf ⟨((5447, 70, -3646), (-1450,
    6055,
    -2050), (3346, 2510, 5047)), 3, 3, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0372 : BasePool := (.leaf ⟨((-2087, -5530, -2834),
    (-4810,
    -455, 4430), (-3934, 3490, -3913)), 3, 3, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0373 : BasePool := (.node gPool5p70_pool70Part0371
    gPool5p70_pool70Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0374 : BasePool := (.leaf ⟨((695, 6250, 1850), (6470,
    -887,
    566), (790, 1766, -6263)), 3, 6, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0375 : BasePool := (.leaf ⟨((1015, 6430, -770), (-622,
    -679,
    -6490), (-6446, 1078, 505)), 1, 4, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0376 : BasePool := (.node gPool5p70_pool70Part0374
    gPool5p70_pool70Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0377 : BasePool := (.node gPool5p70_pool70Part0373
    gPool5p70_pool70Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0378 : BasePool := (.node gPool5p70_pool70Part0370
    gPool5p70_pool70Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0379 : BasePool := (.node gPool5p70_pool70Part0363
    gPool5p70_pool70Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0380 : BasePool := (.node gPool5p70_pool70Part0348
    gPool5p70_pool70Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0381 : BasePool := (.node gPool5p70_pool70Part0317
    gPool5p70_pool70Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0382 : BasePool := (.leaf ⟨((5815, 1930, 2330), (842,
    -5881,
    2770),
    (2906, -2158, -5465)), 2, 4, 19, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0383 : BasePool := (.leaf ⟨((1895, -1030, -6190), (5914,
    2455, 1402),
    (2098, -5990, 1639)), 1, 2, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0384 : BasePool := (.node gPool5p70_pool70Part0382
    gPool5p70_pool70Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0385 : BasePool := (.leaf ⟨((-3577, 4886, 2510), (-4486,
    -4327,
    2030), (3170, -610, 5705)), 1, 4, 20, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0386 : BasePool := (.leaf ⟨((-41, -4730, 4538), (2662,
    4135,
    4334),
    (-5990, 1870, 1895)), 2, 3, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0387 : BasePool := (.node gPool5p70_pool70Part0385
    gPool5p70_pool70Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0388 : BasePool := (.node gPool5p70_pool70Part0384
    gPool5p70_pool70Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0389 : BasePool := (.leaf ⟨((295, -3074, -5782), (6530,
    -295,
    490), (-490, -5782, 3049)), 2, 5, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0390 : BasePool := (.leaf ⟨((4345, 142, 4906), (-1310,
    -6281, 1342),
    (4730, -1870, -4135)), 1, 5, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0391 : BasePool := (.node gPool5p70_pool70Part0389
    gPool5p70_pool70Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0392 : BasePool := (.leaf ⟨((-1225, 5362, 3566), (6350,
    1609,
    -238), (-1070, 3410, -5495)), 3, 5, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0393 : BasePool := (.leaf ⟨((3815, -4802, -2314), (4670,
    1639, 4298),
    (-2570, -4150, 4375)), 3, 6, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0394 : BasePool := (.node gPool5p70_pool70Part0392
    gPool5p70_pool70Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0395 : BasePool := (.node gPool5p70_pool70Part0391
    gPool5p70_pool70Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0396 : BasePool := (.node gPool5p70_pool70Part0388
    gPool5p70_pool70Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0397 : BasePool := (.leaf ⟨((5335, -3530, -1430),
    (2854, 5335, -2522), (2522, 1430, 5879)), 1, 3, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0398 : BasePool := (.leaf ⟨((3017, -4906, -3130), (-5306,
    -3767, 790), (-2390, 2170, -5705)), 1, 4, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0399 : BasePool := (.node gPool5p70_pool70Part0397
    gPool5p70_pool70Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0400 : BasePool := (.leaf ⟨((6503, 554, -610), (746,
    -1897, 6230), (350, -6250, -1945)), 1, 1, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0401 : BasePool := (.leaf ⟨((6215, 1370, 1570), (-842,
    6169,
    -2050), (-1906, 1742, 6025)), 2, 1, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0402 : BasePool := (.node gPool5p70_pool70Part0400
    gPool5p70_pool70Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0403 : BasePool := (.node gPool5p70_pool70Part0399
    gPool5p70_pool70Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0404 : BasePool := (.leaf ⟨((5705, 2510, -2030),
    (3170, -3577, 4486), (610, -4886, -4327)), 2, 6, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0405 : BasePool := (.leaf ⟨((4135, -1870, 4730),
    (-1342, -6281, -1310), (4906, -142, -4345)), 4, 1, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0406 : BasePool := (.node gPool5p70_pool70Part0404
    gPool5p70_pool70Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0407 : BasePool := (.leaf ⟨((-6185, -1778,
    1246), (770, 1721, 6278), (-2030, 6070, -1415)), 1, 5, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0408 : BasePool := (.leaf ⟨((4055, 5150, -50),
    (-4930, 3863, -1934), (-1490, 1234, 6263)), 2, 6, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0409 : BasePool := (.node gPool5p70_pool70Part0407
    gPool5p70_pool70Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0410 : BasePool := (.node gPool5p70_pool70Part0406
    gPool5p70_pool70Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0411 : BasePool := (.node gPool5p70_pool70Part0403
    gPool5p70_pool70Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0412 : BasePool := (.node gPool5p70_pool70Part0396
    gPool5p70_pool70Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0413 : BasePool := (.leaf ⟨((6025, -2266, -1238), (1430,
    5545, -3190), (2150, 2662, 5591)), 3, 5, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0414 : BasePool := (.leaf ⟨((905, 5746, 3022), (-4030,
    -1895, 4810), (5090, -2522, 3271)), 4, 6, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0415 : BasePool := (.node gPool5p70_pool70Part0413
    gPool5p70_pool70Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0416 : BasePool := (.leaf ⟨((-3367, -5390, -1606),
    (-2750,
    -55, 5950), (-4906, 3730, -2233)), 3, 2, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0417 : BasePool := (.leaf ⟨((2297, 5990, 1346), (1850,
    695,
    -6250), (-5854, 2570, -1447)), 1, 2, 20, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0418 : BasePool := (.node gPool5p70_pool70Part0416
    gPool5p70_pool70Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0419 : BasePool := (.node gPool5p70_pool70Part0415
    gPool5p70_pool70Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0420 : BasePool := (.leaf ⟨((5255, -898, -3814), (3890,
    1961, 4898), (470, -6190, 2105)), 1, 5, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0421 : BasePool := (.leaf ⟨((5353, -530, -3746), (1010,
    6455, 530), (3646, -1010, 5353)), 1, 2, 19, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0422 : BasePool := (.node gPool5p70_pool70Part0420
    gPool5p70_pool70Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0423 : BasePool := (.leaf ⟨((1799, -2170, 5918), (3718,
    5335, 826), (-5090, 3130, 2695)), 1, 3, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0424 : BasePool := (.leaf ⟨((4265, -4474, -2182), (-4870,
    -4345, -610), (-1030, 2018, -6151)), 1, 5, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0425 : BasePool := (.node gPool5p70_pool70Part0423
    gPool5p70_pool70Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0426 : BasePool := (.node gPool5p70_pool70Part0422
    gPool5p70_pool70Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0427 : BasePool := (.node gPool5p70_pool70Part0419
    gPool5p70_pool70Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0428 : BasePool := (.leaf ⟨((-5881, 2770, 842), (2158,
    5465,
    -2906), (-1930, -2330, -5815)), 3, 2,
    18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0429 : BasePool := (.leaf ⟨((-5095, -1370, -3890),
    (-1654,
    -4985, 3922), (-3778, 4030, 3529)), 4, 3, 20,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0430 : BasePool := (.node gPool5p70_pool70Part0428
    gPool5p70_pool70Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0431 : BasePool := (.leaf ⟨((1399, -4670, -4382), (1918,
    4585, -4274), (6110, -370, 2345)), 1, 3, 4,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0432 : BasePool := (.leaf ⟨((-5623, -2350, 2414), (1010,
    3305, 5570), (-3214, 5150, -2473)), 1, 3, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0433 : BasePool := (.node gPool5p70_pool70Part0431
    gPool5p70_pool70Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0434 : BasePool := (.node gPool5p70_pool70Part0430
    gPool5p70_pool70Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0435 : BasePool := (.leaf ⟨((-4265, -4514, 2098), (2270,
    695, 6110), (-4430, 4702, 1111)), 1, 5,
    12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0436 : BasePool := (.leaf ⟨((3305, -5650, 350), (-5390,
    -3017, 2194), (-1730, -1394, -6167)), 1, 5, 20,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0437 : BasePool := (.node gPool5p70_pool70Part0435
    gPool5p70_pool70Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0438 : BasePool := (.leaf ⟨((4535, -4730, 170), (-4198,
    -3911, 3170), (-2186, -2302, -5735)), 3, 4,
    10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0439 : BasePool := (.leaf ⟨((6295, -1210, 1370), (-1738,
    -2441, 5830), (-566, -5962, -2665)), 4, 4, 1,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0440 : BasePool := (.node gPool5p70_pool70Part0438
    gPool5p70_pool70Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0441 : BasePool := (.node gPool5p70_pool70Part0437
    gPool5p70_pool70Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0442 : BasePool := (.node gPool5p70_pool70Part0434
    gPool5p70_pool70Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0443 : BasePool := (.node gPool5p70_pool70Part0427
    gPool5p70_pool70Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0444 : BasePool := (.node gPool5p70_pool70Part0412
    gPool5p70_pool70Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0445 : BasePool := (.leaf ⟨((-5447, -1654, 3250), (-2854,
    -1703,
    -5650), (2270, -6110, 695)), 3, 4, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0446 : BasePool := (.leaf ⟨((3367, 2750, -4906), (-5390,
    -55, -3730),
    (-1606, 5950, 2233)), 4, 3, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0447 : BasePool := (.node gPool5p70_pool70Part0445
    gPool5p70_pool70Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0448 : BasePool := (.leaf ⟨((3367, -4906, 2750), (1606,
    -2233,
    -5950), (5390, 3730, 55)), 4, 4, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0449 : BasePool := (.leaf ⟨((-4265, -2098, -4514), (4430,
    1111, -4702),
    (2270, -6110, 695)), 3, 5, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0450 : BasePool := (.node gPool5p70_pool70Part0448
    gPool5p70_pool70Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0451 : BasePool := (.node gPool5p70_pool70Part0447
    gPool5p70_pool70Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0452 : BasePool := (.leaf ⟨((-953, 4310, -4846), (6470,
    295,
    -1010), (-446, -4930, -4297)), 4, 3, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0453 : BasePool := (.leaf ⟨((-4073, -5090, -686), (-2450,
    2695,
    -5450), (4514, -3130, -3577)), 1, 3, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0454 : BasePool := (.node gPool5p70_pool70Part0452
    gPool5p70_pool70Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0455 : BasePool := (.leaf ⟨((-1097, 4150, -4954), (-3130,
    4055, 4090), (5654, 3050, 1303)), 2, 3, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0456 : BasePool := (.leaf ⟨((5465, 3470, -1030), (818,
    -3001,
    -5770), (-3526, 4682, -2935)), 1, 1, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0457 : BasePool := (.node gPool5p70_pool70Part0455
    gPool5p70_pool70Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0458 : BasePool := (.node gPool5p70_pool70Part0454
    gPool5p70_pool70Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0459 : BasePool := (.node gPool5p70_pool70Part0451
    gPool5p70_pool70Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0460 : BasePool := (.leaf ⟨((5255, -2830,
    -2710), (3886, 4345, 2998), (502, -4010, 5161)), 1, 2, 20, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0461 : BasePool := (.leaf ⟨((3463, -2834, 4790),
    (1534, -4937, -4030), (5350, 3250, -1945)), 2, 4, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0462 : BasePool := (.node gPool5p70_pool70Part0460
    gPool5p70_pool70Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0463 : BasePool := (.leaf ⟨((-3481, 3758,
    -4090), (-4510, 905, 4670), (3242, 5294, 2105)), 1, 4, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0464 : BasePool := (.leaf ⟨((-1687, -5134, 3710),
    (6334, -1337, 1030), (-50, 3850, 5305)), 1, 4, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0465 : BasePool := (.node gPool5p70_pool70Part0463
    gPool5p70_pool70Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0466 : BasePool := (.node gPool5p70_pool70Part0462
    gPool5p70_pool70Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0467 : BasePool := (.leaf ⟨((-6263, -566,
    1850), (1766, 887, 6250), (-790, 6470, -695)), 2, 4, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0468 : BasePool := (.leaf ⟨((4519, 4550, -1358),
    (-742, -1175, -6406), (-4690, 4570, -295)), 3, 2, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0469 : BasePool := (.node gPool5p70_pool70Part0467
    gPool5p70_pool70Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0470 : BasePool := (.leaf ⟨((697, -6454, 910),
    (-2954, 503, 5830), (-5810, -1030, -2855)), 3, 1, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0471 : BasePool := (.leaf ⟨((-6265, -1498, -1214),
    (-1030, 6089, -2198), (1630, -1910, -6055)), 2, 5, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0472 : BasePool := (.node gPool5p70_pool70Part0470
    gPool5p70_pool70Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0473 : BasePool := (.node gPool5p70_pool70Part0469
    gPool5p70_pool70Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0474 : BasePool := (.node gPool5p70_pool70Part0466
    gPool5p70_pool70Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0475 : BasePool := (.node gPool5p70_pool70Part0459
    gPool5p70_pool70Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0476 : BasePool := (.leaf ⟨((5431, -3670, -58), (-2042,
    -2935, -5494), (3050, 4570, -3575)), 4, 3, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0477 : BasePool := (.leaf ⟨((215, -3494, 5542), (6470,
    985,
    370), (-1030, 5458, 3481)), 4, 6, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0478 : BasePool := (.node gPool5p70_pool70Part0476
    gPool5p70_pool70Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0479 : BasePool := (.leaf ⟨((-3767, 5306, 790), (-4906,
    -3017, -3130), (-2170, -2390, 5705)), 3, 4, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0480 : BasePool := (.leaf ⟨((-6263, 1850, 566), (-790,
    -695,
    -6470), (-1766, -6250, 887)), 4, 2, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0481 : BasePool := (.node gPool5p70_pool70Part0479
    gPool5p70_pool70Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0482 : BasePool := (.node gPool5p70_pool70Part0478
    gPool5p70_pool70Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0483 : BasePool := (.leaf ⟨((-1241, 4930, -4138), (-1538,
    3865, 5066), (6250, 1930, 425)), 2, 2, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0484 : BasePool := (.leaf ⟨((5593, -2890, 1826), (-550,
    2695, 5950), (-3374, -5230, 2057)), 4, 3, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0485 : BasePool := (.node gPool5p70_pool70Part0483
    gPool5p70_pool70Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0486 : BasePool := (.leaf ⟨((4585, 370, -4670), (-4274,
    -2345, -4382), (-1918, 6110, -1399)), 1, 2, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0487 : BasePool := (.leaf ⟨((-775, 4250, -4930), (6358,
    -569, -1490), (-1394, -4958, -4055)), 1, 4, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0488 : BasePool := (.node gPool5p70_pool70Part0486
    gPool5p70_pool70Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0489 : BasePool := (.node gPool5p70_pool70Part0485
    gPool5p70_pool70Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0490 : BasePool := (.node gPool5p70_pool70Part0482
    gPool5p70_pool70Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0491 : BasePool := (.leaf ⟨((2935, 5630, -1630), (-4286,
    3305, 3698), (3998, -590, 5161)), 4, 3,
    20, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0492 : BasePool := (.leaf ⟨((-3529, -1778, 5230), (-1630,
    6265, 1030), (-5278, -746, -3815)), 4, 4, 3,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0493 : BasePool := (.node gPool5p70_pool70Part0491
    gPool5p70_pool70Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0494 : BasePool := (.leaf ⟨((-5255, 502, 3886), (-2710,
    -5161, -2998), (2830, -4010, 4345)), 1, 5, 2,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0495 : BasePool := (.leaf ⟨((-6505, 530, -610), (530,
    -937,
    -6466), (-610, -6466, 887)), 1, 5, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0496 : BasePool := (.node gPool5p70_pool70Part0494
    gPool5p70_pool70Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0497 : BasePool := (.node gPool5p70_pool70Part0493
    gPool5p70_pool70Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0498 : BasePool := (.leaf ⟨((1591, -338, 6350), (-6110,
    -1895, 1430), (1762, -6266, -775)), 2, 4,
    9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0499 : BasePool := (.leaf ⟨((3767, -790, -5306), (-2170,
    5705, -2390), (4906, 3130, 3017)), 2, 3, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0500 : BasePool := (.node gPool5p70_pool70Part0498
    gPool5p70_pool70Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0501 : BasePool := (.leaf ⟨((-3065, 3682, -4474), (-1730,
    4249, 4682), (5530, 3370, -1015)), 2, 5, 20, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0502 : BasePool := (.leaf ⟨((-505, -4510, -4730), (-4510,
    -3193, 3526), (-4730, 3526, -2857)), 2, 5, 19,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0503 : BasePool := (.node gPool5p70_pool70Part0501
    gPool5p70_pool70Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0504 : BasePool := (.node gPool5p70_pool70Part0500
    gPool5p70_pool70Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0505 : BasePool := (.node gPool5p70_pool70Part0497
    gPool5p70_pool70Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0506 : BasePool := (.node gPool5p70_pool70Part0490
    gPool5p70_pool70Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0507 : BasePool := (.node gPool5p70_pool70Part0475
    gPool5p70_pool70Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0508 : BasePool := (.node gPool5p70_pool70Part0444
    gPool5p70_pool70Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0509 : BasePool := (.node gPool5p70_pool70Part0381
    gPool5p70_pool70Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p70_pool70Part0510 : BasePool := (.node gPool5p70_pool70Part0254
    gPool5p70_pool70Part0509)

/-- Generated certificate root. -/
noncomputable def pool70 : BasePool := gPool5p70_pool70Part0510

theorem pool70_ok : poolValid 19 23 dirs19 dirs23 pool70 = true := by
  decide +kernel

end Sun273568.Quad.Geo5
