/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable5

/-! # Quad Geo Pool5p1 -/

@[expose] public section

namespace Sun273568.Quad.Geo5
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool1` for the quad geo pool5p1 case. -/
noncomputable abbrev gPool5p1_pool1Part0000 : BasePool := (.leaf ⟨((-5355, 3780, -60), (3612,
    5085, -2016), (-1116, -1680, -6237)), 0, 3, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0001 : BasePool := (.leaf ⟨((-5595, -1080, -3240), (-2808,
    -2085, 5544), (-1944, 6120, 1317)), 0, 3, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0002 : BasePool := (.node gPool5p1_pool1Part0000
    gPool5p1_pool1Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0003 : BasePool := (.leaf ⟨((-2115, 1980, -5880),
    (-1668, -6165, -1476), (-5976, 1020, 2493)), 0, 3, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0004 : BasePool := (.leaf ⟨((5787, -2640, 1584),
    (-1584, -5445, -3288), (2640, 2520, -5445)), 0, 3, 20, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0005 : BasePool := (.node gPool5p1_pool1Part0003
    gPool5p1_pool1Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0006 : BasePool := (.node gPool5p1_pool1Part0002
    gPool5p1_pool1Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0007 : BasePool := (.leaf ⟨((-1323,
    -2436, -5940), (-6300, -675, 1680), (-1236, 6048, -2205)), 0, 4, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0008 : BasePool := (.leaf ⟨((5931, 1692,
    -2220), (708, 4131, 5040), (2700, -4800, 3555)), 0, 4, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0009 : BasePool := (.node gPool5p1_pool1Part0007
    gPool5p1_pool1Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0010 : BasePool := (.leaf ⟨((5283, -2844,
    -2640), (1020, -3285, 5580), (-3744, -4908, -2205)), 0, 4, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0011 : BasePool := (.leaf ⟨((3099, -432,
    5760), (-432, 6501, 720), (-5760, -720, 3045)), 0, 4, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0012 : BasePool := (.node gPool5p1_pool1Part0010
    gPool5p1_pool1Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0013 : BasePool := (.node gPool5p1_pool1Part0009
    gPool5p1_pool1Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0014 : BasePool := (.node gPool5p1_pool1Part0006
    gPool5p1_pool1Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0015 : BasePool := (.leaf ⟨((-3045, 2880, -5040), (2880,
    5691,
    1512), (5040, -1512, -3909)), 0, 6, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0016 : BasePool := (.leaf ⟨((-3555, 1248, -5364), (720,
    6435,
    1020), (5460, -36, -3627)), 0, 6, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0017 : BasePool := (.node gPool5p1_pool1Part0015
    gPool5p1_pool1Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0018 : BasePool := (.leaf ⟨((-6165, 372, -2196), (180,
    6525,
    600), (2220, 504, -6147)), 0, 6, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0019 : BasePool := (.leaf ⟨((5355,
    -1116, -3612), (60, -6237, 2016), (-3780, -1680, -5085)), 0, 6, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0020 : BasePool := (.node gPool5p1_pool1Part0018
    gPool5p1_pool1Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0021 : BasePool := (.node gPool5p1_pool1Part0017
    gPool5p1_pool1Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0022 : BasePool := (.leaf ⟨((-2205, -2880, -5460), (-1680,
    5859, -2412), (5940, 588, -2709)), 0, 6, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0023 : BasePool := (.leaf ⟨((5095, -2030, -3590), (3934,
    4105,
    3262), (1238, -4690, 4409)), 1, 2, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0024 : BasePool := (.node gPool5p1_pool1Part0022
    gPool5p1_pool1Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0025 : BasePool := (.leaf ⟨((6263, 50, 1934), (-1490,
    -4055,
    4930), (1234, -5150, -3863)), 1, 2, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0026 : BasePool := (.leaf ⟨((1961,
    3890, 4898), (-898, 5255, -3814), (-6190, 470, 2105)), 1, 2, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0027 : BasePool := (.node gPool5p1_pool1Part0025
    gPool5p1_pool1Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0028 : BasePool := (.node gPool5p1_pool1Part0024
    gPool5p1_pool1Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0029 : BasePool := (.node gPool5p1_pool1Part0021
    gPool5p1_pool1Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0030 : BasePool := (.node gPool5p1_pool1Part0014
    gPool5p1_pool1Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0031 : BasePool := (.leaf ⟨((-4823, -4430, 286), (4270,
    -4745,
    -1490), (1214, -910, 6377)), 1, 2, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0032 : BasePool := (.leaf ⟨((1639, 6190, 1402), (2098,
    -1895,
    5914), (5990, -1030, -2455)), 1, 2, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0033 : BasePool := (.node gPool5p1_pool1Part0031
    gPool5p1_pool1Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0034 : BasePool := (.leaf ⟨((-6329, 310, 1678), (-1622,
    -3095,
    -5546), (530, -5770, 3065)), 1, 2, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0035 : BasePool := (.leaf ⟨((-5447, 3250, 1654), (-2270,
    -695,
    -6110), (-2854, -5650, 1703)), 1, 2, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0036 : BasePool := (.node gPool5p1_pool1Part0034
    gPool5p1_pool1Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0037 : BasePool := (.node gPool5p1_pool1Part0033
    gPool5p1_pool1Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0038 : BasePool := (.leaf ⟨((-6457, 770, -826), (770, -505,
    -6490), (-826, -6490, 407)), 1, 2, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0039 : BasePool := (.leaf ⟨((6055, 1630, -1910), (-1214,
    6265,
    1498), (2198, -1030, 6089)), 1, 2, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0040 : BasePool := (.node gPool5p1_pool1Part0038
    gPool5p1_pool1Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0041 : BasePool := (.leaf ⟨((4087, 4270, -2834), (4690,
    -1655,
    4270), (2066, -4690, -4087)), 1, 2, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0042 : BasePool := (.leaf ⟨((6263, -1930, 134), (1370,
    4745,
    4310), (-1366, -4090, 4937)), 1, 2, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0043 : BasePool := (.node gPool5p1_pool1Part0041
    gPool5p1_pool1Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0044 : BasePool := (.node gPool5p1_pool1Part0040
    gPool5p1_pool1Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0045 : BasePool := (.node gPool5p1_pool1Part0037
    gPool5p1_pool1Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0046 : BasePool := (.leaf ⟨((5159, -3730, 1562), (3262,
    5335,
    1966), (-2390, -770, 6055)),
    1, 2, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0047 : BasePool := (.leaf ⟨((5815, 1930, -2330), (-2554,
    425,
    -6022), (-1622, 6250, 1129)), 1, 2,
    15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0048 : BasePool := (.node gPool5p1_pool1Part0046
    gPool5p1_pool1Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0049 : BasePool := (.leaf ⟨((-4345, -4570, 1790), (-1594,
    3575, 5258), (-4642, 3050, -3481)), 1,
    2, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0050 : BasePool := (.leaf ⟨((-4871, -4010, -1778), (-3878,
    2695, 4546), (-2050, 4430, -4375)), 1, 2,
    15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0051 : BasePool := (.node gPool5p1_pool1Part0049
    gPool5p1_pool1Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0052 : BasePool := (.node gPool5p1_pool1Part0048
    gPool5p1_pool1Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0053 : BasePool := (.leaf ⟨((-1015, -5530, -3370), (4474,
    -3065, 3682), (-4682, -1730,
    4249)), 1, 2, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0054 : BasePool := (.leaf ⟨((-5977, 170, -2686), (170,
    -6505,
    -790), (-2686, -790, 5927)),
    1, 2, 20, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0055 : BasePool := (.node gPool5p1_pool1Part0053
    gPool5p1_pool1Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0056 : BasePool := (.leaf ⟨((2695, 5830, -1310), (5866,
    -2855,
    -638), (-1138, -910,
    -6391)), 1, 3, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0057 : BasePool := (.leaf ⟨((4087, 4510, 2434), (4030,
    -905,
    -5090), (-3166, 4670,
    -3337)), 1, 3, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0058 : BasePool := (.node gPool5p1_pool1Part0056
    gPool5p1_pool1Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0059 : BasePool := (.node gPool5p1_pool1Part0055
    gPool5p1_pool1Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0060 : BasePool := (.node gPool5p1_pool1Part0052
    gPool5p1_pool1Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0061 : BasePool := (.node gPool5p1_pool1Part0045
    gPool5p1_pool1Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0062 : BasePool := (.node gPool5p1_pool1Part0030
    gPool5p1_pool1Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0063 : BasePool := (.leaf ⟨((2935, 3670, 4570),
    (-5846, 1465, 2578), (422, -5230, 3929)), 1, 3, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0064 : BasePool := (.leaf ⟨((-6089, -770, 2302), (-2402,
    1015, -6014), (350, -6430, -1225)), 1, 3, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0065 : BasePool := (.node gPool5p1_pool1Part0063
    gPool5p1_pool1Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0066 : BasePool := (.leaf ⟨((5335, -3470, 1570), (3614,
    5465, -202), (-1202, 1030, 6361)), 1, 3, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0067 : BasePool := (.leaf ⟨((-4073, 2830, -4286), (1790,
    -4345,
    -4570), (-4814, -4010, 1927)), 1, 3, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0068 : BasePool := (.node gPool5p1_pool1Part0066
    gPool5p1_pool1Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0069 : BasePool := (.node gPool5p1_pool1Part0065
    gPool5p1_pool1Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0070 : BasePool := (.leaf ⟨((-2183, -3170, -5306),
    (-5650, 3305, 350), (2506, 4690, -3833)), 1, 3, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0071 : BasePool := (.leaf ⟨((3751, 3250, 4282), (-5182,
    3575, 1826), (-1430, -4430, 4615)), 1, 3, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0072 : BasePool := (.node gPool5p1_pool1Part0070
    gPool5p1_pool1Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0073 : BasePool := (.leaf ⟨((-5993, -1190, 2374),
    (-2330, -455, -6110), (1274, -6430, -7)), 1, 3, 19, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0074 : BasePool := (.leaf ⟨((-2665, -5830, 1370), (1126,
    985, 6382), (-5882, 2830, 601)), 1, 3, 20, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0075 : BasePool := (.node gPool5p1_pool1Part0073
    gPool5p1_pool1Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0076 : BasePool := (.node gPool5p1_pool1Part0072
    gPool5p1_pool1Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0077 : BasePool := (.node gPool5p1_pool1Part0069
    gPool5p1_pool1Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0078 : BasePool := (.leaf ⟨((-1735,
    -4870, -4030), (-4342, -2119, 4430), (-4594, 3842, -2665)), 1, 4, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0079 : BasePool := (.leaf ⟨((1289,
    6098, 2030), (610, 1945, -6230), (-6398, 1414, -185)), 1, 4, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0080 : BasePool := (.node gPool5p1_pool1Part0078
    gPool5p1_pool1Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0081 : BasePool := (.leaf ⟨((-5815,
    1070, -2830), (-2942, -569, 5830), (706, 6442, 985)), 1, 4, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0082 : BasePool := (.leaf ⟨((5671, -2378,
    -2270), (250, 4825, -4430), (3278, 3746, 4265)), 1, 4, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0083 : BasePool := (.node gPool5p1_pool1Part0081
    gPool5p1_pool1Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0084 : BasePool := (.node gPool5p1_pool1Part0080
    gPool5p1_pool1Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0085 : BasePool := (.leaf ⟨((-4105, -5110, -70), (-1498,
    1289,
    -6250), (4886, -3898, -1975)), 1, 4, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0086 : BasePool := (.leaf ⟨((-5335, 3530, 1430), (1622,
    -121,
    6350), (3446, 5522, -775)), 1, 4, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0087 : BasePool := (.node gPool5p1_pool1Part0085
    gPool5p1_pool1Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0088 : BasePool := (.leaf ⟨((-1769, -5858, 2350), (3170,
    -2935, -4930), (5458, -194, 3625)), 1, 4, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0089 : BasePool := (.leaf ⟨((5767, -806, 3010), (3094,
    2233,
    -5330), (-370, 6110, 2345)), 1, 4, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0090 : BasePool := (.node gPool5p1_pool1Part0088
    gPool5p1_pool1Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0091 : BasePool := (.node gPool5p1_pool1Part0087
    gPool5p1_pool1Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0092 : BasePool := (.node gPool5p1_pool1Part0084
    gPool5p1_pool1Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0093 : BasePool := (.node gPool5p1_pool1Part0077
    gPool5p1_pool1Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0094 : BasePool := (.leaf ⟨((-6377, -1214, 910), (286,
    -4823,
    -4430), (1490, -4270, 4745)),
    1, 4, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0095 : BasePool := (.leaf ⟨((-5929, 1922, 2030), (1870,
    6265,
    -470), (-2078, 154, -6215)), 1, 4,
    11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0096 : BasePool := (.node gPool5p1_pool1Part0094
    gPool5p1_pool1Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0097 : BasePool := (.leaf ⟨((3751, 5182, -1430), (3250,
    -3575,
    -4430), (-4282, 1826, -4615)), 1,
    4, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0098 : BasePool := (.leaf ⟨((-2473, -4486, -4090), (-5914,
    2777, 530), (1370, 3890, -5095)), 1, 4,
    13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0099 : BasePool := (.node gPool5p1_pool1Part0097
    gPool5p1_pool1Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0100 : BasePool := (.node gPool5p1_pool1Part0096
    gPool5p1_pool1Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0101 : BasePool := (.leaf ⟨((-6025, 2150, 1430), (-1238,
    -5591, 3190), (2266, 2662,
    5545)), 1, 4, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0102 : BasePool := (.leaf ⟨((6295, 82, -1826), (1790, 1049,
    6218), (370, -6470, 985)), 1,
    6, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0103 : BasePool := (.node gPool5p1_pool1Part0101
    gPool5p1_pool1Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0104 : BasePool := (.leaf ⟨((-5705, 2902, 1414), (790,
    4039,
    -5102), (-3130, -4270, -3865)), 1,
    6, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0105 : BasePool := (.leaf ⟨((-3815, -3254, 4222), (3370,
    -5495, -1190), (4130, 1478, 4871)), 1, 6, 3,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0106 : BasePool := (.node gPool5p1_pool1Part0104
    gPool5p1_pool1Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0107 : BasePool := (.node gPool5p1_pool1Part0103
    gPool5p1_pool1Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0108 : BasePool := (.node gPool5p1_pool1Part0100
    gPool5p1_pool1Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0109 : BasePool := (.leaf ⟨((-4585, 3038, 3566), (-370,
    -5209,
    3962), (4670, 2570,
    3815)), 1, 6, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0110 : BasePool := (.leaf ⟨((6215, 2078, -154), (-2030,
    5929,
    -1922), (-470, 1870, 6265)),
    1, 6, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0111 : BasePool := (.node gPool5p1_pool1Part0109
    gPool5p1_pool1Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0112 : BasePool := (.leaf ⟨((3305, 5390, 1730), (-5650,
    3017,
    1394), (350, -2194, 6167)),
    1, 6, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0113 : BasePool := (.leaf ⟨((-3415, 2918, -4774), (-4970,
    -4151, 1018), (-2570, 4150, 4375)), 1, 6,
    6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0114 : BasePool := (.node gPool5p1_pool1Part0112
    gPool5p1_pool1Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0115 : BasePool := (.node gPool5p1_pool1Part0111
    gPool5p1_pool1Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0116 : BasePool := (.leaf ⟨((5945, -2050, 1850), (-1010,
    2473,
    5986), (-2570, -5714,
    1927)), 1, 6, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0117 : BasePool := (.leaf ⟨((6055, -2450, 550), (-2290,
    -5977,
    -1414), (1030, 1114,
    -6377)), 1, 6, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0118 : BasePool := (.node gPool5p1_pool1Part0116
    gPool5p1_pool1Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0119 : BasePool := (.leaf ⟨((-5305, 50, -3850), (-3710,
    1687,
    5134), (1030, 6334,
    -1337)), 1, 6, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0120 : BasePool := (.leaf ⟨((-4745, 2626, 3682), (-4430,
    -1625, -4550), (-910, -5782,
    2951)), 1, 6, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0121 : BasePool := (.node gPool5p1_pool1Part0119
    gPool5p1_pool1Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0122 : BasePool := (.node gPool5p1_pool1Part0118
    gPool5p1_pool1Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0123 : BasePool := (.node gPool5p1_pool1Part0115
    gPool5p1_pool1Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0124 : BasePool := (.node gPool5p1_pool1Part0108
    gPool5p1_pool1Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0125 : BasePool := (.node gPool5p1_pool1Part0093
    gPool5p1_pool1Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0126 : BasePool := (.node gPool5p1_pool1Part0062
    gPool5p1_pool1Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0127 : BasePool := (.leaf ⟨((-4105, 4886,
    -1498), (70, 1975, 6250), (5110, 3898, -1289)), 1, 6, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0128 : BasePool := (.leaf ⟨((-6055, 818, -2374),
    (-2510, -1799, 5782), (70, 6250, 1975)), 1, 6, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0129 : BasePool := (.node gPool5p1_pool1Part0127
    gPool5p1_pool1Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0130 : BasePool := (.leaf ⟨((5095, -530, 4090),
    (-3890, -2777, 4486), (1370, -5914, -2473)), 1, 6, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0131 : BasePool := (.leaf ⟨((6215, -2038, 434), (-470,
    -41, 6538), (-2030, -6230, -185)), 1, 6, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0132 : BasePool := (.node gPool5p1_pool1Part0130
    gPool5p1_pool1Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0133 : BasePool := (.node gPool5p1_pool1Part0129
    gPool5p1_pool1Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0134 : BasePool := (.leaf ⟨((5095, -1370,
    -3890), (4090, 2473, 4486), (530, -5914, 2777)), 1, 6, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0135 : BasePool := (.leaf ⟨((5335, -3338, 1834),
    (3130, 5641, 1162), (-2170, -70, 6185)), 1, 6, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0136 : BasePool := (.node gPool5p1_pool1Part0134
    gPool5p1_pool1Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0137 : BasePool := (.leaf ⟨((6265, -686, -1802),
    (1870, 3655, 5110), (470, -5398, 3689)), 1, 6, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0138 : BasePool := (.leaf ⟨((-6265, -1870, -470), (686,
    -3655, 5398), (-1802, 5110, 3689)), 2, 2, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0139 : BasePool := (.node gPool5p1_pool1Part0137
    gPool5p1_pool1Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0140 : BasePool := (.node gPool5p1_pool1Part0136
    gPool5p1_pool1Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0141 : BasePool := (.node gPool5p1_pool1Part0133
    gPool5p1_pool1Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0142 : BasePool := (.leaf ⟨((5335,
    -3530, 1430), (2854, 5335, 2522), (-2522, -1430, 5879)), 2, 2, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0143 : BasePool := (.leaf ⟨((-5641, -70,
    -3338), (1162, -6185, -1834), (-3130, -2170, 5335)), 2, 2, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0144 : BasePool := (.node gPool5p1_pool1Part0142
    gPool5p1_pool1Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0145 : BasePool := (.leaf ⟨((-6265,
    -1630, 1030), (-1214, 6055, 2198), (-1498, 1910, -6089)), 2, 2, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0146 : BasePool := (.leaf ⟨((-6377, 910,
    1214), (1490, 4745, 4270), (-286, 4430, -4823)), 2, 2, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0147 : BasePool := (.node gPool5p1_pool1Part0145
    gPool5p1_pool1Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0148 : BasePool := (.node gPool5p1_pool1Part0144
    gPool5p1_pool1Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0149 : BasePool := (.leaf ⟨((-6391, 1310, -638), (-1138,
    -2695, 5866), (910, 5830, 2855)), 2, 2, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0150 : BasePool := (.leaf ⟨((-4601, -3890, 2582), (-4418,
    2455, -4174), (1510, -4670, -4345)), 2, 2, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0151 : BasePool := (.node gPool5p1_pool1Part0149
    gPool5p1_pool1Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0152 : BasePool := (.leaf ⟨((-6089, 1030, 2198), (-1498,
    -6265, -1214), (1910, -1630, 6055)), 2, 2, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0153 : BasePool := (.leaf ⟨((-6263, -1730, 866), (1790,
    -6295,
    370), (734, 590, 6487)), 2, 2, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0154 : BasePool := (.node gPool5p1_pool1Part0152
    gPool5p1_pool1Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0155 : BasePool := (.node gPool5p1_pool1Part0151
    gPool5p1_pool1Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0156 : BasePool := (.node gPool5p1_pool1Part0148
    gPool5p1_pool1Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0157 : BasePool := (.node gPool5p1_pool1Part0141
    gPool5p1_pool1Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0158 : BasePool := (.leaf ⟨((5593, 550, 3374), (-2890,
    -2695,
    5230), (1826, -5950, -2057)),
    2, 2, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0159 : BasePool := (.leaf ⟨((1465, 3130, 5570), (6074,
    -2455,
    -218), (1982, 5210, -3449)), 2, 2,
    20, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0160 : BasePool := (.node gPool5p1_pool1Part0158
    gPool5p1_pool1Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0161 : BasePool := (.leaf ⟨((4697, 3410, 3046), (3490,
    -5495,
    770), (2954, 1070, -5753)), 2, 2,
    20, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0162 : BasePool := (.leaf ⟨((-5977, 2450, 1114), (-2290,
    -6055, 1030), (1414, 550, 6377)), 2, 2, 20,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0163 : BasePool := (.node gPool5p1_pool1Part0161
    gPool5p1_pool1Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0164 : BasePool := (.node gPool5p1_pool1Part0160
    gPool5p1_pool1Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0165 : BasePool := (.leaf ⟨((-2809, 1370, -5762), (5462,
    3065,
    -1934), (2290, -5630,
    -2455)), 2, 2, 20, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0166 : BasePool := (.leaf ⟨((-5879, -350, -2878), (1778,
    -5575, -2954), (-2290, -3430,
    5095)), 2, 3, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0167 : BasePool := (.node gPool5p1_pool1Part0165
    gPool5p1_pool1Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0168 : BasePool := (.leaf ⟨((5273, -250, 3886), (1450,
    -5945,
    -2350), (3614, 2750,
    -4727)), 2, 3, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0169 : BasePool := (.leaf ⟨((-5047, -490, -4154), (-1030,
    6455, 490), (4054, 1030,
    -5047)), 2, 3, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0170 : BasePool := (.node gPool5p1_pool1Part0168
    gPool5p1_pool1Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0171 : BasePool := (.node gPool5p1_pool1Part0167
    gPool5p1_pool1Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0172 : BasePool := (.node gPool5p1_pool1Part0164
    gPool5p1_pool1Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0173 : BasePool := (.leaf ⟨((-2407, 530, -6074), (2350,
    -5945,
    -1450), (-5626, -2710, 1993)), 2, 3, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0174 : BasePool := (.leaf ⟨((3817, 610, 5294), (-3730,
    -4345,
    3190),
    (3806, -4870, -2183)), 2, 3, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0175 : BasePool := (.node gPool5p1_pool1Part0173
    gPool5p1_pool1Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0176 : BasePool := (.leaf ⟨((6295, -1730, 590), (146, 2585,
    6022),
    (-1822, -5770, 2521)), 2, 3, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0177 : BasePool := (.leaf ⟨((4649, 170, 4618), (3418,
    -4535,
    -3274), (3110,
    4730, -3305)), 2, 3, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0178 : BasePool := (.node gPool5p1_pool1Part0176
    gPool5p1_pool1Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0179 : BasePool := (.node gPool5p1_pool1Part0175
    gPool5p1_pool1Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0180 : BasePool := (.leaf ⟨((4151, -3490, 3682), (1982,
    5495,
    2974),
    (-4670, -770, 4535)), 2, 3, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0181 : BasePool := (.leaf ⟨((5335, 3730, 770), (974, -55,
    -6482), (-3682,
    5390, -599)), 2, 3, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0182 : BasePool := (.node gPool5p1_pool1Part0180
    gPool5p1_pool1Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0183 : BasePool := (.leaf ⟨((-4039, 4130, -3098), (2402,
    4985,
    3514), (4570,
    1030, -4585)), 2, 3, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0184 : BasePool := (.leaf ⟨((5753, 1070, -2954), (-770,
    -5495,
    -3490), (-3046,
    3410, -4697)), 2, 3, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0185 : BasePool := (.node gPool5p1_pool1Part0183
    gPool5p1_pool1Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0186 : BasePool := (.node gPool5p1_pool1Part0182
    gPool5p1_pool1Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0187 : BasePool := (.node gPool5p1_pool1Part0179
    gPool5p1_pool1Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0188 : BasePool := (.node gPool5p1_pool1Part0172
    gPool5p1_pool1Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0189 : BasePool := (.node gPool5p1_pool1Part0157
    gPool5p1_pool1Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0190 : BasePool := (.leaf ⟨((-5417, 3670,
    -394), (1850, 3305, 5350), (3194, 4310, -3767)), 2, 3, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0191 : BasePool := (.leaf ⟨((-4345, -4570,
    -1790), (-1594, 3575, -5258), (4642, -3050, -3481)), 2, 3, 19, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0192 : BasePool := (.node gPool5p1_pool1Part0190
    gPool5p1_pool1Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0193 : BasePool := (.leaf ⟨((-6487,
    866, 370), (-734, -6263, 1790), (590, 1730, 6295)), 2, 4, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0194 : BasePool := (.leaf ⟨((-5417, 2506,
    -2710), (-3494, -5033, 2330), (-1190, 3370, 5495)), 2, 4, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0195 : BasePool := (.node gPool5p1_pool1Part0193
    gPool5p1_pool1Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0196 : BasePool := (.node gPool5p1_pool1Part0192
    gPool5p1_pool1Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0197 : BasePool := (.leaf ⟨((-5417, -3494, 1190), (-2506,
    5033, 3370), (-2710, 2330, -5495)), 2, 4, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0198 : BasePool := (.leaf ⟨((-6265, 470, 1870), (1802,
    3689,
    5110), (-686, 5398, -3655)), 2, 4, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0199 : BasePool := (.node gPool5p1_pool1Part0197
    gPool5p1_pool1Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0200 : BasePool := (.leaf ⟨((-2441, 1738, -5830), (1210,
    6295,
    1370), (5962, -566, -2665)), 2, 4, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0201 : BasePool := (.leaf ⟨((-4361, -902, -4810), (-4550,
    -1625, 4430), (-1802, 6286, 455)), 2, 4, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0202 : BasePool := (.node gPool5p1_pool1Part0200
    gPool5p1_pool1Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0203 : BasePool := (.node gPool5p1_pool1Part0199
    gPool5p1_pool1Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0204 : BasePool := (.node gPool5p1_pool1Part0196
    gPool5p1_pool1Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0205 : BasePool := (.leaf ⟨((-6377, -1214, -910), (286,
    -4823,
    4430), (-1490, 4270, 4745)), 2, 4,
    9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0206 : BasePool := (.leaf ⟨((-601, -6382, -1370), (-2830,
    -985, 5830), (-5882, 1126, -2665)), 2, 4, 10,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0207 : BasePool := (.node gPool5p1_pool1Part0205
    gPool5p1_pool1Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0208 : BasePool := (.leaf ⟨((2521, 6022, 590), (-5770,
    2585,
    -1730), (-1822, 146, 6295)), 2, 4, 11,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0209 : BasePool := (.leaf ⟨((-3065, -1730, -5530), (-3682,
    -4249, 3370), (-4474, 4682, 1015)), 2, 4, 12,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0210 : BasePool := (.node gPool5p1_pool1Part0208
    gPool5p1_pool1Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0211 : BasePool := (.node gPool5p1_pool1Part0207
    gPool5p1_pool1Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0212 : BasePool := (.leaf ⟨((-1673, -2486, -5830), (-6314,
    1177, 1310), (550, 5950, -2695)),
    2, 4, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0213 : BasePool := (.leaf ⟨((-5641, 3338, 70), (3130, 5335,
    -2170), (-1162, -1834, -6185)), 2, 4,
    12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0214 : BasePool := (.node gPool5p1_pool1Part0212
    gPool5p1_pool1Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0215 : BasePool := (.leaf ⟨((-2569, -3958, -4550), (-1030,
    -4585, 4570), (-5942, 2506, 1175)), 2,
    4, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0216 : BasePool := (.leaf ⟨((-6377, 286, 1490), (1214,
    4823,
    4270), (-910, 4430, -4745)), 2, 4, 19,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0217 : BasePool := (.node gPool5p1_pool1Part0215
    gPool5p1_pool1Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0218 : BasePool := (.node gPool5p1_pool1Part0214
    gPool5p1_pool1Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0219 : BasePool := (.node gPool5p1_pool1Part0211
    gPool5p1_pool1Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0220 : BasePool := (.node gPool5p1_pool1Part0204
    gPool5p1_pool1Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0221 : BasePool := (.leaf ⟨((-6473, -86, -1030), (-986,
    2473,
    5990), (310,
    6070, -2455)), 2, 4, 19, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0222 : BasePool := (.leaf ⟨((3047, 5654, -1310), (3446,
    -2953,
    -4730), (-4670,
    1510, -4345)), 2, 4, 20, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0223 : BasePool := (.node gPool5p1_pool1Part0221
    gPool5p1_pool1Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0224 : BasePool := (.leaf ⟨((-5209, -838, -3890), (-3670,
    -1465, 5230),
    (-1538, 6334, 695)), 2, 4, 20, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0225 : BasePool := (.leaf ⟨((-2695, -5830, -1310), (-550,
    1673, -6314),
    (5950, -2486, -1177)), 2, 6, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0226 : BasePool := (.node gPool5p1_pool1Part0224
    gPool5p1_pool1Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0227 : BasePool := (.node gPool5p1_pool1Part0223
    gPool5p1_pool1Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0228 : BasePool := (.leaf ⟨((2455, -1934, 5762), (-5630,
    -3065, 1370), (2290, -5462, -2809)), 2, 6, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0229 : BasePool := (.leaf ⟨((-985, -6442, 706), (5830,
    -569,
    2942), (-2830, 1070, 5815)), 2, 6, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0230 : BasePool := (.node gPool5p1_pool1Part0228
    gPool5p1_pool1Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0231 : BasePool := (.leaf ⟨((-2345, -5330, -3010), (6110,
    -2233, -806), (-370, -3094, 5767)), 2, 6, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0232 : BasePool := (.leaf ⟨((-4745, 1930, -4090), (-1370,
    -6263, -1366), (-4310, -134, 4937)), 2, 6, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0233 : BasePool := (.node gPool5p1_pool1Part0231
    gPool5p1_pool1Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0234 : BasePool := (.node gPool5p1_pool1Part0230
    gPool5p1_pool1Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0235 : BasePool := (.node gPool5p1_pool1Part0227
    gPool5p1_pool1Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0236 : BasePool := (.leaf ⟨((6185,
    -1834, 1162), (2170, 5335, -3130), (-70, 3338, 5641)), 2, 6, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0237 : BasePool := (.leaf ⟨((-5305, -1402,
    3586), (3110, 2039, 5398), (-2270, 6070, -985)), 2, 6, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0238 : BasePool := (.node gPool5p1_pool1Part0236
    gPool5p1_pool1Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0239 : BasePool := (.leaf ⟨((-6055, 2450,
    550), (1630, 2743, 5726), (1910, 5426, -3143)), 2, 6, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0240 : BasePool := (.leaf ⟨((-4535, 4198, 2186),
    (4730, 3911, 2302), (170, 3170, -5735)), 2, 6, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0241 : BasePool := (.node gPool5p1_pool1Part0239
    gPool5p1_pool1Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0242 : BasePool := (.node gPool5p1_pool1Part0238
    gPool5p1_pool1Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0243 : BasePool := (.leaf ⟨((4585, 3514,
    3098), (-1030, 4985, -4130), (-4570, 2402, 4039)), 2, 6, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0244 : BasePool := (.leaf ⟨((-3815, 3142,
    -4306), (3370, -2681, -4942), (-4130, -5090, -55)), 2, 6, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0245 : BasePool := (.node gPool5p1_pool1Part0243
    gPool5p1_pool1Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0246 : BasePool := (.leaf ⟨((6455,
    -1030, 490), (-490, -5047, -4154), (1030, 4054, -5047)), 2, 6, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0247 : BasePool := (.leaf ⟨((4745, 1370,
    -4310), (1930, -6263, 134), (-4090, -1366, -4937)), 2, 6, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0248 : BasePool := (.node gPool5p1_pool1Part0246
    gPool5p1_pool1Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0249 : BasePool := (.node gPool5p1_pool1Part0245
    gPool5p1_pool1Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0250 : BasePool := (.node gPool5p1_pool1Part0242
    gPool5p1_pool1Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0251 : BasePool := (.node gPool5p1_pool1Part0235
    gPool5p1_pool1Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0252 : BasePool := (.node gPool5p1_pool1Part0220
    gPool5p1_pool1Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0253 : BasePool := (.node gPool5p1_pool1Part0189
    gPool5p1_pool1Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0254 : BasePool := (.node gPool5p1_pool1Part0126
    gPool5p1_pool1Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0255 : BasePool := (.leaf ⟨((-6055, 2390, -770), (-1450,
    -1687, 6166), (2050, 5866,
    2087)), 2, 6, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0256 : BasePool := (.leaf ⟨((-6055, -1030, 2290), (550,
    -6377,
    -1414), (2450, -1114,
    5977)), 2, 6, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0257 : BasePool := (.node gPool5p1_pool1Part0255
    gPool5p1_pool1Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0258 : BasePool := (.leaf ⟨((-6505, -58, -806), (-790,
    -919,
    6442), (-170, 6490,
    905)), 2, 6, 19, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0259 : BasePool := (.leaf ⟨((6295, 1510, -1030), (-1370,
    6343,
    926), (1210, -674, 6407)), 2,
    6, 19, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0260 : BasePool := (.node gPool5p1_pool1Part0258
    gPool5p1_pool1Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0261 : BasePool := (.node gPool5p1_pool1Part0257
    gPool5p1_pool1Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0262 : BasePool := (.leaf ⟨((1945, 4618, 4226), (4790,
    1751,
    -4118), (-4030, 4310,
    -2855)), 2, 6, 19, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0263 : BasePool := (.leaf ⟨((6167, -350, -2194), (-1730,
    3305,
    -5390), (1394, 5650,
    3017)), 3, 2, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0264 : BasePool := (.node gPool5p1_pool1Part0262
    gPool5p1_pool1Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0265 : BasePool := (.leaf ⟨((-6089, 1910, 1498), (-2198,
    -6055, -1214), (1030,
    -1630, 6265)), 3, 2, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0266 : BasePool := (.leaf ⟨((3529, 3890, 3922), (-3778,
    5095,
    -1654), (-4030, -1370,
    4985)), 3, 2, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0267 : BasePool := (.node gPool5p1_pool1Part0265
    gPool5p1_pool1Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0268 : BasePool := (.node gPool5p1_pool1Part0264
    gPool5p1_pool1Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0269 : BasePool := (.node gPool5p1_pool1Part0261
    gPool5p1_pool1Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0270 : BasePool := (.leaf ⟨((-1673, -550, -6314), (-5830,
    2695,
    1310), (2486, 5950, -1177)), 3, 2, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0271 : BasePool := (.leaf ⟨((2935, 5630, 1630), (-4286,
    3305,
    -3698),
    (-3998, 590, 5161)), 3, 2, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0272 : BasePool := (.node gPool5p1_pool1Part0270
    gPool5p1_pool1Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0273 : BasePool := (.leaf ⟨((3049, -490, 5782), (5782,
    -295,
    -3074),
    (490, 6530, 295)), 3, 2, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0274 : BasePool := (.leaf ⟨((4457, -3470, 3326), (2290,
    -2455,
    -5630), (4226,
    4990, -457)), 3, 2, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0275 : BasePool := (.node gPool5p1_pool1Part0273
    gPool5p1_pool1Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0276 : BasePool := (.node gPool5p1_pool1Part0272
    gPool5p1_pool1Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0277 : BasePool := (.leaf ⟨((5447, -2270, -2854), (3250,
    695,
    5650),
    (-1654, -6110, 1703)), 3, 2, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0278 : BasePool := (.leaf ⟨((601, -2830, -5882), (6382,
    -985,
    1126),
    (-1370, -5830, 2665)), 3, 2, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0279 : BasePool := (.node gPool5p1_pool1Part0277
    gPool5p1_pool1Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0280 : BasePool := (.leaf ⟨((2473, 5990, -986), (-6070,
    2455,
    -310),
    (86, 1030, 6473)), 3, 2, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0281 : BasePool := (.leaf ⟨((5735, 3130, 530), (-1766,
    4055,
    -4838), (-2638,
    4090, 4391)), 3, 2, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0282 : BasePool := (.node gPool5p1_pool1Part0280
    gPool5p1_pool1Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0283 : BasePool := (.node gPool5p1_pool1Part0279
    gPool5p1_pool1Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0284 : BasePool := (.node gPool5p1_pool1Part0276
    gPool5p1_pool1Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0285 : BasePool := (.node gPool5p1_pool1Part0269
    gPool5p1_pool1Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0286 : BasePool := (.leaf ⟨((6103, -2350, -446),
    (-2270, -5305, -3110), (754, 3050, -5753)), 3, 2, 19, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0287 : BasePool := (.leaf ⟨((-4999, -1010, 4118),
    (1118, -6455, -226), (4090, 530, 5095)), 3, 2, 19, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0288 : BasePool := (.node gPool5p1_pool1Part0286
    gPool5p1_pool1Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0289 : BasePool := (.leaf ⟨((-6055, 1030, -2290),
    (2506, 2855, -5342), (158, -5810, -3031)), 3, 2, 20, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0290 : BasePool := (.leaf ⟨((-3865, 1930, -4930),
    (5066, -425, -4138), (-1538, -6250, -1241)), 3, 3, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0291 : BasePool := (.node gPool5p1_pool1Part0289
    gPool5p1_pool1Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0292 : BasePool := (.node gPool5p1_pool1Part0288
    gPool5p1_pool1Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0293 : BasePool := (.leaf ⟨((-4375,
    -2570, -4150), (-2314, -3815, 4802), (-4298, 4670, 1639)), 3, 3, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0294 : BasePool := (.leaf ⟨((-4745,
    -4270, -1490), (-2114, 185, 6202), (-3998, 4970, -1511)), 3, 3, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0295 : BasePool := (.node gPool5p1_pool1Part0293
    gPool5p1_pool1Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0296 : BasePool := (.leaf ⟨((-5353, 1930, 3254), (470,
    -5255,
    3890), (3754, 3410, 4153)), 3, 3, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0297 : BasePool := (.leaf ⟨((5303,
    3850, -154), (3850, -5305, -50), (-154, -50, -6553)), 3, 3, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0298 : BasePool := (.node gPool5p1_pool1Part0296
    gPool5p1_pool1Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0299 : BasePool := (.node gPool5p1_pool1Part0295
    gPool5p1_pool1Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0300 : BasePool := (.node gPool5p1_pool1Part0292
    gPool5p1_pool1Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0301 : BasePool := (.leaf ⟨((5047, -1030, 4054), (-490,
    -6455,
    -1030), (4154, 490, -5047)), 3, 3, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0302 : BasePool := (.leaf ⟨((6215, -1370, -1570), (1594,
    -55,
    6358), (-1342, -6410, 281)), 3, 3, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0303 : BasePool := (.node gPool5p1_pool1Part0301
    gPool5p1_pool1Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0304 : BasePool := (.leaf ⟨((5705, 3130, -790), (1414,
    -3865,
    -5102), (-2902, 4270, -4039)), 3, 3, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0305 : BasePool := (.leaf ⟨((6473, 310, 986), (-1030, 2455,
    5990), (-86, -6070, 2473)), 3, 3, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0306 : BasePool := (.node gPool5p1_pool1Part0304
    gPool5p1_pool1Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0307 : BasePool := (.node gPool5p1_pool1Part0303
    gPool5p1_pool1Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0308 : BasePool := (.leaf ⟨((-4937, 4310, -134), (4090,
    4745,
    1930), (1366, 1370, -6263)), 3, 3, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0309 : BasePool := (.leaf ⟨((-4409, -4690, -1238), (3262,
    -4105, 3934), (-3590, 2030, 5095)), 3, 3, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0310 : BasePool := (.node gPool5p1_pool1Part0308
    gPool5p1_pool1Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0311 : BasePool := (.leaf ⟨((4999, 3110, -2882), (1318,
    3095,
    5626), (4030, -4870, 1735)), 3, 3, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0312 : BasePool := (.leaf ⟨((-6119, -1930, 1342), (-58,
    3865,
    5294), (-2350, 4930, -3625)), 3, 3, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0313 : BasePool := (.node gPool5p1_pool1Part0311
    gPool5p1_pool1Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0314 : BasePool := (.node gPool5p1_pool1Part0310
    gPool5p1_pool1Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0315 : BasePool := (.node gPool5p1_pool1Part0307
    gPool5p1_pool1Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0316 : BasePool := (.node gPool5p1_pool1Part0300
    gPool5p1_pool1Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0317 : BasePool := (.node gPool5p1_pool1Part0285
    gPool5p1_pool1Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0318 : BasePool := (.leaf ⟨((4135, 4730, 1870), (4906,
    -4345,
    142), (1342, 1310,
    -6281)), 3, 3, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0319 : BasePool := (.leaf ⟨((4825, -1570, 4150), (3694,
    -1975,
    -5042), (2458, 6050,
    -569)), 3, 3, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0320 : BasePool := (.node gPool5p1_pool1Part0318
    gPool5p1_pool1Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0321 : BasePool := (.leaf ⟨((-6263, 1490, 1234), (-50,
    4055,
    -5150), (-1934,
    -4930, -3863)), 3, 3, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0322 : BasePool := (.leaf ⟨((3943, 5210, 526), (-4310,
    2855,
    4030), (2974, -2770,
    5143)), 3, 3, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0323 : BasePool := (.node gPool5p1_pool1Part0321
    gPool5p1_pool1Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0324 : BasePool := (.node gPool5p1_pool1Part0320
    gPool5p1_pool1Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0325 : BasePool := (.leaf ⟨((-2665, -1370, -5830), (-566,
    -6295, 1738),
    (-5962, 1210, 2441)), 3, 3, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0326 : BasePool := (.leaf ⟨((4121, -4430, 2522), (-4622,
    -4615, -554),
    (2150, -1430, -6025)), 3, 3, 19, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0327 : BasePool := (.node gPool5p1_pool1Part0325
    gPool5p1_pool1Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0328 : BasePool := (.leaf ⟨((3625, -4930, 2350), (194,
    2935,
    5858),
    (-5458, -3170, 1769)), 3, 3, 20, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0329 : BasePool := (.leaf ⟨((-2681, -4942, 3370), (5090,
    55,
    4130), (-3142,
    4306, 3815)), 3, 4, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0330 : BasePool := (.node gPool5p1_pool1Part0328
    gPool5p1_pool1Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0331 : BasePool := (.node gPool5p1_pool1Part0327
    gPool5p1_pool1Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0332 : BasePool := (.node gPool5p1_pool1Part0324
    gPool5p1_pool1Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0333 : BasePool := (.leaf ⟨((-6553, 154, 50), (154, 5303,
    3850), (50, 3850, -5305)), 3, 4, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0334 : BasePool := (.leaf ⟨((4103, 3946, -3250), (-3754,
    -503,
    -5350),
    (-3470, 5210, 1945)), 3, 4, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0335 : BasePool := (.node gPool5p1_pool1Part0333
    gPool5p1_pool1Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0336 : BasePool := (.leaf ⟨((-5305, -3710, -1030), (-3682,
    5401,
    -490), (1126, 182, -6455)), 3, 4, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0337 : BasePool := (.leaf ⟨((5161, 3302, -2330), (1370,
    -4985,
    -4030),
    (-3802, 2686, -4615)), 3, 4, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0338 : BasePool := (.node gPool5p1_pool1Part0336
    gPool5p1_pool1Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0339 : BasePool := (.node gPool5p1_pool1Part0335
    gPool5p1_pool1Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0340 : BasePool := (.leaf ⟨((55, 3110, 5770), (6218, 1801,
    -1030), (-2074, 5482, -2935)), 3, 4, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0341 : BasePool := (.leaf ⟨((4919, -842, 4250), (4310, 295,
    -4930),
    (442, 6494, 775)), 3, 4, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0342 : BasePool := (.node gPool5p1_pool1Part0340
    gPool5p1_pool1Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0343 : BasePool := (.leaf ⟨((-2473, -86, -6070), (986,
    -6473,
    -310),
    (-5990, -1030, 2455)), 3, 4, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0344 : BasePool := (.leaf ⟨((-3479, -1078, -5450), (-4250,
    -3625, 3430),
    (-3578, 5354, 1225)), 3, 4, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0345 : BasePool := (.node gPool5p1_pool1Part0343
    gPool5p1_pool1Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0346 : BasePool := (.node gPool5p1_pool1Part0342
    gPool5p1_pool1Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0347 : BasePool := (.node gPool5p1_pool1Part0339
    gPool5p1_pool1Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0348 : BasePool := (.node gPool5p1_pool1Part0332
    gPool5p1_pool1Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0349 : BasePool := (.leaf ⟨((-887, -5734,
    -3050), (-5734, 2137, -2350), (3050, 2350, -5305)), 3, 4, 20, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0350 : BasePool := (.leaf ⟨((-5465, -202,
    -3614), (-1030, 6361, 1202), (3470, 1570, -5335)), 3, 6, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0351 : BasePool := (.node gPool5p1_pool1Part0349
    gPool5p1_pool1Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0352 : BasePool := (.leaf ⟨((4265, 4474,
    -2182), (4870, -4345, 610), (-1030, -2018, -6151)), 3, 6, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0353 : BasePool := (.leaf ⟨((2455, -622, 6046),
    (-4990, -3929, 1622), (3470, -5210, -1945)), 3, 6, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0354 : BasePool := (.node gPool5p1_pool1Part0352
    gPool5p1_pool1Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0355 : BasePool := (.node gPool5p1_pool1Part0351
    gPool5p1_pool1Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0356 : BasePool := (.leaf ⟨((4375,
    1778, 4546), (2050, 4871, -3878), (-4430, 4010, 2695)), 3, 6, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0357 : BasePool := (.leaf ⟨((-1625, -5038,
    -3866), (6050, -2441, 638), (-1930, -3410, 5255)), 3, 6, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0358 : BasePool := (.node gPool5p1_pool1Part0356
    gPool5p1_pool1Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0359 : BasePool := (.leaf ⟨((215, 4558,
    4706), (-530, -4681, 4558), (6530, -530, 215)), 3, 6, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0360 : BasePool := (.leaf ⟨((4135, -1342, 4906),
    (1870, 6281, 142), (-4730, 1310, 4345)), 3, 6, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0361 : BasePool := (.node gPool5p1_pool1Part0359
    gPool5p1_pool1Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0362 : BasePool := (.node gPool5p1_pool1Part0358
    gPool5p1_pool1Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0363 : BasePool := (.node gPool5p1_pool1Part0355
    gPool5p1_pool1Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0364 : BasePool := (.leaf ⟨((-1465,
    838, -6334), (3670, -5209, -1538), (-5230, -3890, 695)), 3, 6, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0365 : BasePool := (.leaf ⟨((-5335, 3682,
    974), (770, -599, 6482), (3730, 5390, 55)), 3, 6, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0366 : BasePool := (.node gPool5p1_pool1Part0364
    gPool5p1_pool1Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0367 : BasePool := (.leaf ⟨((-6265, -746, 1778),
    (1030, 3815, 5230), (-1630, 5278, -3529)), 3, 6, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0368 : BasePool := (.leaf ⟨((-6295, -146, -1822),
    (-1730, 2585, 5770), (590, 6022, -2521)), 3, 6, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0369 : BasePool := (.node gPool5p1_pool1Part0367
    gPool5p1_pool1Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0370 : BasePool := (.node gPool5p1_pool1Part0366
    gPool5p1_pool1Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0371 : BasePool := (.leaf ⟨((6455, 1030,
    -490), (490, -5047, -4154), (-1030, 4054, -5047)), 3, 6, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0372 : BasePool := (.leaf ⟨((6025, -1906,
    -1742), (1570, 6215, -1370), (2050, 842, 6169)), 3, 6, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0373 : BasePool := (.node gPool5p1_pool1Part0371
    gPool5p1_pool1Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0374 : BasePool := (.leaf ⟨((6505, 530,
    610), (-530, -937, 6466), (610, -6466, -887)), 3, 6, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0375 : BasePool := (.leaf ⟨((-5945, -1450, 2350),
    (250, 5273, 3886), (-2750, 3614, -4727)), 3, 6, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0376 : BasePool := (.node gPool5p1_pool1Part0374
    gPool5p1_pool1Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0377 : BasePool := (.node gPool5p1_pool1Part0373
    gPool5p1_pool1Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0378 : BasePool := (.node gPool5p1_pool1Part0370
    gPool5p1_pool1Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0379 : BasePool := (.node gPool5p1_pool1Part0363
    gPool5p1_pool1Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0380 : BasePool := (.node gPool5p1_pool1Part0348
    gPool5p1_pool1Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0381 : BasePool := (.node gPool5p1_pool1Part0317
    gPool5p1_pool1Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0382 : BasePool := (.leaf ⟨((-1945, -350, -6250), (-610,
    -6503, 554), (-6230, 746, 1897)), 3, 6,
    17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0383 : BasePool := (.leaf ⟨((6055, -1630, -1910), (2450,
    2743,
    5426), (-550, -5726, 3143)), 3, 6, 17,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0384 : BasePool := (.node gPool5p1_pool1Part0382
    gPool5p1_pool1Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0385 : BasePool := (.leaf ⟨((4345, -3886, 2998), (2830,
    5255,
    2710), (-4010, -502, 5161)), 3, 6, 18,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0386 : BasePool := (.leaf ⟨((-6505, -170, -790), (-170,
    -5977,
    2686), (-790, 2686, 5927)), 3, 6, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0387 : BasePool := (.node gPool5p1_pool1Part0385
    gPool5p1_pool1Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0388 : BasePool := (.node gPool5p1_pool1Part0384
    gPool5p1_pool1Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0389 : BasePool := (.leaf ⟨((6025, 1238, 2266), (-2150,
    5591,
    2662), (-1430, -3190, 5545)), 3, 6,
    19, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0390 : BasePool := (.leaf ⟨((4535, 3886, 2702), (-4670,
    3065,
    3430), (770, -4298, 4889)), 3, 6, 19,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0391 : BasePool := (.node gPool5p1_pool1Part0389
    gPool5p1_pool1Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0392 : BasePool := (.leaf ⟨((6555, 0, 0), (0, 6555, 0), (0,
    0,
    6555)), 0, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0393 : BasePool := (.leaf ⟨((-345,
    6210, 2070), (6210, -345, 2070), (2070, 2070, -5865)), 0, 0, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0394 : BasePool := (.node gPool5p1_pool1Part0392
    gPool5p1_pool1Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0395 : BasePool := (.node gPool5p1_pool1Part0391
    gPool5p1_pool1Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0396 : BasePool := (.node gPool5p1_pool1Part0388
    gPool5p1_pool1Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0397 : BasePool := (.leaf ⟨((-5865, -2070, 2070), (-2070,
    -345, -6210), (2070, -6210, -345)), 0, 0, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0398 : BasePool := (.leaf ⟨((-855, 6270, 1710), (3990,
    -855,
    5130), (5130, 1710, -3705)), 0, 0, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0399 : BasePool := (.node gPool5p1_pool1Part0397
    gPool5p1_pool1Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0400 : BasePool := (.leaf ⟨((-4807, 4370, 874), (-874,
    -2185,
    6118), (4370, 4370, 2185)), 2, 2, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0401 : BasePool := (.leaf ⟨((1955, -5980, -1840), (-5060,
    -2645, 3220), (-3680, 460, -5405)), 1, 0, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0402 : BasePool := (.node gPool5p1_pool1Part0400
    gPool5p1_pool1Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0403 : BasePool := (.node gPool5p1_pool1Part0399
    gPool5p1_pool1Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0404 : BasePool := (.leaf ⟨((-5405, -3680, 460), (-1840,
    1955,
    -5980), (3220, -5060, -2645)), 1, 0, 17,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0405 : BasePool := (.leaf ⟨((5405, -3220, 1840), (460,
    -2645,
    -5980), (3680, 5060, -1955)), 2, 0, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0406 : BasePool := (.node gPool5p1_pool1Part0404
    gPool5p1_pool1Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0407 : BasePool := (.leaf ⟨((5605, 1520, 3040), (-1520,
    6365,
    -380), (-3040, -380, 5795)), 3, 0, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0408 : BasePool := (.leaf ⟨((-5035, 4180, 380), (-380,
    -1045,
    6460), (4180, 4940, 1045)), 3, 0, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0409 : BasePool := (.node gPool5p1_pool1Part0407
    gPool5p1_pool1Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0410 : BasePool := (.node gPool5p1_pool1Part0406
    gPool5p1_pool1Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0411 : BasePool := (.node gPool5p1_pool1Part0403
    gPool5p1_pool1Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0412 : BasePool := (.node gPool5p1_pool1Part0396
    gPool5p1_pool1Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0413 : BasePool := (.leaf ⟨((-3325, 5320, -1900), (-3800,
    -475, 5320), (4180, 3800,
    3325)), 3, 0, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0414 : BasePool := (.leaf ⟨((-3325, 1900, 5320), (-4180,
    3325,
    -3800), (-3800, -5320,
    -475)), 4, 0, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0415 : BasePool := (.node gPool5p1_pool1Part0413
    gPool5p1_pool1Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0416 : BasePool := (.leaf ⟨((-5035, -380, 4180), (-4180,
    1045,
    -4940), (-380,
    -6460, -1045)), 4, 0, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0417 : BasePool := (.leaf ⟨((-5175, 2070, -3450), (414,
    5865,
    2898), (4002, 2070,
    -4761)), 0, 3, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0418 : BasePool := (.node gPool5p1_pool1Part0416
    gPool5p1_pool1Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0419 : BasePool := (.node gPool5p1_pool1Part0415
    gPool5p1_pool1Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0420 : BasePool := (.leaf ⟨((-5175, -1518, 3726), (-3450,
    -1449, -5382),
    (2070, -6210, 345)), 0, 5, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0421 : BasePool := (.leaf ⟨((345, 5382, 3726), (-6210,
    1449,
    -1518), (-2070,
    -3450, 5175)), 0, 5, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0422 : BasePool := (.node gPool5p1_pool1Part0420
    gPool5p1_pool1Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0423 : BasePool := (.leaf ⟨((5605, 3040, -1520), (-3040,
    5795,
    380), (1520,
    380, 6365)), 1, 0, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0424 : BasePool := (.leaf ⟨((-6327, 114, -1710), (-1710,
    -855,
    6270), (-114, 6498,
    855)), 0, 1, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0425 : BasePool := (.node gPool5p1_pool1Part0423
    gPool5p1_pool1Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0426 : BasePool := (.node gPool5p1_pool1Part0422
    gPool5p1_pool1Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0427 : BasePool := (.node gPool5p1_pool1Part0419
    gPool5p1_pool1Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0428 : BasePool := (.leaf ⟨((-5529, -3078, 1710), (3078,
    -2679,
    5130), (-1710, 5130, 3705)), 0, 4, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0429 : BasePool := (.leaf ⟨((3591, 3762, -3990), (1938,
    3591,
    5130),
    (5130, -3990, 855)), 0, 4, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0430 : BasePool := (.node gPool5p1_pool1Part0428
    gPool5p1_pool1Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0431 : BasePool := (.leaf ⟨((-5175, 3450, -2070), (1518,
    -1449,
    -6210), (-3726, -5382, 345)), 0, 4, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0432 : BasePool := (.leaf ⟨((-1881, 6270, 342), (1710, 855,
    -6270),
    (-6042, -1710, -1881)), 0, 2, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0433 : BasePool := (.node gPool5p1_pool1Part0431
    gPool5p1_pool1Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0434 : BasePool := (.node gPool5p1_pool1Part0430
    gPool5p1_pool1Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0435 : BasePool := (.leaf ⟨((855, -3990, -5130), (-5130,
    -3591, 1938), (-3990, 3762, -3591)), 0, 6, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0436 : BasePool := (.leaf ⟨((4503, 1710, -4446), (-4446,
    3705,
    -3078), (1710, 5130, 3705)), 0, 2, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0437 : BasePool := (.node gPool5p1_pool1Part0435
    gPool5p1_pool1Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0438 : BasePool := (.leaf ⟨((5445, -3600, 600), (3600,
    5475,
    180), (-600, 180, 6525)), 0, 0, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0439 : BasePool := (.leaf ⟨((6525, 180, 600), (180, 5475,
    -3600), (-600,
    3600, 5445)), 0, 0, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0440 : BasePool := (.node gPool5p1_pool1Part0438
    gPool5p1_pool1Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0441 : BasePool := (.node gPool5p1_pool1Part0437
    gPool5p1_pool1Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0442 : BasePool := (.node gPool5p1_pool1Part0434
    gPool5p1_pool1Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0443 : BasePool := (.node gPool5p1_pool1Part0427
    gPool5p1_pool1Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0444 : BasePool := (.node gPool5p1_pool1Part0412
    gPool5p1_pool1Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0445 : BasePool := (.leaf ⟨((4395, -3060,
    3780), (-3780, -5355, 60), (3060, -2220, -5355)), 0, 0, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0446 : BasePool := (.leaf ⟨((3645, -5220, 1560),
    (-2340, 195, 6120), (-4920, -3960, -1755)), 0, 0, 19, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0447 : BasePool := (.node gPool5p1_pool1Part0445
    gPool5p1_pool1Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0448 : BasePool := (.leaf ⟨((2645, -3220,
    -5060), (-4508, -4715, 644), (-3956, 3220, -4117)), 2, 3, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0449 : BasePool := (.leaf ⟨((5405, 1472,
    -3404), (3680, -2875, 4600), (-460, -5704, -3197)), 2, 5, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0450 : BasePool := (.node gPool5p1_pool1Part0448
    gPool5p1_pool1Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0451 : BasePool := (.node gPool5p1_pool1Part0447
    gPool5p1_pool1Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0452 : BasePool := (.leaf ⟨((-3611, 5152, -1840), (5152,
    2461,
    -3220), (-1840, -3220, -5405)), 2, 1, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0453 : BasePool := (.leaf ⟨((5405, 3680, 460), (1472,
    -2875,
    5704), (3404, -4600, -3197)), 2, 3, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0454 : BasePool := (.node gPool5p1_pool1Part0452
    gPool5p1_pool1Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0455 : BasePool := (.leaf ⟨((-1955, -3680, 5060), (3680,
    3611,
    4048), (-5060, 4048, 989)), 2, 5, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0456 : BasePool := (.leaf ⟨((805,
    5704, 3128), (6440, -253, -1196), (-920, 3220, -5635)), 2, 6, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0457 : BasePool := (.node gPool5p1_pool1Part0455
    gPool5p1_pool1Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0458 : BasePool := (.node gPool5p1_pool1Part0454
    gPool5p1_pool1Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0459 : BasePool := (.node gPool5p1_pool1Part0451
    gPool5p1_pool1Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0460 : BasePool := (.leaf ⟨((805, -920, -6440), (-3128,
    5635,
    -1196), (5704, 3220, 253)), 1, 3, 20, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0461 : BasePool := (.leaf ⟨((-2875, -184, 5888), (4600,
    -4163,
    2116), (3680, 5060, 1955)), 1, 5, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0462 : BasePool := (.node gPool5p1_pool1Part0460
    gPool5p1_pool1Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0463 : BasePool := (.leaf ⟨((5405, -1840, 3220), (1840,
    -3611,
    -5152), (3220, 5152, -2461)), 2, 6, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0464 : BasePool := (.leaf ⟨((-5405, -3404, 1472), (-460,
    3197,
    5704), (-3680, 4600, -2875)), 2, 6, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0465 : BasePool := (.node gPool5p1_pool1Part0463
    gPool5p1_pool1Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0466 : BasePool := (.node gPool5p1_pool1Part0462
    gPool5p1_pool1Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0467 : BasePool := (.leaf ⟨((5405, 3680, 460), (3680,
    -5221,
    -1472), (-460, 1472, -6371)), 2, 6, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0468 : BasePool := (.leaf ⟨((2645, 3220, -5060), (4508,
    -4715,
    -644), (-3956, -3220, -4117)), 4, 3, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0469 : BasePool := (.node gPool5p1_pool1Part0467
    gPool5p1_pool1Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0470 : BasePool := (.leaf ⟨((1219, -5980, -2392), (-5980,
    -1955, 1840), (-2392, 1840, -5819)), 4, 3, 18,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0471 : BasePool := (.leaf ⟨((-6187, -2116, -460), (-460,
    2645,
    -5980), (2116, -5612, -2645)), 1, 1, 7,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0472 : BasePool := (.node gPool5p1_pool1Part0470
    gPool5p1_pool1Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0473 : BasePool := (.node gPool5p1_pool1Part0469
    gPool5p1_pool1Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0474 : BasePool := (.node gPool5p1_pool1Part0466
    gPool5p1_pool1Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0475 : BasePool := (.node gPool5p1_pool1Part0459
    gPool5p1_pool1Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0476 : BasePool := (.leaf ⟨((5957, 2576, 920), (-1840,
    5405,
    -3220), (-2024,
    2668, 5635)), 1, 1, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0477 : BasePool := (.leaf ⟨((-3611, -3680, 4048), (3680,
    1955,
    5060), (-4048, 5060,
    989)), 1, 3, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0478 : BasePool := (.node gPool5p1_pool1Part0476
    gPool5p1_pool1Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0479 : BasePool := (.leaf ⟨((5405, 1840, 3220), (-2576,
    5957,
    920), (-2668, -2024,
    5635)), 4, 1, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0480 : BasePool := (.leaf ⟨((5957, -2024, 1840), (-920,
    -5635,
    -3220), (2576, 2668, -5405)),
    4, 1, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0481 : BasePool := (.node gPool5p1_pool1Part0479
    gPool5p1_pool1Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0482 : BasePool := (.node gPool5p1_pool1Part0478
    gPool5p1_pool1Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0483 : BasePool := (.leaf ⟨((-6371, 1472, -460), (-1472,
    -5221, 3680), (460, 3680,
    5405)), 4, 1, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0484 : BasePool := (.leaf ⟨((3045, 720, -5760), (-5040,
    3555,
    -2220), (2880, 5460, 2205)),
    0, 0, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0485 : BasePool := (.node gPool5p1_pool1Part0483
    gPool5p1_pool1Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0486 : BasePool := (.leaf ⟨((-299, 2668, 5980), (6532,
    -299,
    460), (460, 5980, -2645)), 1,
    1, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0487 : BasePool := (.leaf ⟨((-3197, 5704, 460), (-4600,
    -2875,
    3680), (3404, 1472, 5405)), 1, 1, 9,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0488 : BasePool := (.node gPool5p1_pool1Part0486
    gPool5p1_pool1Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0489 : BasePool := (.node gPool5p1_pool1Part0485
    gPool5p1_pool1Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0490 : BasePool := (.node gPool5p1_pool1Part0482
    gPool5p1_pool1Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0491 : BasePool := (.leaf ⟨((2645, -460, -5980), (-2116,
    -6187, -460), (-5612, 2116,
    -2645)), 1, 4, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0492 : BasePool := (.leaf ⟨((-5405, 3404, -1472), (460,
    3197,
    5704), (3680, 4600, -2875)),
    3, 6, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0493 : BasePool := (.node gPool5p1_pool1Part0491
    gPool5p1_pool1Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0494 : BasePool := (.leaf ⟨((5405, 1840, -3220), (-1840,
    -3611, -5152), (-3220, 5152,
    -2461)), 3, 6, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0495 : BasePool := (.leaf ⟨((3285, -5580, -1020), (5220,
    3435,
    -1980), (2220, 180, 6165)),
    0, 0, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0496 : BasePool := (.node gPool5p1_pool1Part0494
    gPool5p1_pool1Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0497 : BasePool := (.node gPool5p1_pool1Part0493
    gPool5p1_pool1Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0498 : BasePool := (.leaf ⟨((-2645, 4508, -3956), (-3220,
    -4715, -3220), (-5060,
    644, 4117)), 3, 5, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0499 : BasePool := (.leaf ⟨((5405, 460, -3680), (-3404,
    3197,
    -4600), (1472, 5704,
    2875)), 4, 4, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0500 : BasePool := (.node gPool5p1_pool1Part0498
    gPool5p1_pool1Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0501 : BasePool := (.leaf ⟨((2205, -5580, 2640), (5940,
    1155,
    -2520), (1680, 3240,
    5445)), 0, 0, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0502 : BasePool := (.leaf ⟨((6165, -180, 2220), (1980,
    3435,
    -5220), (-1020, 5580, 3285)),
    0, 0, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0503 : BasePool := (.node gPool5p1_pool1Part0501
    gPool5p1_pool1Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0504 : BasePool := (.node gPool5p1_pool1Part0500
    gPool5p1_pool1Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0505 : BasePool := (.node gPool5p1_pool1Part0497
    gPool5p1_pool1Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0506 : BasePool := (.node gPool5p1_pool1Part0490
    gPool5p1_pool1Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0507 : BasePool := (.node gPool5p1_pool1Part0475
    gPool5p1_pool1Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0508 : BasePool := (.node gPool5p1_pool1Part0444
    gPool5p1_pool1Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0509 : BasePool := (.node gPool5p1_pool1Part0381
    gPool5p1_pool1Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p1_pool1Part0510 : BasePool := (.node gPool5p1_pool1Part0254
    gPool5p1_pool1Part0509)

/-- Generated certificate root. -/
noncomputable def pool1 : BasePool := gPool5p1_pool1Part0510

theorem pool1_ok : poolValid 19 23 dirs19 dirs23 pool1 = true := by
  decide +kernel

end Sun273568.Quad.Geo5
