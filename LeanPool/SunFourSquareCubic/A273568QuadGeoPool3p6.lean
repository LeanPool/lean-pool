/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable3

/-! # Quad Geo Pool3p6 -/

@[expose] public section

namespace Sun273568.Quad.Geo3
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool6` for the quad geo pool3p6 case. -/
noncomputable abbrev gPool3p6_pool6Part0000 : BasePool := (.leaf ⟨((6001, -3730, 2182), (-782,
    2735, 6826), (-4250, -5770, 1825)), 3, 3, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0001 : BasePool := (.leaf ⟨((-961, 5098, 5270), (-3190,
    4495,
    -4930), (-6602, -2914, 1615)), 3, 4, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0002 : BasePool := (.node gPool3p6_pool6Part0000
    gPool3p6_pool6Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0003 : BasePool := (.leaf ⟨((7393, 26, -170), (26, 7057,
    2210), (170, -2210, 7055)), 3, 4, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0004 : BasePool := (.leaf ⟨((-4913, -1666, -5270), (-4334,
    5537, 2290),
    (3430, 4610, -4655)), 3, 4, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0005 : BasePool := (.node gPool3p6_pool6Part0003
    gPool3p6_pool6Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0006 : BasePool := (.node gPool3p6_pool6Part0002
    gPool3p6_pool6Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0007 : BasePool := (.leaf ⟨((1007, -5726, -4570), (3074,
    -3857, 5510), (-6650, -2650, 1855)), 3, 4, 8, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0008 : BasePool := (.leaf ⟨((6593, 2326, -2410), (2074,
    1343,
    6970), (2630, -6890, 545)), 3, 4, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0009 : BasePool := (.node gPool3p6_pool6Part0007
    gPool3p6_pool6Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0010 : BasePool := (.leaf ⟨((2465, 4930, -4930), (-898,
    -4961,
    -5410), (-6914, 2402, -1055)), 3, 4, 11, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0011 : BasePool := (.leaf ⟨((-5375, 1850, -4730), (362,
    7009,
    2330), (5066, 1462, -5185)), 3, 4, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0012 : BasePool := (.node gPool3p6_pool6Part0010
    gPool3p6_pool6Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0013 : BasePool := (.node gPool3p6_pool6Part0009
    gPool3p6_pool6Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0014 : BasePool := (.node gPool3p6_pool6Part0006
    gPool3p6_pool6Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0015 : BasePool := (.leaf ⟨((-3295, 6610,
    -370), (-782, -799, -7310), (-6574, -3218, 1055)), 3, 4, 14, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0016 : BasePool := (.leaf ⟨((4369, -442, 5950),
    (5930, 1135, -4270), (-658, 7294, 1025)), 3, 4, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0017 : BasePool := (.node gPool3p6_pool6Part0015
    gPool3p6_pool6Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0018 : BasePool := (.leaf ⟨((-3185, 5474,
    -3818), (-6670, -2465, 2030), (230, 4318, 5999)), 3, 5, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0019 : BasePool := (.leaf ⟨((6415, -994, -3542),
    (1330, 7265, 370), (3430, -958, 6481)), 3, 5, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0020 : BasePool := (.node gPool3p6_pool6Part0018
    gPool3p6_pool6Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0021 : BasePool := (.node gPool3p6_pool6Part0017
    gPool3p6_pool6Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0022 : BasePool := (.leaf ⟨((145, 230,
    7390), (1450, 7247, -254), (-7250, 1454, 97)), 3, 5, 12, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0023 : BasePool := (.leaf ⟨((-4495, -5234, -2662),
    (4930, -5185, 1870), (-3190, -638, 6641)), 3, 5, 16, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0024 : BasePool := (.node gPool3p6_pool6Part0022
    gPool3p6_pool6Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0025 : BasePool := (.leaf ⟨((2095, -7078,
    -446), (4390, 929, 5878), (-5570, -1930, 4465)), 3, 6, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0026 : BasePool := (.leaf ⟨((6815, 2842, -406),
    (-2870, 6719, -1142), (-70, 1210, 7295)), 3, 6, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0027 : BasePool := (.node gPool3p6_pool6Part0025
    gPool3p6_pool6Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0028 : BasePool := (.node gPool3p6_pool6Part0024
    gPool3p6_pool6Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0029 : BasePool := (.node gPool3p6_pool6Part0021
    gPool3p6_pool6Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0030 : BasePool := (.node gPool3p6_pool6Part0014
    gPool3p6_pool6Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0031 : BasePool := (.leaf ⟨((-3521, 3170, 5678), (-6178,
    385,
    -4046), (-2030, -6670, 2465)), 4, 3, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0032 : BasePool := (.leaf ⟨((3857, -2030, 5974), (6110,
    -545,
    -4130), (1574, 7090, 1393)), 4, 3, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0033 : BasePool := (.node gPool3p6_pool6Part0031
    gPool3p6_pool6Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0034 : BasePool := (.leaf ⟨((-4783, 5410, 1594), (3970,
    1745,
    5990), (4006, 4730, -4033)), 4, 3, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0035 : BasePool := (.leaf ⟨((3103,
    5570, 3746), (-6670, 2095, 2410), (754, -4390, 5903)), 4, 3, 7, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0036 : BasePool := (.node gPool3p6_pool6Part0034
    gPool3p6_pool6Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0037 : BasePool := (.node gPool3p6_pool6Part0033
    gPool3p6_pool6Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0038 : BasePool := (.leaf ⟨((6145, -2470, 3290), (-314,
    5615,
    4802), (-4102, -4130, 4561)), 4, 3, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0039 : BasePool := (.leaf ⟨((6385, 1370, 3470), (-1286,
    7265,
    -502), (-3502, -170, 6511)), 4, 3, 12, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0040 : BasePool := (.node gPool3p6_pool6Part0038
    gPool3p6_pool6Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0041 : BasePool := (.leaf ⟨((-5425, 4270, 2650), (-4894,
    -5375, -1358), (1142, -2750, 6769)), 4, 3, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0042 : BasePool := (.leaf ⟨((-4895, -2890, 4730), (-5542,
    2431, -4250), (106, -6358, -3775)), 4, 4, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0043 : BasePool := (.node gPool3p6_pool6Part0041
    gPool3p6_pool6Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0044 : BasePool := (.node gPool3p6_pool6Part0040
    gPool3p6_pool6Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0045 : BasePool := (.node gPool3p6_pool6Part0037
    gPool3p6_pool6Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0046 : BasePool := (.leaf ⟨((-4783, 1594, 5410), (-4006,
    4033,
    -4730), (-3970, -5990, -1745)), 4,
    4, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0047 : BasePool := (.leaf ⟨((6991, -538, -2350), (-2410,
    -1745, -6770), (-62, 7166, -1825)), 4, 4, 10,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0048 : BasePool := (.node gPool3p6_pool6Part0046
    gPool3p6_pool6Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0049 : BasePool := (.leaf ⟨((-4319, 2642, 5390), (-1310,
    -6895, 2330), (5858, 406, 4495)), 4, 4, 10,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0050 : BasePool := (.leaf ⟨((-7055, 1190, -1870), (2198,
    4561,
    -5390), (286, -5698, -4705)), 4, 4, 11,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0051 : BasePool := (.node gPool3p6_pool6Part0049
    gPool3p6_pool6Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0052 : BasePool := (.node gPool3p6_pool6Part0048
    gPool3p6_pool6Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0053 : BasePool := (.leaf ⟨((6673, -2014, -2470), (-2014,
    1777, -6890), (2470, 6890, 1055)),
    4, 4, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0054 : BasePool := (.leaf ⟨((-4097, -1654, 5930), (6154,
    -1297, 3890), (170, 7090, 2095)), 4, 4,
    18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0055 : BasePool := (.node gPool3p6_pool6Part0053
    gPool3p6_pool6Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0056 : BasePool := (.leaf ⟨((-4495, 5626, -1682), (-5770,
    -4625, -50), (-1090, 1282, 7201)), 4,
    5, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0057 : BasePool := (.leaf ⟨((3695, 5878, -2546), (-5990,
    2129,
    -3778), (-2270, 3950, 5825)), 4, 5, 7,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0058 : BasePool := (.node gPool3p6_pool6Part0056
    gPool3p6_pool6Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0059 : BasePool := (.node gPool3p6_pool6Part0055
    gPool3p6_pool6Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0060 : BasePool := (.node gPool3p6_pool6Part0052
    gPool3p6_pool6Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0061 : BasePool := (.node gPool3p6_pool6Part0045
    gPool3p6_pool6Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0062 : BasePool := (.node gPool3p6_pool6Part0030
    gPool3p6_pool6Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0063 : BasePool := (.leaf ⟨((6145, -2470, 3290), (3850,
    5537,
    -3034), (-1450, 4234, 5887)), 4, 5, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0064 : BasePool := (.leaf ⟨((-2465, 5474, -4318), (6670,
    3185,
    230),
    (2030, -3818, -5999)), 4, 5, 11, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0065 : BasePool := (.node gPool3p6_pool6Part0063
    gPool3p6_pool6Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0066 : BasePool := (.leaf ⟨((-4495, 2662, -5234), (3190,
    6641,
    638), (4930, -1870, -5185)), 4, 5, 12, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0067 : BasePool := (.leaf ⟨((-7105, 1270, -1610), (1450,
    7217,
    -706),
    (1450, -994, -7183)), 4, 6, 6, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0068 : BasePool := (.node gPool3p6_pool6Part0066
    gPool3p6_pool6Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0069 : BasePool := (.node gPool3p6_pool6Part0065
    gPool3p6_pool6Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0070 : BasePool := (.leaf ⟨((6655, -3190, 470), (-2890,
    -5423, 4114), (-1430, -3886, -6127)), 4, 6, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0071 : BasePool := (.leaf ⟨((-6815, 1778, -2254), (-2030,
    1121, 7022), (2030, 7090, -545)), 4, 6, 7, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0072 : BasePool := (.node gPool3p6_pool6Part0070
    gPool3p6_pool6Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0073 : BasePool := (.leaf ⟨((-6335, -3394, 1742), (-3230,
    2975, -5950), (2030, -5858, -4031)), 4, 6, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0074 : BasePool := (.leaf ⟨((4895, 5518, 526), (-3410,
    3551,
    -5518), (-4370, 3410, 4895)), 4, 6, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0075 : BasePool := (.node gPool3p6_pool6Part0073
    gPool3p6_pool6Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0076 : BasePool := (.node gPool3p6_pool6Part0072
    gPool3p6_pool6Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0077 : BasePool := (.node gPool3p6_pool6Part0069
    gPool3p6_pool6Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0078 : BasePool := (.leaf ⟨((6655, -2290,
    2270), (590, 5983, 4306), (-3170, -3694, 5567)), 4, 6, 16, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0079 : BasePool := (.leaf ⟨((-3915, 3480, -5220),
    (3480, -3915, -5220), (-5220, -5220, 435)), 0, 0, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0080 : BasePool := (.node gPool3p6_pool6Part0078
    gPool3p6_pool6Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0081 : BasePool := (.leaf ⟨((6525, 3480, 0),
    (3480, -6525, 0), (0, 0, -7395)), 0, 0, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0082 : BasePool := (.leaf ⟨((435, -5220, -5220), (-5220,
    -3915,
    3480), (-5220, 3480, -3915)), 0, 0, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0083 : BasePool := (.node gPool3p6_pool6Part0081
    gPool3p6_pool6Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0084 : BasePool := (.node gPool3p6_pool6Part0080
    gPool3p6_pool6Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0085 : BasePool := (.leaf ⟨((2465, 6902, 986), (-4930,
    2465, -4930), (-4930, 986, 5423)), 1, 5, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0086 : BasePool := (.leaf ⟨((6525, 0, -3480), (0, -7395,
    0),
    (-3480, 0, -6525)), 0, 0, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0087 : BasePool := (.node gPool3p6_pool6Part0085
    gPool3p6_pool6Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0088 : BasePool := (.leaf ⟨((145, 6670, -3190), (-4930,
    2465,
    4930),
    (5510, 2030, 4495)), 2, 0, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0089 : BasePool := (.leaf ⟨((-4495, 5510, -2030), (-3190,
    -145, 6670), (4930,
    4930, 2465)), 2, 0, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0090 : BasePool := (.node gPool3p6_pool6Part0088
    gPool3p6_pool6Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0091 : BasePool := (.node gPool3p6_pool6Part0087
    gPool3p6_pool6Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0092 : BasePool := (.node gPool3p6_pool6Part0084
    gPool3p6_pool6Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0093 : BasePool := (.node gPool3p6_pool6Part0077
    gPool3p6_pool6Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0094 : BasePool := (.leaf ⟨((765, 6120, 4080), (6120,
    -2805, 3060), (4080, 3060, -5355)), 0, 0, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0095 : BasePool := (.leaf ⟨((145, 1450, 7250), (-1450,
    -7105,
    1450), (7250, -1450, 145)), 2, 0, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0096 : BasePool := (.node gPool3p6_pool6Part0094
    gPool3p6_pool6Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0097 : BasePool := (.leaf ⟨((1827, 6264, 3480), (-3480,
    3915,
    -5220), (-6264, -348, 3915)), 0, 4, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0098 : BasePool := (.leaf ⟨((3915, -6264, -348), (3480,
    1827,
    6264),
    (-5220, -3480, 3915)), 0, 6, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0099 : BasePool := (.node gPool3p6_pool6Part0097
    gPool3p6_pool6Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0100 : BasePool := (.node gPool3p6_pool6Part0096
    gPool3p6_pool6Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0101 : BasePool := (.leaf ⟨((3213, -4284, -5100), (5916,
    4437, 0), (3060, -4080, 5355)), 0, 4, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0102 : BasePool := (.leaf ⟨((765, -4080, 6120), (-4080,
    -5355,
    -3060), (6120, -3060, -2805)), 0, 0, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0103 : BasePool := (.node gPool3p6_pool6Part0101
    gPool3p6_pool6Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0104 : BasePool := (.leaf ⟨((51, 6732, 3060), (-3060, 2805,
    -6120), (-6732, -1224, 2805)), 0, 4, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0105 : BasePool := (.leaf ⟨((-7395, 0, 0), (0, 5355, 5100),
    (0,
    5100, -5355)), 0, 0, 0, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0106 : BasePool := (.node gPool3p6_pool6Part0104
    gPool3p6_pool6Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0107 : BasePool := (.node gPool3p6_pool6Part0103
    gPool3p6_pool6Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0108 : BasePool := (.node gPool3p6_pool6Part0100
    gPool3p6_pool6Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0109 : BasePool := (.leaf ⟨((-435, -1044, 7308), (-5220,
    -5133, -1044), (5220, -5220, -435)), 0, 5, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0110 : BasePool := (.leaf ⟨((1615, 1870, 6970), (-5270,
    5185,
    -170), (-4930, -4930, 2465)), 1, 0, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0111 : BasePool := (.node gPool3p6_pool6Part0109
    gPool3p6_pool6Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0112 : BasePool := (.leaf ⟨((2465, 170, -6970), (-4930,
    -5185, -1870), (-4930, 5270, -1615)), 1, 0, 0, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0113 : BasePool := (.leaf ⟨((3915, -5220, 3480), (5916,
    4437,
    0), (-2088, 2784, 6525)), 0, 4, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0114 : BasePool := (.node gPool3p6_pool6Part0112
    gPool3p6_pool6Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0115 : BasePool := (.node gPool3p6_pool6Part0111
    gPool3p6_pool6Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0116 : BasePool := (.leaf ⟨((-5133, 1044, 5220), (5220,
    -435, 5220), (1044, 7308, -435)), 0, 4, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0117 : BasePool := (.leaf ⟨((-765, 6936, 2448), (-6120,
    765,
    -4080), (-4080, -2448, 5661)), 0, 5, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0118 : BasePool := (.node gPool3p6_pool6Part0116
    gPool3p6_pool6Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0119 : BasePool := (.leaf ⟨((145, -1450, 7250), (1450,
    -7105, -1450), (7250, 1450, 145)), 4, 0, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0120 : BasePool := (.leaf ⟨((2975, -5950, 3230), (-4250,
    1105,
    5950), (-5270, -4250, -2975)), 1, 0, 0, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0121 : BasePool := (.node gPool3p6_pool6Part0119
    gPool3p6_pool6Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0122 : BasePool := (.node gPool3p6_pool6Part0118
    gPool3p6_pool6Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0123 : BasePool := (.node gPool3p6_pool6Part0115
    gPool3p6_pool6Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0124 : BasePool := (.node gPool3p6_pool6Part0108
    gPool3p6_pool6Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0125 : BasePool := (.node gPool3p6_pool6Part0093
    gPool3p6_pool6Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0126 : BasePool := (.node gPool3p6_pool6Part0062
    gPool3p6_pool6Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0127 : BasePool := (.leaf ⟨((-5355, -4080, 3060), (0,
    -4437,
    -5916), (5100, -4284, 3213)), 0, 5, 0, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0128 : BasePool := (.leaf ⟨((-2465, 6902, -986), (2030,
    1711,
    6902), (6670, 2030, -2465)), 3, 6, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0129 : BasePool := (.node gPool3p6_pool6Part0127
    gPool3p6_pool6Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0130 : BasePool := (.leaf ⟨((-6645, 180, -3240), (-3060,
    -2805, 6120), (-1080, 6840, 2595)), 0, 0, 7, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0131 : BasePool := (.leaf ⟨((-6579, 1428, 3060), (-3060,
    -5355, -4080), (1428, -4896, 5355)), 0, 1, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0132 : BasePool := (.node gPool3p6_pool6Part0130
    gPool3p6_pool6Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0133 : BasePool := (.node gPool3p6_pool6Part0129
    gPool3p6_pool6Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0134 : BasePool := (.leaf ⟨((-145, -5510, -4930), (-7250,
    1073, -986), (1450, 4814, -5423)), 3, 5, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0135 : BasePool := (.leaf ⟨((1485, -5580, -4620), (6180,
    -1485, 3780), (-3780, -4620, 4365)), 0, 0, 7, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0136 : BasePool := (.node gPool3p6_pool6Part0134
    gPool3p6_pool6Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0137 : BasePool := (.leaf ⟨((-7105, 986, 1798), (-2030,
    -2465,
    -6670), (-290, -6902, 2639)), 2, 5, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0138 : BasePool := (.leaf ⟨((-6815, -406, 2842), (-2030,
    -4495, -5510), (2030, -5858, 4031)), 3, 5, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0139 : BasePool := (.node gPool3p6_pool6Part0137
    gPool3p6_pool6Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0140 : BasePool := (.node gPool3p6_pool6Part0136
    gPool3p6_pool6Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0141 : BasePool := (.node gPool3p6_pool6Part0133
    gPool3p6_pool6Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0142 : BasePool := (.leaf ⟨((-145, -6554, -3422), (-4930,
    -2465, 4930), (-5510, 2378,
    -4321)), 4, 5, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0143 : BasePool := (.leaf ⟨((1395, 1860, 7020), (180,
    -7155,
    1860), (7260, -180, -1395)),
    0, 0, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0144 : BasePool := (.node gPool3p6_pool6Part0142
    gPool3p6_pool6Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0145 : BasePool := (.leaf ⟨((6815, -2030, -2030), (2030,
    7105,
    -290), (2030, -290, 7105)),
    4, 0, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0146 : BasePool := (.leaf ⟨((1827, -6264, -3480), (3480,
    3915,
    -5220), (6264, -348, 3915)), 0, 1,
    14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0147 : BasePool := (.node gPool3p6_pool6Part0145
    gPool3p6_pool6Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0148 : BasePool := (.node gPool3p6_pool6Part0144
    gPool3p6_pool6Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0149 : BasePool := (.leaf ⟨((4437, -2784, -5220), (0, 6525,
    -3480), (5916, 2088, 3915)),
    0, 1, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0150 : BasePool := (.leaf ⟨((-765, 6120, 4080), (408, 4131,
    -6120), (-7344, -408, -765)), 0, 4, 0,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0151 : BasePool := (.node gPool3p6_pool6Part0149
    gPool3p6_pool6Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0152 : BasePool := (.leaf ⟨((5355, 0, -5100), (4080, -4437,
    4284), (-3060, -5916, -3213)), 0, 5, 0,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0153 : BasePool := (.leaf ⟨((4321, -3422, 4930), (5510,
    -145,
    -4930), (2378, 6554, 2465)), 1, 1, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0154 : BasePool := (.node gPool3p6_pool6Part0152
    gPool3p6_pool6Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0155 : BasePool := (.node gPool3p6_pool6Part0151
    gPool3p6_pool6Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0156 : BasePool := (.node gPool3p6_pool6Part0148
    gPool3p6_pool6Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0157 : BasePool := (.node gPool3p6_pool6Part0141
    gPool3p6_pool6Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0158 : BasePool := (.leaf ⟨((2805, 6840, -180), (-6120,
    2595,
    3240), (3060, -1080,
    6645)), 0, 0, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0159 : BasePool := (.leaf ⟨((-2465, -986, -6902), (-170,
    7327,
    -986), (6970, -170, -2465)),
    1, 6, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0160 : BasePool := (.node gPool3p6_pool6Part0158
    gPool3p6_pool6Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0161 : BasePool := (.leaf ⟨((1265, -4030, 6070), (-5830,
    -4255, -1610), (4370, -4510,
    -3905)), 2, 0, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0162 : BasePool := (.leaf ⟨((2805, -6732, 1224), (3060, 51,
    -6732), (6120, 3060, 2805)),
    0, 5, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0163 : BasePool := (.node gPool3p6_pool6Part0161
    gPool3p6_pool6Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0164 : BasePool := (.node gPool3p6_pool6Part0160
    gPool3p6_pool6Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0165 : BasePool := (.leaf ⟨((-145, 6670, 3190), (-1450,
    3103,
    -6554), (-7250, -754,
    1247)), 4, 6, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0166 : BasePool := (.leaf ⟨((-2205, -5760, 4080), (6720,
    -405,
    3060), (-2160, 4620, 5355)),
    0, 0, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0167 : BasePool := (.node gPool3p6_pool6Part0165
    gPool3p6_pool6Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0168 : BasePool := (.leaf ⟨((4365, -3780, -4620), (-4620,
    1485, -5580), (3780, 6180,
    -1485)), 0, 0, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0169 : BasePool := (.leaf ⟨((1995, 1980, -6840), (6660,
    1995,
    2520), (2520, -6840,
    -1245)), 0, 0, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0170 : BasePool := (.node gPool3p6_pool6Part0168
    gPool3p6_pool6Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0171 : BasePool := (.node gPool3p6_pool6Part0167
    gPool3p6_pool6Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0172 : BasePool := (.node gPool3p6_pool6Part0164
    gPool3p6_pool6Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0173 : BasePool := (.leaf ⟨((-4097, 6154, -170), (4250,
    2975,
    5270), (4454, 2822, -5185)), 1, 1, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0174 : BasePool := (.leaf ⟨((-1135, 5930, 4270), (-5570,
    2095,
    -4390),
    (-4730, -3890, 4145)), 2, 0, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0175 : BasePool := (.node gPool3p6_pool6Part0173
    gPool3p6_pool6Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0176 : BasePool := (.leaf ⟨((-765, -6936, -2448), (6120,
    765,
    -4080), (4080, -2448, 5661)), 0, 5, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0177 : BasePool := (.leaf ⟨((7395, 0, 0), (0, -867, -7344),
    (0, 7344,
    -867)), 0, 6, 0, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0178 : BasePool := (.node gPool3p6_pool6Part0176
    gPool3p6_pool6Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0179 : BasePool := (.node gPool3p6_pool6Part0175
    gPool3p6_pool6Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0180 : BasePool := (.leaf ⟨((-435, -5220, 5220), (7380,
    -435,
    180), (180,
    5220, 5235)), 0, 0, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0181 : BasePool := (.leaf ⟨((4275, -5700, -1980), (-4500,
    -1395, -5700), (4020, 4500,
    -4275)), 0, 0, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0182 : BasePool := (.node gPool3p6_pool6Part0180
    gPool3p6_pool6Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0183 : BasePool := (.leaf ⟨((-2805, -3060, -6120), (180,
    -6645, 3240), (-6840,
    1080, 2595)), 0, 0, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0184 : BasePool := (.leaf ⟨((-7055, -2210, -170), (1870,
    -6239, 3502), (-1190, 3298,
    6511)), 1, 6, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0185 : BasePool := (.node gPool3p6_pool6Part0183
    gPool3p6_pool6Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0186 : BasePool := (.node gPool3p6_pool6Part0182
    gPool3p6_pool6Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0187 : BasePool := (.node gPool3p6_pool6Part0179
    gPool3p6_pool6Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0188 : BasePool := (.node gPool3p6_pool6Part0172
    gPool3p6_pool6Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0189 : BasePool := (.node gPool3p6_pool6Part0157
    gPool3p6_pool6Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0190 : BasePool := (.leaf ⟨((-2737, -5950, -3434),
    (-6766, 2975, 238), (1190, 3230, -6545)), 2, 3, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0191 : BasePool := (.leaf ⟨((5185, 3298, -4114), (1870,
    -6545, -2890), (-4930, 986, -5423)), 2, 6, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0192 : BasePool := (.node gPool3p6_pool6Part0190
    gPool3p6_pool6Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0193 : BasePool := (.leaf ⟨((-6545, -290, 3430),
    (-1190, 7105, -1670), (-3230, -2030, -6335)), 1, 0, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0194 : BasePool := (.leaf ⟨((-1825, -5770, -4250),
    (-2350, 4625, -5270), (6770, 50, -2975)), 2, 0, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0195 : BasePool := (.node gPool3p6_pool6Part0193
    gPool3p6_pool6Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0196 : BasePool := (.node gPool3p6_pool6Part0192
    gPool3p6_pool6Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0197 : BasePool := (.leaf ⟨((7105, 1450,
    -1450), (50, 5105, 5350), (2050, -5150, 4895)), 2, 0, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0198 : BasePool := (.leaf ⟨((1745, -4730, -5410),
    (-6770, 785, -2870), (2410, 5630, -4145)), 3, 0, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0199 : BasePool := (.node gPool3p6_pool6Part0197
    gPool3p6_pool6Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0200 : BasePool := (.leaf ⟨((-5185, 1870, 4930),
    (4570, -1855, 5510), (2630, 6910, 145)), 4, 0, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0201 : BasePool := (.leaf ⟨((-4145, -5410, 2870), (-2410,
    -1745, -6770), (5630, -4730, -785)), 4, 0, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0202 : BasePool := (.node gPool3p6_pool6Part0200
    gPool3p6_pool6Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0203 : BasePool := (.node gPool3p6_pool6Part0199
    gPool3p6_pool6Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0204 : BasePool := (.node gPool3p6_pool6Part0196
    gPool3p6_pool6Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0205 : BasePool := (.leaf ⟨((-3695,
    1490, 6230), (5990, -1745, 3970), (2270, 7030, -335)), 4, 0, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0206 : BasePool := (.leaf ⟨((3555, 5040,
    4080), (-6480, 2589, 2448), (240, -4752, 5661)), 0, 6, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0207 : BasePool := (.node gPool3p6_pool6Part0205
    gPool3p6_pool6Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0208 : BasePool := (.leaf ⟨((1395, 5700,
    4500), (-1860, -4149, 5832), (7020, -2232, 651)), 0, 6, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0209 : BasePool := (.leaf ⟨((765, 6672, -3096),
    (4080, 2205, 5760), (6120, -2304, -3453)), 0, 6, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0210 : BasePool := (.node gPool3p6_pool6Part0208
    gPool3p6_pool6Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0211 : BasePool := (.node gPool3p6_pool6Part0207
    gPool3p6_pool6Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0212 : BasePool := (.leaf ⟨((2465,
    4930, -4930), (-170, -5185, -5270), (-6970, 1870, -1615)), 3, 0, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0213 : BasePool := (.leaf ⟨((-1035,
    -180, -7320), (-4020, -6165, 720), (-6120, 4080, 765)), 0, 0, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0214 : BasePool := (.node gPool3p6_pool6Part0212
    gPool3p6_pool6Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0215 : BasePool := (.leaf ⟨((-405,
    -3540, -6480), (-7380, 405, 240), (240, 6480, -3555)), 0, 0, 10, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0216 : BasePool := (.leaf ⟨((2205, -2160,
    -6720), (4080, -5355, 3060), (-5760, -4620, -405)), 0, 0, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0217 : BasePool := (.node gPool3p6_pool6Part0215
    gPool3p6_pool6Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0218 : BasePool := (.node gPool3p6_pool6Part0214
    gPool3p6_pool6Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0219 : BasePool := (.node gPool3p6_pool6Part0211
    gPool3p6_pool6Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0220 : BasePool := (.node gPool3p6_pool6Part0204
    gPool3p6_pool6Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0221 : BasePool := (.leaf ⟨((6545, 1190, -3230), (3434,
    -2737,
    5950), (-238, -6766, -2975)), 2, 4, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0222 : BasePool := (.leaf ⟨((5185, -3026, -4318), (1870,
    -4607, 5474), (-4930, -4930, -2465)), 2, 5, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0223 : BasePool := (.node gPool3p6_pool6Part0221
    gPool3p6_pool6Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0224 : BasePool := (.leaf ⟨((2975, -1666, 6562), (-5950,
    -4063, 1666), (3230, -5950, -2975)), 2, 5, 0,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0225 : BasePool := (.leaf ⟨((1105, 2414, -6902), (-7310,
    527,
    -986), (170, 6970, 2465)), 3, 6, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0226 : BasePool := (.node gPool3p6_pool6Part0224
    gPool3p6_pool6Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0227 : BasePool := (.node gPool3p6_pool6Part0223
    gPool3p6_pool6Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0228 : BasePool := (.leaf ⟨((1745, -5410, 4730), (2410,
    -4145,
    -5630), (6770, 2870, 785)), 1, 0, 6,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0229 : BasePool := (.leaf ⟨((-385, -6670, 3170), (7370,
    -145,
    590), (-470, 3190, 6655)), 1, 0, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0230 : BasePool := (.node gPool3p6_pool6Part0228
    gPool3p6_pool6Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0231 : BasePool := (.leaf ⟨((-2255, 6790, -1870), (-1010,
    -2255, -6970), (-6970, -1870, 1615)), 2, 0, 4,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0232 : BasePool := (.leaf ⟨((-6145, -1150, -3950), (3850,
    895,
    -6250), (1450, -7250, -145)), 2, 0, 6,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0233 : BasePool := (.node gPool3p6_pool6Part0231
    gPool3p6_pool6Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0234 : BasePool := (.node gPool3p6_pool6Part0230
    gPool3p6_pool6Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0235 : BasePool := (.node gPool3p6_pool6Part0227
    gPool3p6_pool6Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0236 : BasePool := (.leaf ⟨((3185, -6670, -230), (230,
    -145,
    7390), (-6670, -3190,
    145)), 2, 0, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0237 : BasePool := (.leaf ⟨((-6145, -1450, 3850), (-3950,
    145,
    -6250), (1150, -7250, -895)),
    2, 0, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0238 : BasePool := (.node gPool3p6_pool6Part0236
    gPool3p6_pool6Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0239 : BasePool := (.leaf ⟨((-4145, 5410, 2870), (2410,
    -1745,
    6770), (5630, 4730, -785)),
    2, 0, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0240 : BasePool := (.leaf ⟨((5105, -4250, -3250), (3250,
    -1105, 6550), (-4250, -5950, 1105)), 3, 0,
    2, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0241 : BasePool := (.node gPool3p6_pool6Part0239
    gPool3p6_pool6Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0242 : BasePool := (.node gPool3p6_pool6Part0238
    gPool3p6_pool6Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0243 : BasePool := (.leaf ⟨((4495, 5270, 2590), (-4930,
    1615,
    5270), (3190, -4930,
    4495)), 3, 0, 2, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0244 : BasePool := (.leaf ⟨((3295, 5510, 3670), (-1090,
    4495,
    -5770), (-6530, 2030, 2815)),
    3, 0, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0245 : BasePool := (.node gPool3p6_pool6Part0243
    gPool3p6_pool6Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0246 : BasePool := (.leaf ⟨((-335, -3970, -6230), (7030,
    1745,
    -1490), (2270, -5990, 3695)),
    3, 0, 7, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0247 : BasePool := (.leaf ⟨((-145, 7030, -2290), (4930,
    -1615,
    -5270), (-5510, -1630, -4655)), 3,
    0, 14, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0248 : BasePool := (.node gPool3p6_pool6Part0246
    gPool3p6_pool6Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0249 : BasePool := (.node gPool3p6_pool6Part0245
    gPool3p6_pool6Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0250 : BasePool := (.node gPool3p6_pool6Part0242
    gPool3p6_pool6Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0251 : BasePool := (.node gPool3p6_pool6Part0235
    gPool3p6_pool6Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0252 : BasePool := (.node gPool3p6_pool6Part0220
    gPool3p6_pool6Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0253 : BasePool := (.node gPool3p6_pool6Part0189
    gPool3p6_pool6Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0254 : BasePool := (.node gPool3p6_pool6Part0126
    gPool3p6_pool6Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0255 : BasePool := (.leaf ⟨((-4655, 5270,
    -2290), (-1630, 1615, 7030), (5510, 4930, 145)), 4, 0, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0256 : BasePool := (.leaf ⟨((4415, -170, -5930),
    (1870, 7055, 1190), (5630, -2210, 4255)), 4, 0, 2, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0257 : BasePool := (.node gPool3p6_pool6Part0255
    gPool3p6_pool6Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0258 : BasePool := (.leaf ⟨((-4415, 5630, -1870),
    (5930, 4255, -1190), (170, -2210, -7055)), 4, 0, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0259 : BasePool := (.leaf ⟨((1055, 2470, -6890), (-4030,
    -5615, -2630), (-6110, 4130, 545)), 4, 0, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0260 : BasePool := (.node gPool3p6_pool6Part0258
    gPool3p6_pool6Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0261 : BasePool := (.node gPool3p6_pool6Part0257
    gPool3p6_pool6Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0262 : BasePool := (.leaf ⟨((-145, 2290, 7030),
    (5510, -4655, 1630), (4930, 5270, -1615)), 4, 0, 10, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0263 : BasePool := (.leaf ⟨((145, 2630, -6910), (4930,
    -5185, -1870), (-5510, -4570, -1855)), 4, 0, 15, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0264 : BasePool := (.node gPool3p6_pool6Part0262
    gPool3p6_pool6Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0265 : BasePool := (.leaf ⟨((5185, -4570, 2630),
    (-1870, 1855, 6910), (-4930, -5510, 145)), 4, 0, 18, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0266 : BasePool := (.leaf ⟨((-6165, 4080, 180), (2784,
    4437, -5220), (-2988, -4284, -5235)), 0, 1, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0267 : BasePool := (.node gPool3p6_pool6Part0265
    gPool3p6_pool6Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0268 : BasePool := (.node gPool3p6_pool6Part0264
    gPool3p6_pool6Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0269 : BasePool := (.node gPool3p6_pool6Part0261
    gPool3p6_pool6Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0270 : BasePool := (.leaf ⟨((-6699,
    -3132, 0), (-2268, 4851, 5100), (-2160, 4620, -5355)), 0, 1, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0271 : BasePool := (.leaf ⟨((3723, -1836,
    -6120), (-4500, 4275, -4020), (4536, 5748, 1035)), 0, 1, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0272 : BasePool := (.node gPool3p6_pool6Part0270
    gPool3p6_pool6Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0273 : BasePool := (.leaf ⟨((-3123, 3060,
    5964), (5364, -2805, 4248), (4020, 6120, -1035)), 0, 3, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0274 : BasePool := (.leaf ⟨((2691, 6720, 1512),
    (6720, -2205, -2160), (-1512, 2160, -6909)), 0, 3, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0275 : BasePool := (.node gPool3p6_pool6Part0273
    gPool3p6_pool6Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0276 : BasePool := (.node gPool3p6_pool6Part0272
    gPool3p6_pool6Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0277 : BasePool := (.leaf ⟨((3723,
    -6120, 1836), (-6264, -3915, -348), (1260, -1380, -7155)), 0, 3, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0278 : BasePool := (.leaf ⟨((-651,
    7020, -2232), (-4500, 1395, 5700), (5832, 1860, 4149)), 0, 3, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0279 : BasePool := (.node gPool3p6_pool6Part0277
    gPool3p6_pool6Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0280 : BasePool := (.leaf ⟨((-1995, -1980, -6840), (-6012,
    4275, 516), (3816, 5700, -2763)), 0, 3, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0281 : BasePool := (.leaf ⟨((-1131, 7308, 0), (5292, 819,
    5100), (5040, 780, -5355)), 0, 4, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0282 : BasePool := (.node gPool3p6_pool6Part0280
    gPool3p6_pool6Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0283 : BasePool := (.node gPool3p6_pool6Part0279
    gPool3p6_pool6Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0284 : BasePool := (.node gPool3p6_pool6Part0276
    gPool3p6_pool6Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0285 : BasePool := (.node gPool3p6_pool6Part0269
    gPool3p6_pool6Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0286 : BasePool := (.leaf ⟨((819, -5292, -5100), (-7308,
    -1131, 0), (-780, 5040, -5355)), 0, 4, 4,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0287 : BasePool := (.leaf ⟨((-2325, 2700, 6480), (-3564,
    5427,
    -3540), (-6048, -4236, -405)), 0, 4, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0288 : BasePool := (.node gPool3p6_pool6Part0286
    gPool3p6_pool6Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0289 : BasePool := (.leaf ⟨((3723, -6264, 1260), (-6120,
    -3915, -1380), (1836, -348, -7155)), 0, 4, 18,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0290 : BasePool := (.leaf ⟨((5355, -5040, -780), (-4896,
    -5397, 1260), (-1428, -396, -7245)), 0, 4, 18,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0291 : BasePool := (.node gPool3p6_pool6Part0289
    gPool3p6_pool6Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0292 : BasePool := (.node gPool3p6_pool6Part0288
    gPool3p6_pool6Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0293 : BasePool := (.leaf ⟨((-3915, 2088, -5916), (-6120,
    -2805, 3060), (-1380, 6516,
    3213)), 0, 5, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0294 : BasePool := (.leaf ⟨((-1395, -2724, -6732), (7260,
    -693, -1224), (-180, -6840,
    2805)), 0, 5, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0295 : BasePool := (.node gPool3p6_pool6Part0293
    gPool3p6_pool6Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0296 : BasePool := (.leaf ⟨((1035, -4536, -5748), (6120,
    3723,
    -1836), (4020,
    -4500, 4275)), 0, 5, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0297 : BasePool := (.leaf ⟨((-405, 7212, 1584), (4620,
    1485,
    -5580), (-5760, 684,
    -4587)), 0, 6, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0298 : BasePool := (.node gPool3p6_pool6Part0296
    gPool3p6_pool6Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0299 : BasePool := (.node gPool3p6_pool6Part0295
    gPool3p6_pool6Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0300 : BasePool := (.node gPool3p6_pool6Part0292
    gPool3p6_pool6Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0301 : BasePool := (.leaf ⟨((545, -2410, -6970), (2630,
    6593,
    -2074), (6890, -2326, 1343)), 1, 6, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0302 : BasePool := (.leaf ⟨((-7055, -506, 2158), (-170,
    -7055,
    -2210),
    (2210, -2158, 6719)), 1, 6, 18, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0303 : BasePool := (.node gPool3p6_pool6Part0301
    gPool3p6_pool6Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0304 : BasePool := (.leaf ⟨((4223, -5986, -1010), (-2414,
    -527,
    -6970), (5570, 4310, -2255)), 2, 1, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0305 : BasePool := (.leaf ⟨((3505, -3470, 5510), (6446,
    2735,
    -2378), (-922, 5930, 4321)), 2, 3, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0306 : BasePool := (.node gPool3p6_pool6Part0304
    gPool3p6_pool6Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0307 : BasePool := (.node gPool3p6_pool6Part0303
    gPool3p6_pool6Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0308 : BasePool := (.leaf ⟨((-1217, -50, -7294), (2030,
    -7105, -290), (-7006, -2050, 1183)), 2, 3, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0309 : BasePool := (.leaf ⟨((3521, -4250, 4922), (4022,
    -2975,
    -5446), (5110, 5270, 895)), 3, 3, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0310 : BasePool := (.node gPool3p6_pool6Part0308
    gPool3p6_pool6Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0311 : BasePool := (.leaf ⟨((-7055, 1190, 1870), (-1462,
    2191,
    -6910), (-1666, -6962, -1855)), 3, 4, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0312 : BasePool := (.leaf ⟨((-145, 4618, 5774), (3190,
    5249,
    -4118), (-6670, 2410, -2095)), 3, 5, 5, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0313 : BasePool := (.node gPool3p6_pool6Part0311
    gPool3p6_pool6Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0314 : BasePool := (.node gPool3p6_pool6Part0310
    gPool3p6_pool6Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0315 : BasePool := (.node gPool3p6_pool6Part0307
    gPool3p6_pool6Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0316 : BasePool := (.node gPool3p6_pool6Part0300
    gPool3p6_pool6Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0317 : BasePool := (.node gPool3p6_pool6Part0285
    gPool3p6_pool6Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0318 : BasePool := (.leaf ⟨((959, -6170, -3962), (4838,
    3535,
    -4334), (5510, -2030, 4495)), 4, 3, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0319 : BasePool := (.leaf ⟨((6305, -1430, -3590), (-134,
    6785,
    -2938), (3862, 2570, 5759)), 4, 3, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0320 : BasePool := (.node gPool3p6_pool6Part0318
    gPool3p6_pool6Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0321 : BasePool := (.leaf ⟨((3745, 3590, 5270), (-182,
    -6049,
    4250), (6374, -2282, -2975)), 4, 4, 4, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0322 : BasePool := (.leaf ⟨((-4031, 5858, 2030), (2030,
    3535,
    -6170), (-5858, -2806, -3535)), 4, 4, 6, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0323 : BasePool := (.node gPool3p6_pool6Part0321
    gPool3p6_pool6Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0324 : BasePool := (.node gPool3p6_pool6Part0320
    gPool3p6_pool6Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0325 : BasePool := (.leaf ⟨((-3089, 6302, 2330), (-530,
    -2785,
    6830), (6698, 2686, 1615)), 4, 4, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0326 : BasePool := (.leaf ⟨((5423, -4814, 1450), (-2686,
    -4577, -5150), (4250, 3250, -5105)), 4, 4, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0327 : BasePool := (.node gPool3p6_pool6Part0325
    gPool3p6_pool6Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0328 : BasePool := (.leaf ⟨((2465, 4930, 4930), (986,
    -5423,
    4930), (6902, -986, -2465)), 4, 4, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0329 : BasePool := (.leaf ⟨((-3915, -3480, -5220), (-3480,
    -3915, 5220), (-5220, 5220, 435)), 0, 0, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0330 : BasePool := (.node gPool3p6_pool6Part0328
    gPool3p6_pool6Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0331 : BasePool := (.node gPool3p6_pool6Part0327
    gPool3p6_pool6Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0332 : BasePool := (.node gPool3p6_pool6Part0324
    gPool3p6_pool6Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0333 : BasePool := (.leaf ⟨((-5355, 3060, 4080), (3060,
    -2805,
    6120), (4080, 6120, 765)), 0,
    0, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0334 : BasePool := (.leaf ⟨((7395, 0, 0), (0, 1131, -7308),
    (0, 7308, 1131)), 0, 6, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0335 : BasePool := (.node gPool3p6_pool6Part0333
    gPool3p6_pool6Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0336 : BasePool := (.leaf ⟨((-4495, -2030, 5510), (4930,
    2465,
    4930), (-3190, 6670, -145)), 3, 0, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0337 : BasePool := (.leaf ⟨((145, -7250, 1450), (-7250,
    145,
    1450), (-1450, -1450, -7105)), 1, 0, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0338 : BasePool := (.node gPool3p6_pool6Part0336
    gPool3p6_pool6Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0339 : BasePool := (.node gPool3p6_pool6Part0335
    gPool3p6_pool6Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0340 : BasePool := (.leaf ⟨((7105, -290, -2030), (-290,
    7105,
    -2030), (2030, 2030, 6815)), 1, 0, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0341 : BasePool := (.leaf ⟨((-1073, -5510, 4814), (-7250,
    145,
    -1450), (986, -4930, -5423)), 2, 3, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0342 : BasePool := (.node gPool3p6_pool6Part0340
    gPool3p6_pool6Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0343 : BasePool := (.leaf ⟨((5355, 5100, 0), (-3060, 3213,
    5916), (4080, -4284, 4437)), 0, 6, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0344 : BasePool := (.leaf ⟨((7055, -1190, -1870), (1870,
    6545,
    2890), (1190, -3230, 6545)), 3, 0, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0345 : BasePool := (.node gPool3p6_pool6Part0343
    gPool3p6_pool6Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0346 : BasePool := (.node gPool3p6_pool6Part0342
    gPool3p6_pool6Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0347 : BasePool := (.node gPool3p6_pool6Part0339
    gPool3p6_pool6Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0348 : BasePool := (.node gPool3p6_pool6Part0332
    gPool3p6_pool6Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0349 : BasePool := (.leaf ⟨((-2325, 2700, -6480), (-2700,
    -6645, -1800), (-6480,
    1800, 3075)), 0, 0, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0350 : BasePool := (.leaf ⟨((-2465, -5678, 4046), (4930,
    1615,
    5270), (-4930, 4454,
    3247)), 2, 5, 0, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0351 : BasePool := (.node gPool3p6_pool6Part0349
    gPool3p6_pool6Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0352 : BasePool := (.leaf ⟨((-2975, -4250, -5270), (5950,
    1105, -4250), (3230,
    -5950, 2975)), 1, 0, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0353 : BasePool := (.leaf ⟨((1615, -1870, -6970), (5270,
    5185,
    -170), (4930, -4930,
    2465)), 4, 0, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0354 : BasePool := (.node gPool3p6_pool6Part0352
    gPool3p6_pool6Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0355 : BasePool := (.node gPool3p6_pool6Part0351
    gPool3p6_pool6Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0356 : BasePool := (.leaf ⟨((-5185, -5270, -170), (1870,
    -1615, -6970),
    (4930, -4930, 2465)), 4, 0, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0357 : BasePool := (.leaf ⟨((-6545, -1190, 3230), (-1190,
    -5729, -4522),
    (3230, -4522, 4879)), 2, 5, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0358 : BasePool := (.node gPool3p6_pool6Part0356
    gPool3p6_pool6Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0359 : BasePool := (.leaf ⟨((7055, 1462, 1666), (-170,
    -5185,
    5270),
    (2210, -5066, -4913)), 4, 5, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0360 : BasePool := (.leaf ⟨((4495, 5626, -1682), (4930,
    -2465,
    4930), (3190,
    -4118, -5249)), 1, 5, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0361 : BasePool := (.node gPool3p6_pool6Part0359
    gPool3p6_pool6Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0362 : BasePool := (.node gPool3p6_pool6Part0358
    gPool3p6_pool6Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0363 : BasePool := (.node gPool3p6_pool6Part0355
    gPool3p6_pool6Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0364 : BasePool := (.leaf ⟨((-1105, -6970, 2210), (4250,
    -2431, -5542), (5950, 442, 4369)), 1, 6, 0, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0365 : BasePool := (.leaf ⟨((-1105, -4250, -5950), (-6970,
    2431,
    -442), (2210, 5542, -4369)), 3, 5, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0366 : BasePool := (.node gPool3p6_pool6Part0364
    gPool3p6_pool6Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0367 : BasePool := (.leaf ⟨((-6645, -3240, -180), (-1080,
    2595,
    -6840), (3060, -6120, -2805)), 0, 0, 5, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0368 : BasePool := (.leaf ⟨((-1485, -3780, 6180), (4620,
    4365,
    3780), (-5580, 4620, 1485)), 0, 0, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0369 : BasePool := (.node gPool3p6_pool6Part0367
    gPool3p6_pool6Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0370 : BasePool := (.node gPool3p6_pool6Part0366
    gPool3p6_pool6Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0371 : BasePool := (.leaf ⟨((-1245, -2520, 6840),
    (6840, 1995, 1980), (-2520, 6660, 1995)), 0, 0, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0372 : BasePool := (.leaf ⟨((-1025, 3850, 6230), (4270,
    5425, -2650), (-5950, 3230, -2975)), 2, 0, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0373 : BasePool := (.node gPool3p6_pool6Part0371
    gPool3p6_pool6Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0374 : BasePool := (.leaf ⟨((5355, -1428, 4896),
    (4620, 4365, -3780), (-2160, 5796, 4053)), 0, 5, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0375 : BasePool := (.leaf ⟨((-3915, 2088, 5916), (1080,
    -6645, 3060), (6180, 2484, 3213)), 0, 6, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0376 : BasePool := (.node gPool3p6_pool6Part0374
    gPool3p6_pool6Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0377 : BasePool := (.node gPool3p6_pool6Part0373
    gPool3p6_pool6Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0378 : BasePool := (.node gPool3p6_pool6Part0370
    gPool3p6_pool6Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0379 : BasePool := (.node gPool3p6_pool6Part0363
    gPool3p6_pool6Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0380 : BasePool := (.node gPool3p6_pool6Part0348
    gPool3p6_pool6Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0381 : BasePool := (.node gPool3p6_pool6Part0317
    gPool3p6_pool6Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0382 : BasePool := (.leaf ⟨((-1245, -3960, 6120), (6120,
    2805,
    3060), (-3960, 5580, 2805)), 0, 0, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0383 : BasePool := (.leaf ⟨((7245, -780, -1260), (540,
    7245,
    -1380), (1380, 1260, 7155)), 0, 0, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0384 : BasePool := (.node gPool3p6_pool6Part0382
    gPool3p6_pool6Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0385 : BasePool := (.leaf ⟨((-405, 4620, 5760), (-3060,
    -5355,
    4080), (6720, -2160, 2205)), 0, 0, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0386 : BasePool := (.leaf ⟨((765, 6120, -4080), (-3480,
    3915,
    5220), (6480, 1380, 3285)), 0, 0, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0387 : BasePool := (.node gPool3p6_pool6Part0385
    gPool3p6_pool6Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0388 : BasePool := (.node gPool3p6_pool6Part0384
    gPool3p6_pool6Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0389 : BasePool := (.leaf ⟨((6525, -2520, -2400), (3480,
    4725,
    4500), (0, -5100, 5355)), 0, 0, 15, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0390 : BasePool := (.leaf ⟨((-5235, -180, -5220), (5220,
    -435,
    -5220), (-180, -7380, 435)), 0, 0, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0391 : BasePool := (.node gPool3p6_pool6Part0389
    gPool3p6_pool6Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0392 : BasePool := (.leaf ⟨((1615, 7106, -1258), (-1870,
    -833,
    -7106), (-6970, 1870, 1615)), 4, 6, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0393 : BasePool := (.leaf ⟨((-6815, -2030, 2030), (-70,
    5345,
    5110), (-2870, 4690, -4945)), 2, 0, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0394 : BasePool := (.node gPool3p6_pool6Part0392
    gPool3p6_pool6Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0395 : BasePool := (.node gPool3p6_pool6Part0391
    gPool3p6_pool6Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0396 : BasePool := (.node gPool3p6_pool6Part0388
    gPool3p6_pool6Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0397 : BasePool := (.leaf ⟨((-5185, 5270, -170), (3970,
    3745,
    -4990), (-3470, -3590, -5455)), 2, 0,
    10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0398 : BasePool := (.leaf ⟨((4495, -2590, -5270), (-3190,
    4495, -4930), (4930, 5270, 1615)), 3, 0, 4,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0399 : BasePool := (.node gPool3p6_pool6Part0397
    gPool3p6_pool6Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0400 : BasePool := (.leaf ⟨((-4145, -2410, -5630), (5410,
    1745, -4730), (2870, -6770, 785)), 3, 0,
    16, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0401 : BasePool := (.leaf ⟨((-7105, 1270, -1610), (-2030,
    -3535, 6170), (290, 6370, 3745)), 4, 0, 6,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0402 : BasePool := (.node gPool3p6_pool6Part0400
    gPool3p6_pool6Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0403 : BasePool := (.node gPool3p6_pool6Part0399
    gPool3p6_pool6Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0404 : BasePool := (.leaf ⟨((-7105, -2030, -290), (-1670,
    6335, -3430), (1190, -3230,
    -6545)), 4, 0, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0405 : BasePool := (.leaf ⟨((3185, 6670, -230), (-230,
    -145,
    -7390), (-6670, 3190, 145)),
    4, 0, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0406 : BasePool := (.node gPool3p6_pool6Part0404
    gPool3p6_pool6Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0407 : BasePool := (.leaf ⟨((-765, -4080, 6120), (-6672,
    -2205, -2304), (3096, -5760,
    -3453)), 0, 3, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0408 : BasePool := (.leaf ⟨((51, -3060, 6732), (-7380, 405,
    240), (-468, -6720, -3051)),
    0, 3, 10, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0409 : BasePool := (.node gPool3p6_pool6Part0407
    gPool3p6_pool6Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0410 : BasePool := (.node gPool3p6_pool6Part0406
    gPool3p6_pool6Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0411 : BasePool := (.node gPool3p6_pool6Part0403
    gPool3p6_pool6Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0412 : BasePool := (.node gPool3p6_pool6Part0396
    gPool3p6_pool6Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0413 : BasePool := (.leaf ⟨((405, 240, -7380), (6720, 3051,
    468),
    (3060, -6732, -51)), 0, 5, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0414 : BasePool := (.leaf ⟨((-1485, -1692, 7044), (-3780,
    6315, 720), (-6180,
    -3456, -2133)), 0, 5, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0415 : BasePool := (.node gPool3p6_pool6Part0413
    gPool3p6_pool6Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0416 : BasePool := (.leaf ⟨((2325, 6048, 3564), (-6480,
    405,
    3540), (2700,
    -4236, 5427)), 0, 5, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0417 : BasePool := (.leaf ⟨((5185, 4318, -3026), (-3470,
    -401,
    -6518), (-3970,
    5990, 1745)), 1, 5, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0418 : BasePool := (.node gPool3p6_pool6Part0416
    gPool3p6_pool6Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0419 : BasePool := (.node gPool3p6_pool6Part0415
    gPool3p6_pool6Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0420 : BasePool := (.leaf ⟨((-6721, -2890, 1078), (-2422,
    6545, 2446),
    (-1910, 1870, -6895)), 2, 3, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0421 : BasePool := (.leaf ⟨((769, -6650, -3142), (-7258,
    -175,
    -1406),
    (1190, 3230, -6545)), 2, 3, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0422 : BasePool := (.node gPool3p6_pool6Part0420
    gPool3p6_pool6Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0423 : BasePool := (.leaf ⟨((1135, -4730, 5570), (7306,
    625,
    -958),
    (142, 5650, 4769)), 2, 3, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0424 : BasePool := (.leaf ⟨((-5423, -986, -4930), (-2486,
    -5777, 3890),
    (-4370, 4510, 3905)), 2, 4, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0425 : BasePool := (.node gPool3p6_pool6Part0423
    gPool3p6_pool6Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0426 : BasePool := (.node gPool3p6_pool6Part0422
    gPool3p6_pool6Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0427 : BasePool := (.node gPool3p6_pool6Part0419
    gPool3p6_pool6Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0428 : BasePool := (.leaf ⟨((-2927, -4814, 4790),
    (-5714, -1073, -4570), (3670, -5510, -3295)), 2, 4, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0429 : BasePool := (.leaf ⟨((-3695, -5990, 2270),
    (-5878, 2129, -3950), (2546, -3778, -5825)), 2, 4, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0430 : BasePool := (.node gPool3p6_pool6Part0428
    gPool3p6_pool6Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0431 : BasePool := (.leaf ⟨((-6815, 70,
    2870), (-2842, 881, -6770), (-406, -7342, -785)), 2, 4, 12, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0432 : BasePool := (.leaf ⟨((4145, 6074, -782),
    (-4730, 3775, 4250), (3890, -1882, 6001)), 2, 6, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0433 : BasePool := (.node gPool3p6_pool6Part0431
    gPool3p6_pool6Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0434 : BasePool := (.node gPool3p6_pool6Part0430
    gPool3p6_pool6Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0435 : BasePool := (.leaf ⟨((-2255, 6790,
    -1870), (-4970, -143, 5474), (4990, 2926, 4607)), 2, 6, 4, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0436 : BasePool := (.leaf ⟨((545, 2630, -6890),
    (-2410, 6593, 2326), (6970, 2074, 1343)), 2, 6, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0437 : BasePool := (.node gPool3p6_pool6Part0435
    gPool3p6_pool6Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0438 : BasePool := (.leaf ⟨((-7105, 1610, 1270),
    (-1450, -7183, 994), (1450, 706, 7217)), 2, 6, 5, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0439 : BasePool := (.leaf ⟨((4255, -6026, 518), (5830,
    4255, 1610), (-1610, -518, 7199)), 2, 6, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0440 : BasePool := (.node gPool3p6_pool6Part0438
    gPool3p6_pool6Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0441 : BasePool := (.node gPool3p6_pool6Part0437
    gPool3p6_pool6Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0442 : BasePool := (.node gPool3p6_pool6Part0434
    gPool3p6_pool6Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0443 : BasePool := (.node gPool3p6_pool6Part0427
    gPool3p6_pool6Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0444 : BasePool := (.node gPool3p6_pool6Part0412
    gPool3p6_pool6Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0445 : BasePool := (.leaf ⟨((4465, 5878, 446), (-1930, 929,
    7078), (5570, -4390, 2095)), 2, 6, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0446 : BasePool := (.leaf ⟨((-6305, -2378, -3046), (-1210,
    -4321, 5878), (-3670, 5510, 3295)), 2, 6, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0447 : BasePool := (.node gPool3p6_pool6Part0445
    gPool3p6_pool6Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0448 : BasePool := (.leaf ⟨((2689, 6830, 898), (-6802,
    2785,
    -814), (-1090, -530, 7295)), 3, 3, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0449 : BasePool := (.leaf ⟨((-6895, -1910, -1870), (2650,
    -4207, -5474), (350, -5774, 4607)), 3, 6, 4, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0450 : BasePool := (.node gPool3p6_pool6Part0448
    gPool3p6_pool6Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0451 : BasePool := (.node gPool3p6_pool6Part0447
    gPool3p6_pool6Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0452 : BasePool := (.leaf ⟨((145, -3190, 6670), (-6250,
    -3617,
    -1594), (3950, -5606, -2767)), 3, 6, 5,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0453 : BasePool := (.leaf ⟨((5345, 3934, 3262), (-4130,
    545,
    6110), (3010, -6238, 2591)), 4, 5, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0454 : BasePool := (.node gPool3p6_pool6Part0452
    gPool3p6_pool6Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0455 : BasePool := (.leaf ⟨((-4655, 3674, 4418), (3430,
    -2785,
    5930), (4610, 5782, 49)), 4, 6, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0456 : BasePool := (.leaf ⟨((435, 5220, 5220), (5220,
    -3915,
    3480), (5220, 3480, -3915)), 0, 0, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0457 : BasePool := (.node gPool3p6_pool6Part0455
    gPool3p6_pool6Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0458 : BasePool := (.node gPool3p6_pool6Part0454
    gPool3p6_pool6Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0459 : BasePool := (.node gPool3p6_pool6Part0451
    gPool3p6_pool6Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0460 : BasePool := (.leaf ⟨((-3915, 3480, 5220), (3480,
    -3915,
    5220), (5220, 5220, 435)), 0, 0, 11,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0461 : BasePool := (.leaf ⟨((2465, -6670, 2030), (-4930,
    -145,
    5510), (-4930, -3190, -4495)), 1, 0, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0462 : BasePool := (.node gPool3p6_pool6Part0460
    gPool3p6_pool6Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0463 : BasePool := (.leaf ⟨((1131, 0, 7308), (0, 7395, 0),
    (-7308, 0, 1131)), 0, 2, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0464 : BasePool := (.leaf ⟨((2465,
    -170, 6970), (4930, -5185, -1870), (4930, 5270, -1615)), 4, 0, 0, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0465 : BasePool := (.node gPool3p6_pool6Part0463
    gPool3p6_pool6Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0466 : BasePool := (.node gPool3p6_pool6Part0462
    gPool3p6_pool6Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0467 : BasePool := (.leaf ⟨((4437, -5220, 2784), (5916,
    3915,
    -2088), (0, 3480, 6525)), 0, 3, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0468 : BasePool := (.leaf ⟨((7395, 0,
    0), (0, 6699, -3132), (0, 3132, 6699)), 0, 6, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0469 : BasePool := (.node gPool3p6_pool6Part0467
    gPool3p6_pool6Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0470 : BasePool := (.leaf ⟨((3915, 6264, -348),
    (-3480, 1827, -6264), (-5220, 3480, 3915)), 0, 5, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0471 : BasePool := (.leaf ⟨((-1105, -6970, 2210),
    (-7310, 1105, -170), (-170, -2210, -7055)), 1, 0, 0, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0472 : BasePool := (.node gPool3p6_pool6Part0470
    gPool3p6_pool6Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0473 : BasePool := (.node gPool3p6_pool6Part0469
    gPool3p6_pool6Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0474 : BasePool := (.node gPool3p6_pool6Part0466
    gPool3p6_pool6Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0475 : BasePool := (.node gPool3p6_pool6Part0459
    gPool3p6_pool6Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0476 : BasePool := (.leaf ⟨((2975, -3230, -5950), (5270,
    -2975, 4250), (-4250, -5950, 1105)), 3, 0, 0, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0477 : BasePool := (.leaf ⟨((4437, 2784, 5220), (0, 6525,
    -3480), (-5916, 2088, 3915)), 0, 4, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0478 : BasePool := (.node gPool3p6_pool6Part0476
    gPool3p6_pool6Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0479 : BasePool := (.leaf ⟨((3723, -1836, -6120), (-1836,
    6477, -3060), (6120, 3060, 2805)), 0, 1, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0480 : BasePool := (.leaf ⟨((-2805, -6120, -3060), (1224,
    2805, -6732), (6732, -3060, -51)), 0, 3, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0481 : BasePool := (.node gPool3p6_pool6Part0479
    gPool3p6_pool6Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0482 : BasePool := (.node gPool3p6_pool6Part0478
    gPool3p6_pool6Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0483 : BasePool := (.leaf ⟨((-6525, 3480, 0), (2088, 3915,
    -5916), (-2784, -5220, -4437)), 0, 2, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0484 : BasePool := (.leaf ⟨((51, -3060, -6732), (6732,
    2805,
    -1224), (3060, -6120, 2805)), 0, 2, 0, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0485 : BasePool := (.node gPool3p6_pool6Part0483
    gPool3p6_pool6Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0486 : BasePool := (.leaf ⟨((-1073, 7250, 986), (5510, 145,
    4930), (4814, 1450, -5423)), 4, 2, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0487 : BasePool := (.leaf ⟨((1711, 2030, 6902), (6902,
    -2465,
    -986), (2030, 6670, -2465)), 4, 3, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0488 : BasePool := (.node gPool3p6_pool6Part0486
    gPool3p6_pool6Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0489 : BasePool := (.node gPool3p6_pool6Part0485
    gPool3p6_pool6Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0490 : BasePool := (.node gPool3p6_pool6Part0482
    gPool3p6_pool6Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0491 : BasePool := (.leaf ⟨((-2465, -4930, -4930), (-5626,
    4495, -1682), (4118, 3190, -5249)), 4, 3, 15,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0492 : BasePool := (.leaf ⟨((145, 7250, -1450), (-3190,
    -1247,
    -6554), (-6670, 754, 3103)), 4, 6, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0493 : BasePool := (.node gPool3p6_pool6Part0491
    gPool3p6_pool6Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0494 : BasePool := (.leaf ⟨((-5355, 4500, 2400), (-5100,
    -4725, -2520), (0, -3480, 6525)), 0, 0, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0495 : BasePool := (.leaf ⟨((1247, 3190, -6554), (-7250,
    -145,
    -1450), (-754, 6670, 3103)), 4, 2, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0496 : BasePool := (.node gPool3p6_pool6Part0494
    gPool3p6_pool6Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0497 : BasePool := (.node gPool3p6_pool6Part0493
    gPool3p6_pool6Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0498 : BasePool := (.leaf ⟨((-765, -7320, -720), (6120,
    -1035,
    4020), (-4080, -180, 6165)), 0, 0,
    18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0499 : BasePool := (.leaf ⟨((1615, 6970, 1870), (1258,
    1615,
    -7106), (-7106, 1870, -833)), 1, 2, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0500 : BasePool := (.node gPool3p6_pool6Part0498
    gPool3p6_pool6Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0501 : BasePool := (.leaf ⟨((7055, -2210, -170), (-1666,
    -4913, -5270), (1462, 5066, -5185)), 4, 1, 0,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0502 : BasePool := (.leaf ⟨((-2465, 4930, 4930), (2378,
    -4321,
    5510), (6554, 3422, -145)), 1, 1, 10,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0503 : BasePool := (.node gPool3p6_pool6Part0501
    gPool3p6_pool6Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0504 : BasePool := (.node gPool3p6_pool6Part0500
    gPool3p6_pool6Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0505 : BasePool := (.node gPool3p6_pool6Part0497
    gPool3p6_pool6Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0506 : BasePool := (.node gPool3p6_pool6Part0490
    gPool3p6_pool6Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0507 : BasePool := (.node gPool3p6_pool6Part0475
    gPool3p6_pool6Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0508 : BasePool := (.node gPool3p6_pool6Part0444
    gPool3p6_pool6Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0509 : BasePool := (.node gPool3p6_pool6Part0381
    gPool3p6_pool6Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p6_pool6Part0510 : BasePool := (.node gPool3p6_pool6Part0254
    gPool3p6_pool6Part0509)

/-- Generated certificate root. -/
noncomputable def pool6 : BasePool := gPool3p6_pool6Part0510

theorem pool6_ok : poolValid 17 29 dirs17 dirs29 pool6 = true := by
  decide +kernel

end Sun273568.Quad.Geo3
