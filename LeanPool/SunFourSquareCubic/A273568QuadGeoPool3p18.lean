/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable3

/-! # Quad Geo Pool3p18 -/

@[expose] public section

namespace Sun273568.Quad.Geo3
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool18` for the quad geo pool3p18 case. -/
noncomputable abbrev gPool3p18_pool18Part0000 : BasePool := (.leaf ⟨((5537, 1666, 4610), (4334,
    -4913, -3430), (2290, 5270, -4655)), 3, 1, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0001 : BasePool := (.leaf ⟨((6127, -4114, -470), (-3886,
    -5423,
    -3190), (1430, 2890, -6655)), 3, 1, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0002 : BasePool := (.node gPool3p18_pool18Part0000
    gPool3p18_pool18Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0003 : BasePool := (.leaf ⟨((3905, 790, 6230), (-6278,
    671,
    3850), (-154, -7322, 1025)), 3, 1, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0004 : BasePool := (.leaf ⟨((5887, 2066, 3970), (-4466,
    3137, 4990),
    (-290, -6370, 3745)), 3, 1, 5, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0005 : BasePool := (.node gPool3p18_pool18Part0003
    gPool3p18_pool18Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0006 : BasePool := (.node gPool3p18_pool18Part0002
    gPool3p18_pool18Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0007 : BasePool := (.leaf ⟨((7295, 1210, -70), (1142,
    -6719,
    2870), (406, -2842, -6815)), 3, 1, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0008 : BasePool := (.leaf ⟨((-959, 4838, -5510), (-6170,
    -3535,
    -2030), (-3962, 4334, 4495)), 3, 1, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0009 : BasePool := (.node gPool3p18_pool18Part0007
    gPool3p18_pool18Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0010 : BasePool := (.leaf ⟨((5423, 4114, -2890), (3886,
    -6127, -1430), (-3190, -470, -6655)), 3, 1, 11, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0011 : BasePool := (.leaf ⟨((7183, -706, -1610), (-994,
    -7217, -1270), (-1450, 1450, -7105)), 3, 1, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0012 : BasePool := (.node gPool3p18_pool18Part0010
    gPool3p18_pool18Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0013 : BasePool := (.node gPool3p18_pool18Part0009
    gPool3p18_pool18Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0014 : BasePool := (.node gPool3p18_pool18Part0006
    gPool3p18_pool18Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0015 : BasePool := (.leaf ⟨((5729,
    4522, 1190), (4550, -5825, 230), (1078, 554, -7295)), 3, 1, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0016 : BasePool := (.leaf ⟨((-6335, 2030,
    -3230), (3746, 4495, -4522), (722, -5510, -4879)), 3, 2, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0017 : BasePool := (.node gPool3p18_pool18Part0015
    gPool3p18_pool18Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0018 : BasePool := (.leaf ⟨((5137, 950,
    -5234), (-4730, 4145, -3890), (2434, 6050, 3487)), 3, 2, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0019 : BasePool := (.leaf ⟨((-2575, -2270,
    -6550), (-1454, -6655, 2878), (-6778, 2290, 1871)), 3, 2, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0020 : BasePool := (.node gPool3p18_pool18Part0018
    gPool3p18_pool18Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0021 : BasePool := (.node gPool3p18_pool18Part0017
    gPool3p18_pool18Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0022 : BasePool := (.leaf ⟨((4031, -5510, -2842), (2842,
    4655, -4994), (5510, 1630, 4655)), 3, 2, 14, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0023 : BasePool := (.leaf ⟨((4063, -4270, -4466), (-5950,
    -4145, -1450), (-1666, 4390, -5713)), 3, 2, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0024 : BasePool := (.node gPool3p18_pool18Part0022
    gPool3p18_pool18Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0025 : BasePool := (.leaf ⟨((3695, 4090, -4930), (-502,
    -5489, -4930), (-6386, 2798, -2465)), 3, 4, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0026 : BasePool := (.leaf ⟨((-7183, 1294, 1190), (1694,
    6433, 3230), (-470, 3410, -6545)), 3, 4, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0027 : BasePool := (.node gPool3p18_pool18Part0025
    gPool3p18_pool18Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0028 : BasePool := (.node gPool3p18_pool18Part0024
    gPool3p18_pool18Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0029 : BasePool := (.node gPool3p18_pool18Part0021
    gPool3p18_pool18Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0030 : BasePool := (.node gPool3p18_pool18Part0014
    gPool3p18_pool18Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0031 : BasePool := (.leaf ⟨((-6335, 3230, -2030), (722,
    4879, 5510), (3746, 4522, -4495)),
    3, 4, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0032 : BasePool := (.leaf ⟨((3151, -4318, 5110), (-6670,
    -2465, 2030), (518, -5474, -4945)), 3, 4,
    2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0033 : BasePool := (.node gPool3p18_pool18Part0031
    gPool3p18_pool18Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0034 : BasePool := (.leaf ⟨((-3103, 754, -6670), (-3746,
    5903, 2410), (5570, 4390, -2095)), 3, 4,
    7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0035 : BasePool := (.leaf ⟨((1727, 5914, -4090), (86,
    -4223,
    -6070), (-7190, 1370, -1055)), 3, 4, 10,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0036 : BasePool := (.node gPool3p18_pool18Part0034
    gPool3p18_pool18Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0037 : BasePool := (.node gPool3p18_pool18Part0033
    gPool3p18_pool18Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0038 : BasePool := (.leaf ⟨((-4927, 4186, 3590), (-3514,
    1327, -6370), (-4250, -5950,
    1105)), 3, 4, 15, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0039 : BasePool := (.leaf ⟨((5215, -4798, -2114), (-370,
    -3311, 6602), (-5230, -4550,
    -2575)), 3, 5, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0040 : BasePool := (.node gPool3p18_pool18Part0038
    gPool3p18_pool18Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0041 : BasePool := (.leaf ⟨((4495, 3746, 4522), (2030,
    -6335, 3230), (5510, -722,
    -4879)), 3, 6, 1, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0042 : BasePool := (.leaf ⟨((7105, -1450, 1450), (1270,
    7217, 994), (-1610, -706, 7183)),
    3, 6, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0043 : BasePool := (.node gPool3p18_pool18Part0041
    gPool3p18_pool18Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0044 : BasePool := (.node gPool3p18_pool18Part0040
    gPool3p18_pool18Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0045 : BasePool := (.node gPool3p18_pool18Part0037
    gPool3p18_pool18Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0046 : BasePool := (.leaf ⟨((7055, 1462, -1666), (-1190,
    -2191, -6962),
    (-1870, 6910, -1855)), 3, 6, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0047 : BasePool := (.leaf ⟨((-527, 2414, -6970), (5986,
    4223, 1010), (4310,
    -5570, -2255)), 4, 1, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0048 : BasePool := (.node gPool3p18_pool18Part0046
    gPool3p18_pool18Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0049 : BasePool := (.leaf ⟨((799, 782, 7310), (-6610,
    3295,
    370), (-3218,
    -6574, 1055)), 4, 1, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0050 : BasePool := (.leaf ⟨((-3905, 1610, -6070), (6202,
    2111, -3430), (986, -6902,
    -2465)), 4, 1, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0051 : BasePool := (.node gPool3p18_pool18Part0049
    gPool3p18_pool18Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0052 : BasePool := (.node gPool3p18_pool18Part0048
    gPool3p18_pool18Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0053 : BasePool := (.leaf ⟨((6545, -1190, -3230), (2918,
    5599, 3850),
    (1826, -4682, 5425)), 4, 1, 13, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0054 : BasePool := (.leaf ⟨((4097, 3046, 5350), (4454,
    -5903, -50), (4250,
    3250, -5105)), 4, 1, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0055 : BasePool := (.node gPool3p18_pool18Part0053
    gPool3p18_pool18Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0056 : BasePool := (.leaf ⟨((6001, -2182, -3730), (4250,
    1825, 5770),
    (-782, -6826, 2735)), 4, 1, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0057 : BasePool := (.leaf ⟨((5903, -4454, -50), (-3046,
    -4097, 5350),
    (-3250, -4250, -5105)), 4, 4, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0058 : BasePool := (.node gPool3p18_pool18Part0056
    gPool3p18_pool18Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0059 : BasePool := (.node gPool3p18_pool18Part0055
    gPool3p18_pool18Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0060 : BasePool := (.node gPool3p18_pool18Part0052
    gPool3p18_pool18Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0061 : BasePool := (.node gPool3p18_pool18Part0045
    gPool3p18_pool18Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0062 : BasePool := (.node gPool3p18_pool18Part0030
    gPool3p18_pool18Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0063 : BasePool := (.leaf ⟨((-2975,
    -5950, 3230), (4558, -4369, -3850), (5006, 442, 5425)), 4, 4, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0064 : BasePool := (.leaf ⟨((4879, -4522,
    3230), (-5510, -4495, 2030), (722, -3746, -6335)), 4, 4, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0065 : BasePool := (.node gPool3p18_pool18Part0063
    gPool3p18_pool18Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0066 : BasePool := (.leaf ⟨((6385,
    -3730, -70), (2738, 4591, 5110), (-2534, -4438, 5345)), 4, 4, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0067 : BasePool := (.leaf ⟨((-5345, 3122,
    4046), (-4690, -671, -5678), (-2030, -6670, 2465)), 4, 5, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0068 : BasePool := (.node gPool3p18_pool18Part0066
    gPool3p18_pool18Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0069 : BasePool := (.node gPool3p18_pool18Part0065
    gPool3p18_pool18Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0070 : BasePool := (.leaf ⟨((5825, 2914, 3502), (-2270,
    6785, -1870), (-3950, 398, 6239)), 4, 5, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0071 : BasePool := (.leaf ⟨((-1745, 4730, -5410), (5990,
    4033, 1594), (3970, -4006, -4783)), 4, 5, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0072 : BasePool := (.node gPool3p18_pool18Part0070
    gPool3p18_pool18Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0073 : BasePool := (.leaf ⟨((-1105, 4522, 5746), (7190,
    1729, 22), (-1330, 5590, -4655)), 4, 5, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0074 : BasePool := (.leaf ⟨((2975, 6562, 1666), (-50,
    1841,
    -7162), (-6770, 2870, 785)), 4, 5, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0075 : BasePool := (.node gPool3p18_pool18Part0073
    gPool3p18_pool18Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0076 : BasePool := (.node gPool3p18_pool18Part0072
    gPool3p18_pool18Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0077 : BasePool := (.node gPool3p18_pool18Part0069
    gPool3p18_pool18Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0078 : BasePool := (.leaf ⟨((-1855, 3730, -6110), (-350,
    6257, 3926), (7150, 1274, -1393)), 4, 5, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0079 : BasePool := (.leaf ⟨((5185, -3298, -4114), (-670,
    5311, -5102), (5230, 3950, 3425)), 4, 5, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0080 : BasePool := (.node gPool3p18_pool18Part0078
    gPool3p18_pool18Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0081 : BasePool := (.leaf ⟨((5215, 2114, -4798), (5230,
    -2575, 4550), (-370, -6602, -3311)), 4, 5, 15,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0082 : BasePool := (.leaf ⟨((5215, 686, 5198), (-370,
    -7265,
    1330), (5230, -1198, -5089)), 4, 5, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0083 : BasePool := (.node gPool3p18_pool18Part0081
    gPool3p18_pool18Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0084 : BasePool := (.node gPool3p18_pool18Part0080
    gPool3p18_pool18Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0085 : BasePool := (.leaf ⟨((7105, 986, -1798), (1270,
    2975,
    6650), (1610, -6698, 2689)), 4, 6, 2,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0086 : BasePool := (.leaf ⟨((5455, -790, -4930), (170,
    7327,
    -986), (4990, 614, 5423)), 4, 6, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0087 : BasePool := (.node gPool3p18_pool18Part0085
    gPool3p18_pool18Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0088 : BasePool := (.leaf ⟨((5105, 4990, 1930), (-50,
    -2623,
    6914), (5350, -4786, -1777)), 4, 6, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0089 : BasePool := (.leaf ⟨((5185, -1462, 5066), (-2330,
    -7009, 362), (4730, -1850, -5375)), 4, 6, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0090 : BasePool := (.node gPool3p18_pool18Part0088
    gPool3p18_pool18Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0091 : BasePool := (.node gPool3p18_pool18Part0087
    gPool3p18_pool18Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0092 : BasePool := (.node gPool3p18_pool18Part0084
    gPool3p18_pool18Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0093 : BasePool := (.node gPool3p18_pool18Part0077
    gPool3p18_pool18Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0094 : BasePool := (.leaf ⟨((-5185, -974, 5182), (1870,
    -7135, 530), (4930, 1682, 5249)), 4,
    6, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0095 : BasePool := (.leaf ⟨((6525, -3480, 0), (-3480,
    -6525,
    0), (0, 0, -7395)), 0, 0, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0096 : BasePool := (.node gPool3p18_pool18Part0094
    gPool3p18_pool18Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0097 : BasePool := (.leaf ⟨((2465, -6902, -986), (4930,
    2465, -4930), (4930, 986, 5423)), 4, 5, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0098 : BasePool := (.leaf ⟨((6525, 0, 3480), (0, -7395,
    0),
    (3480, 0, -6525)), 0, 0, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0099 : BasePool := (.node gPool3p18_pool18Part0097
    gPool3p18_pool18Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0100 : BasePool := (.node gPool3p18_pool18Part0096
    gPool3p18_pool18Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0101 : BasePool := (.leaf ⟨((145, -6670, 3190), (4930,
    2465,
    4930), (-5510, 2030, 4495)), 3, 0, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0102 : BasePool := (.leaf ⟨((3915,
    6264, 348), (-3480, 1827, 6264), (5220, -3480, 3915)), 0, 6, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0103 : BasePool := (.node gPool3p18_pool18Part0101
    gPool3p18_pool18Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0104 : BasePool := (.leaf ⟨((3213,
    4284, 5100), (-5916, 4437, 0), (-3060, -4080, 5355)), 0, 1, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0105 : BasePool := (.leaf ⟨((3915, 5220,
    -3480), (-5916, 4437, 0), (2088, 2784, 6525)), 0, 1, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0106 : BasePool := (.node gPool3p18_pool18Part0104
    gPool3p18_pool18Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0107 : BasePool := (.node gPool3p18_pool18Part0103
    gPool3p18_pool18Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0108 : BasePool := (.node gPool3p18_pool18Part0100
    gPool3p18_pool18Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0109 : BasePool := (.leaf ⟨((-2465, -6902, 986), (-2030,
    1711, 6902), (-6670, 2030, -2465)), 2, 6, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0110 : BasePool := (.leaf ⟨((-6579, -1428, -3060), (3060,
    -5355, -4080), (-1428, -4896, 5355)), 0, 4, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0111 : BasePool := (.node gPool3p18_pool18Part0109
    gPool3p18_pool18Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0112 : BasePool := (.leaf ⟨((-145, 6554, 3422), (4930,
    -2465, 4930), (5510, 2378, -4321)), 1, 5, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0113 : BasePool := (.leaf ⟨((-6815, 406, -2842), (2030,
    -4495, -5510), (-2030, -5858, 4031)), 2, 5, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0114 : BasePool := (.node gPool3p18_pool18Part0112
    gPool3p18_pool18Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0115 : BasePool := (.node gPool3p18_pool18Part0111
    gPool3p18_pool18Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0116 : BasePool := (.leaf ⟨((6815, 2030, 2030), (-2030,
    7105, -290), (-2030, -290, 7105)), 1, 0, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0117 : BasePool := (.leaf ⟨((-765, -6120, -4080), (-408,
    4131, -6120), (7344, -408, -765)), 0, 1, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0118 : BasePool := (.node gPool3p18_pool18Part0116
    gPool3p18_pool18Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0119 : BasePool := (.leaf ⟨((4321, 3422, -4930), (-5510,
    -145, -4930), (-2378, 6554, 2465)), 4, 4, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0120 : BasePool := (.leaf ⟨((2805, -6840, 180), (6120,
    2595,
    3240), (-3060, -1080, 6645)), 0, 0, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0121 : BasePool := (.node gPool3p18_pool18Part0119
    gPool3p18_pool18Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0122 : BasePool := (.node gPool3p18_pool18Part0118
    gPool3p18_pool18Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0123 : BasePool := (.node gPool3p18_pool18Part0115
    gPool3p18_pool18Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0124 : BasePool := (.node gPool3p18_pool18Part0108
    gPool3p18_pool18Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0125 : BasePool := (.node gPool3p18_pool18Part0093
    gPool3p18_pool18Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0126 : BasePool := (.node gPool3p18_pool18Part0062
    gPool3p18_pool18Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0127 : BasePool := (.leaf ⟨((-2465, 986, 6902), (170,
    7327,
    -986), (-6970,
    -170, -2465)), 4, 6, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0128 : BasePool := (.leaf ⟨((1265, 4030, -6070), (5830,
    -4255, -1610), (-4370, -4510,
    -3905)), 3, 0, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0129 : BasePool := (.node gPool3p18_pool18Part0127
    gPool3p18_pool18Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0130 : BasePool := (.leaf ⟨((-145, -6670, -3190), (1450,
    3103, -6554), (7250, -754,
    1247)), 1, 6, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0131 : BasePool := (.leaf ⟨((-2205, 5760, -4080), (-6720,
    -405, 3060), (2160, 4620, 5355)),
    0, 0, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0132 : BasePool := (.node gPool3p18_pool18Part0130
    gPool3p18_pool18Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0133 : BasePool := (.node gPool3p18_pool18Part0129
    gPool3p18_pool18Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0134 : BasePool := (.leaf ⟨((1995, -1980, 6840), (-6660,
    1995, 2520), (-2520,
    -6840, -1245)), 0, 0, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0135 : BasePool := (.leaf ⟨((-4097, -6154, 170), (-4250,
    2975, 5270), (-4454, 2822,
    -5185)), 4, 4, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0136 : BasePool := (.node gPool3p18_pool18Part0134
    gPool3p18_pool18Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0137 : BasePool := (.leaf ⟨((-2805, 3060, 6120), (-180,
    -6645, 3240), (6840, 1080,
    2595)), 0, 0, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0138 : BasePool := (.leaf ⟨((5185, -3298, 4114), (-1870,
    -6545, -2890), (4930, 986,
    -5423)), 3, 6, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0139 : BasePool := (.node gPool3p18_pool18Part0137
    gPool3p18_pool18Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0140 : BasePool := (.node gPool3p18_pool18Part0136
    gPool3p18_pool18Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0141 : BasePool := (.node gPool3p18_pool18Part0133
    gPool3p18_pool18Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0142 : BasePool := (.leaf ⟨((-5185, -1870, -4930),
    (-4570,
    -1855,
    5510), (-2630, 6910, 145)), 1, 0, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0143 : BasePool := (.leaf ⟨((-3695, -1490, -6230),
    (-5990,
    -1745, 3970),
    (-2270, 7030, -335)), 1, 0, 14, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0144 : BasePool := (.node gPool3p18_pool18Part0142
    gPool3p18_pool18Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0145 : BasePool := (.leaf ⟨((-4145, 5410, -2870), (2410,
    -1745,
    -6770), (-5630, -4730, -785)), 1, 0, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0146 : BasePool := (.leaf ⟨((-1825, 5770, 4250), (2350,
    4625,
    -5270), (-6770, 50, -2975)), 3, 0, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0147 : BasePool := (.node gPool3p18_pool18Part0145
    gPool3p18_pool18Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0148 : BasePool := (.node gPool3p18_pool18Part0144
    gPool3p18_pool18Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0149 : BasePool := (.leaf ⟨((7105, -1450, 1450), (-50,
    5105, 5350), (-2050, -5150, 4895)), 3, 0, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0150 : BasePool := (.leaf ⟨((-6545, 290, -3430), (1190,
    7105,
    -1670), (3230, -2030, -6335)), 4, 0, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0151 : BasePool := (.node gPool3p18_pool18Part0149
    gPool3p18_pool18Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0152 : BasePool := (.leaf ⟨((3555, -5040, -4080), (6480,
    2589, 2448), (-240, -4752, 5661)), 0, 6, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0153 : BasePool := (.leaf ⟨((1395, -5700, -4500), (1860,
    -4149,
    5832), (-7020, -2232, 651)), 0, 6, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0154 : BasePool := (.node gPool3p18_pool18Part0152
    gPool3p18_pool18Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0155 : BasePool := (.node gPool3p18_pool18Part0151
    gPool3p18_pool18Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0156 : BasePool := (.node gPool3p18_pool18Part0148
    gPool3p18_pool18Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0157 : BasePool := (.node gPool3p18_pool18Part0141
    gPool3p18_pool18Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0158 : BasePool := (.leaf ⟨((765,
    -6672, 3096), (-4080, 2205, 5760), (-6120, -2304, -3453)), 0, 6, 18, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0159 : BasePool := (.leaf ⟨((2465,
    -4930, 4930), (170, -5185, -5270), (6970, 1870, -1615)), 2, 0, 0, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0160 : BasePool := (.node gPool3p18_pool18Part0158
    gPool3p18_pool18Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0161 : BasePool := (.leaf ⟨((-1035, 180, 7320), (4020,
    -6165, 720), (6120, 4080, 765)), 0, 0, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0162 : BasePool := (.leaf ⟨((2205,
    2160, 6720), (-4080, -5355, 3060), (5760, -4620, -405)), 0, 0, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0163 : BasePool := (.node gPool3p18_pool18Part0161
    gPool3p18_pool18Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0164 : BasePool := (.node gPool3p18_pool18Part0160
    gPool3p18_pool18Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0165 : BasePool := (.leaf ⟨((-405, 3540, 6480), (7380,
    405,
    240), (-240, 6480, -3555)), 0, 0, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0166 : BasePool := (.leaf ⟨((1105,
    -2414, 6902), (7310, 527, -986), (-170, 6970, 2465)), 2, 6, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0167 : BasePool := (.node gPool3p18_pool18Part0165
    gPool3p18_pool18Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0168 : BasePool := (.leaf ⟨((5185,
    3026, 4318), (-1870, -4607, 5474), (4930, -4930, -2465)), 3, 5, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0169 : BasePool := (.leaf ⟨((2975, 1666,
    -6562), (5950, -4063, 1666), (-3230, -5950, -2975)), 3, 5, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0170 : BasePool := (.node gPool3p18_pool18Part0168
    gPool3p18_pool18Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0171 : BasePool := (.node gPool3p18_pool18Part0167
    gPool3p18_pool18Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0172 : BasePool := (.node gPool3p18_pool18Part0164
    gPool3p18_pool18Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0173 : BasePool := (.leaf ⟨((-4415, -5630, 1870), (-5930,
    4255, -1190), (-170, -2210, -7055)), 1, 0, 1, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0174 : BasePool := (.leaf ⟨((4415, 170, 5930), (-1870,
    7055,
    1190), (-5630, -2210, 4255)), 1, 0, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0175 : BasePool := (.node gPool3p18_pool18Part0173
    gPool3p18_pool18Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0176 : BasePool := (.leaf ⟨((-4655, -5270, 2290), (1630,
    1615, 7030), (-5510, 4930, 145)), 1, 0, 3, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0177 : BasePool := (.leaf ⟨((1055, -2470, 6890), (4030,
    -5615, -2630), (6110, 4130, 545)), 1, 0, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0178 : BasePool := (.node gPool3p18_pool18Part0176
    gPool3p18_pool18Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0179 : BasePool := (.node gPool3p18_pool18Part0175
    gPool3p18_pool18Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0180 : BasePool := (.leaf ⟨((-145, -2290, -7030), (-5510,
    -4655, 1630), (-4930, 5270, -1615)), 1, 0, 15, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0181 : BasePool := (.leaf ⟨((5185, 4570, -2630), (1870,
    1855, 6910), (4930, -5510, 145)), 1, 0, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0182 : BasePool := (.node gPool3p18_pool18Part0180
    gPool3p18_pool18Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0183 : BasePool := (.leaf ⟨((5105, 4250, 3250), (-3250,
    -1105, 6550), (4250, -5950, 1105)), 2, 0, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0184 : BasePool := (.leaf ⟨((4495, -5270, -2590), (4930,
    1615, 5270), (-3190, -4930, 4495)), 2, 0, 3, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0185 : BasePool := (.node gPool3p18_pool18Part0183
    gPool3p18_pool18Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0186 : BasePool := (.node gPool3p18_pool18Part0182
    gPool3p18_pool18Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0187 : BasePool := (.node gPool3p18_pool18Part0179
    gPool3p18_pool18Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0188 : BasePool := (.node gPool3p18_pool18Part0172
    gPool3p18_pool18Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0189 : BasePool := (.node gPool3p18_pool18Part0157
    gPool3p18_pool18Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0190 : BasePool := (.leaf ⟨((3295, -5510, -3670), (1090,
    4495, -5770), (6530, 2030,
    2815)), 2, 0, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0191 : BasePool := (.leaf ⟨((-335, 3970, 6230), (-7030,
    1745, -1490), (-2270, -5990, 3695)),
    2, 0, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0192 : BasePool := (.node gPool3p18_pool18Part0190
    gPool3p18_pool18Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0193 : BasePool := (.leaf ⟨((-145, -7030, 2290), (-4930,
    -1615, -5270), (5510, -1630,
    -4655)), 2, 0, 11, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0194 : BasePool := (.leaf ⟨((-2255, -6790, 1870), (1010,
    -2255, -6970), (6970, -1870,
    1615)), 3, 0, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0195 : BasePool := (.node gPool3p18_pool18Part0193
    gPool3p18_pool18Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0196 : BasePool := (.node gPool3p18_pool18Part0192
    gPool3p18_pool18Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0197 : BasePool := (.leaf ⟨((-6145, 1150, 3950), (-3850,
    895, -6250),
    (-1450, -7250, -145)), 3, 0, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0198 : BasePool := (.leaf ⟨((-6145, 1450, -3850), (3950,
    145, -6250),
    (-1150, -7250, -895)), 3, 0, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0199 : BasePool := (.node gPool3p18_pool18Part0197
    gPool3p18_pool18Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0200 : BasePool := (.leaf ⟨((-4145, -5410, -2870),
    (-2410,
    -1745,
    6770), (-5630, 4730, -785)), 3, 0, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0201 : BasePool := (.leaf ⟨((3185, 6670, 230), (-230,
    -145,
    7390),
    (6670, -3190, 145)), 3, 0, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0202 : BasePool := (.node gPool3p18_pool18Part0200
    gPool3p18_pool18Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0203 : BasePool := (.node gPool3p18_pool18Part0199
    gPool3p18_pool18Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0204 : BasePool := (.node gPool3p18_pool18Part0196
    gPool3p18_pool18Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0205 : BasePool := (.leaf ⟨((1745, 5410, -4730),
    (-2410, -4145, -5630), (-6770, 2870, 785)), 4, 0, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0206 : BasePool := (.leaf ⟨((-385, 6670, -3170),
    (-7370, -145, 590), (470, 3190, 6655)), 4, 0, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0207 : BasePool := (.node gPool3p18_pool18Part0205
    gPool3p18_pool18Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0208 : BasePool := (.leaf ⟨((-1131, -7308, 0),
    (-5292, 819, 5100), (-5040, 780, -5355)), 0, 1, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0209 : BasePool := (.leaf ⟨((819, 5292, 5100), (7308,
    -1131, 0), (780, 5040, -5355)), 0, 1, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0210 : BasePool := (.node gPool3p18_pool18Part0208
    gPool3p18_pool18Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0211 : BasePool := (.node gPool3p18_pool18Part0207
    gPool3p18_pool18Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0212 : BasePool := (.leaf ⟨((3723, 6264, -1260),
    (6120, -3915, -1380), (-1836, -348, -7155)), 0, 1, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0213 : BasePool := (.leaf ⟨((5355, 5040, 780), (4896,
    -5397, 1260), (1428, -396, -7245)), 0, 1, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0214 : BasePool := (.node gPool3p18_pool18Part0212
    gPool3p18_pool18Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0215 : BasePool := (.leaf ⟨((-3123, -3060, -5964),
    (-5364, -2805, 4248), (-4020, 6120, -1035)), 0, 2, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0216 : BasePool := (.leaf ⟨((3723, 6120, -1836), (6264,
    -3915, -348), (-1260, -1380, -7155)), 0, 2, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0217 : BasePool := (.node gPool3p18_pool18Part0215
    gPool3p18_pool18Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0218 : BasePool := (.node gPool3p18_pool18Part0214
    gPool3p18_pool18Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0219 : BasePool := (.node gPool3p18_pool18Part0211
    gPool3p18_pool18Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0220 : BasePool := (.node gPool3p18_pool18Part0204
    gPool3p18_pool18Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0221 : BasePool := (.leaf ⟨((-651, -7020, 2232), (4500,
    1395, 5700), (-5832, 1860, 4149)), 0, 2, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0222 : BasePool := (.leaf ⟨((3723, 1836, 6120), (4500,
    4275,
    -4020), (-4536, 5748, 1035)), 0, 4, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0223 : BasePool := (.node gPool3p18_pool18Part0221
    gPool3p18_pool18Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0224 : BasePool := (.leaf ⟨((-3915, -2088, 5916), (6120,
    -2805, 3060), (1380, 6516, 3213)), 0, 5, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0225 : BasePool := (.leaf ⟨((-405,
    -7212, -1584), (-4620, 1485, -5580), (5760, 684, -4587)), 0, 6, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0226 : BasePool := (.node gPool3p18_pool18Part0224
    gPool3p18_pool18Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0227 : BasePool := (.node gPool3p18_pool18Part0223
    gPool3p18_pool18Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0228 : BasePool := (.leaf ⟨((3745, -3590, -5270), (182,
    -6049, 4250), (-6374, -2282, -2975)), 1, 1, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0229 : BasePool := (.leaf ⟨((-4031, -5858, -2030),
    (-2030,
    3535, -6170), (5858, -2806, -3535)), 1, 1, 7, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0230 : BasePool := (.node gPool3p18_pool18Part0228
    gPool3p18_pool18Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0231 : BasePool := (.leaf ⟨((5423, 4814, -1450), (2686,
    -4577, -5150), (-4250, 3250, -5105)), 1, 1, 18,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0232 : BasePool := (.leaf ⟨((959, 6170, 3962), (-4838,
    3535,
    -4334), (-5510, -2030, 4495)), 1, 2, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0233 : BasePool := (.node gPool3p18_pool18Part0231
    gPool3p18_pool18Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0234 : BasePool := (.node gPool3p18_pool18Part0230
    gPool3p18_pool18Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0235 : BasePool := (.node gPool3p18_pool18Part0227
    gPool3p18_pool18Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0236 : BasePool := (.leaf ⟨((6305, 1430, 3590), (134,
    6785,
    -2938), (-3862, 2570, 5759)), 1,
    2, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0237 : BasePool := (.leaf ⟨((-7055, -1190, -1870), (1462,
    2191, -6910), (1666, -6962, -1855)), 2, 1,
    18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0238 : BasePool := (.node gPool3p18_pool18Part0236
    gPool3p18_pool18Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0239 : BasePool := (.leaf ⟨((-145, -4618, -5774), (-3190,
    5249, -4118), (6670, 2410, -2095)), 2,
    5, 8, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0240 : BasePool := (.leaf ⟨((3505, 3470, -5510), (-6446,
    2735, -2378), (922, 5930, 4321)), 3, 2, 6,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0241 : BasePool := (.node gPool3p18_pool18Part0239
    gPool3p18_pool18Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0242 : BasePool := (.node gPool3p18_pool18Part0238
    gPool3p18_pool18Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0243 : BasePool := (.leaf ⟨((-1217, 50, 7294), (-2030,
    -7105, -290), (7006, -2050, 1183)), 3,
    2, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0244 : BasePool := (.leaf ⟨((4223, 5986, 1010), (2414,
    -527,
    -6970), (-5570, 4310, -2255)), 3, 4, 9,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0245 : BasePool := (.node gPool3p18_pool18Part0243
    gPool3p18_pool18Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0246 : BasePool := (.leaf ⟨((545, 2410, 6970), (-2630,
    6593,
    -2074), (-6890, -2326, 1343)), 4, 6, 1,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0247 : BasePool := (.leaf ⟨((-7055, 506, -2158), (170,
    -7055, -2210), (-2210, -2158, 6719)), 4, 6, 18,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0248 : BasePool := (.node gPool3p18_pool18Part0246
    gPool3p18_pool18Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0249 : BasePool := (.node gPool3p18_pool18Part0245
    gPool3p18_pool18Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0250 : BasePool := (.node gPool3p18_pool18Part0242
    gPool3p18_pool18Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0251 : BasePool := (.node gPool3p18_pool18Part0235
    gPool3p18_pool18Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0252 : BasePool := (.node gPool3p18_pool18Part0220
    gPool3p18_pool18Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0253 : BasePool := (.node gPool3p18_pool18Part0189
    gPool3p18_pool18Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0254 : BasePool := (.node gPool3p18_pool18Part0126
    gPool3p18_pool18Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0255 : BasePool := (.leaf ⟨((2465, -4930, -4930),
    (-986, -5423, 4930), (-6902, -986, -2465)), 1, 1, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0256 : BasePool := (.leaf ⟨((-4495, 2030, -5510),
    (-4930, 2465, 4930), (3190, 6670, -145)), 2, 0, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0257 : BasePool := (.node gPool3p18_pool18Part0255
    gPool3p18_pool18Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0258 : BasePool := (.leaf ⟨((145, 7250, -1450),
    (7250, 145, 1450), (1450, -1450, -7105)), 4, 0, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0259 : BasePool := (.leaf ⟨((-1073, 5510, -4814), (7250,
    145, -1450), (-986, -4930, -5423)), 3, 2, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0260 : BasePool := (.node gPool3p18_pool18Part0258
    gPool3p18_pool18Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0261 : BasePool := (.node gPool3p18_pool18Part0257
    gPool3p18_pool18Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0262 : BasePool := (.leaf ⟨((5355, -5100, 0),
    (3060, 3213, 5916), (-4080, -4284, 4437)), 0, 6, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0263 : BasePool := (.leaf ⟨((7055, 1190, 1870), (-1870,
    6545, 2890), (-1190, -3230, 6545)), 2, 0, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0264 : BasePool := (.node gPool3p18_pool18Part0262
    gPool3p18_pool18Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0265 : BasePool := (.leaf ⟨((-2465, 5678, -4046),
    (-4930, 1615, 5270), (4930, 4454, 3247)), 3, 5, 0, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0266 : BasePool := (.leaf ⟨((-5185, 5270, 170), (-1870,
    -1615, -6970), (-4930, -4930, 2465)), 1, 0, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0267 : BasePool := (.node gPool3p18_pool18Part0265
    gPool3p18_pool18Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0268 : BasePool := (.node gPool3p18_pool18Part0264
    gPool3p18_pool18Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0269 : BasePool := (.node gPool3p18_pool18Part0261
    gPool3p18_pool18Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0270 : BasePool := (.leaf ⟨((-2975,
    4250, 5270), (-5950, 1105, -4250), (-3230, -5950, 2975)), 4, 0, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0271 : BasePool := (.leaf ⟨((7055, -1462,
    -1666), (170, -5185, 5270), (-2210, -5066, -4913)), 1, 5, 0, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0272 : BasePool := (.node gPool3p18_pool18Part0270
    gPool3p18_pool18Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0273 : BasePool := (.leaf ⟨((-6545,
    1190, -3230), (1190, -5729, -4522), (-3230, -4522, 4879)), 3, 5, 0, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0274 : BasePool := (.leaf ⟨((-1105,
    4250, 5950), (6970, 2431, -442), (-2210, 5542, -4369)), 2, 5, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0275 : BasePool := (.node gPool3p18_pool18Part0273
    gPool3p18_pool18Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0276 : BasePool := (.node gPool3p18_pool18Part0272
    gPool3p18_pool18Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0277 : BasePool := (.leaf ⟨((-1105, 6970, -2210), (-4250,
    -2431, -5542), (-5950, 442, 4369)), 4, 6, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0278 : BasePool := (.leaf ⟨((-6645, 3240, 180), (1080,
    2595,
    -6840), (-3060, -6120, -2805)), 0, 0, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0279 : BasePool := (.node gPool3p18_pool18Part0277
    gPool3p18_pool18Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0280 : BasePool := (.leaf ⟨((-1485, 3780, -6180), (-4620,
    4365, 3780), (5580, 4620, 1485)), 0, 0, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0281 : BasePool := (.leaf ⟨((-1245, 2520, -6840), (-6840,
    1995, 1980), (2520, 6660, 1995)), 0, 0, 13, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0282 : BasePool := (.node gPool3p18_pool18Part0280
    gPool3p18_pool18Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0283 : BasePool := (.node gPool3p18_pool18Part0279
    gPool3p18_pool18Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0284 : BasePool := (.node gPool3p18_pool18Part0276
    gPool3p18_pool18Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0285 : BasePool := (.node gPool3p18_pool18Part0269
    gPool3p18_pool18Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0286 : BasePool := (.leaf ⟨((-1025, -3850, -6230),
    (-4270,
    5425, -2650), (5950, 3230,
    -2975)), 3, 0, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0287 : BasePool := (.leaf ⟨((5355, 1428, -4896), (-4620,
    4365, -3780), (2160, 5796, 4053)),
    0, 5, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0288 : BasePool := (.node gPool3p18_pool18Part0286
    gPool3p18_pool18Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0289 : BasePool := (.leaf ⟨((-3915, -2088, -5916),
    (-1080,
    -6645, 3060), (-6180, 2484,
    3213)), 0, 6, 1, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0290 : BasePool := (.leaf ⟨((-1245, 3960, -6120), (-6120,
    2805, 3060), (3960, 5580, 2805)),
    0, 0, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0291 : BasePool := (.node gPool3p18_pool18Part0289
    gPool3p18_pool18Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0292 : BasePool := (.node gPool3p18_pool18Part0288
    gPool3p18_pool18Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0293 : BasePool := (.leaf ⟨((7245, 780, 1260), (-540,
    7245,
    -1380), (-1380, 1260,
    7155)), 0, 0, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0294 : BasePool := (.leaf ⟨((6525, 2520, 2400), (-3480,
    4725, 4500), (0, -5100, 5355)), 0,
    0, 10, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0295 : BasePool := (.node gPool3p18_pool18Part0293
    gPool3p18_pool18Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0296 : BasePool := (.leaf ⟨((765, -6120, 4080), (3480,
    3915,
    5220), (-6480, 1380, 3285)), 0,
    0, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0297 : BasePool := (.leaf ⟨((1615, -7106, 1258), (1870,
    -833, -7106), (6970, 1870, 1615)), 1, 6, 0,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0298 : BasePool := (.node gPool3p18_pool18Part0296
    gPool3p18_pool18Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0299 : BasePool := (.node gPool3p18_pool18Part0295
    gPool3p18_pool18Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0300 : BasePool := (.node gPool3p18_pool18Part0292
    gPool3p18_pool18Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0301 : BasePool := (.leaf ⟨((-7105, -1270, 1610), (2030,
    -3535, 6170), (-290, 6370,
    3745)), 1, 0, 7, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0302 : BasePool := (.leaf ⟨((3185, -6670, 230), (230,
    -145,
    -7390), (6670, 3190, 145)), 1,
    0, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0303 : BasePool := (.node gPool3p18_pool18Part0301
    gPool3p18_pool18Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0304 : BasePool := (.leaf ⟨((-7105, 2030, 290), (1670,
    6335,
    -3430), (-1190, -3230, -6545)),
    1, 0, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0305 : BasePool := (.leaf ⟨((4495, 2590, 5270), (3190,
    4495,
    -4930), (-4930, 5270, 1615)), 2, 0,
    1, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0306 : BasePool := (.node gPool3p18_pool18Part0304
    gPool3p18_pool18Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0307 : BasePool := (.node gPool3p18_pool18Part0303
    gPool3p18_pool18Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0308 : BasePool := (.leaf ⟨((-4145, 2410, 5630), (-5410,
    1745, -4730), (-2870, -6770,
    785)), 2, 0, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0309 : BasePool := (.leaf ⟨((-6815, 2030, -2030), (70,
    5345,
    5110), (2870, 4690, -4945)), 3,
    0, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0310 : BasePool := (.node gPool3p18_pool18Part0308
    gPool3p18_pool18Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0311 : BasePool := (.leaf ⟨((-5185, -5270, 170), (-3970,
    3745, -4990), (3470, -3590, -5455)),
    3, 0, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0312 : BasePool := (.leaf ⟨((-765, 4080, -6120), (6672,
    -2205, -2304), (-3096, -5760, -3453)), 0,
    2, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0313 : BasePool := (.node gPool3p18_pool18Part0311
    gPool3p18_pool18Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0314 : BasePool := (.node gPool3p18_pool18Part0310
    gPool3p18_pool18Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0315 : BasePool := (.node gPool3p18_pool18Part0307
    gPool3p18_pool18Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0316 : BasePool := (.node gPool3p18_pool18Part0300
    gPool3p18_pool18Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0317 : BasePool := (.node gPool3p18_pool18Part0285
    gPool3p18_pool18Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0318 : BasePool := (.leaf ⟨((51, 3060, -6732), (7380,
    405,
    240), (468, -6720, -3051)), 0, 2, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0319 : BasePool := (.leaf ⟨((405, -240, 7380), (-6720,
    3051,
    468),
    (-3060, -6732, -51)), 0, 5, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0320 : BasePool := (.node gPool3p18_pool18Part0318
    gPool3p18_pool18Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0321 : BasePool := (.leaf ⟨((2325, -6048, -3564), (6480,
    405, 3540),
    (-2700, -4236, 5427)), 0, 5, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0322 : BasePool := (.leaf ⟨((-1485, 1692, -7044), (3780,
    6315, 720), (6180,
    -3456, -2133)), 0, 5, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0323 : BasePool := (.node gPool3p18_pool18Part0321
    gPool3p18_pool18Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0324 : BasePool := (.node gPool3p18_pool18Part0320
    gPool3p18_pool18Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0325 : BasePool := (.leaf ⟨((5345, -3934, -3262), (4130,
    545,
    6110), (-3010, -6238, 2591)), 1, 5, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0326 : BasePool := (.leaf ⟨((-4655, -3674, -4418),
    (-3430,
    -2785,
    5930), (-4610, 5782, 49)), 1, 6, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0327 : BasePool := (.node gPool3p18_pool18Part0325
    gPool3p18_pool18Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0328 : BasePool := (.leaf ⟨((2689, -6830, -898), (6802,
    2785,
    -814), (1090, -530, 7295)), 2, 2, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0329 : BasePool := (.leaf ⟨((-6895, 1910, 1870), (-2650,
    -4207,
    -5474), (-350, -5774, 4607)), 2, 6, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0330 : BasePool := (.node gPool3p18_pool18Part0328
    gPool3p18_pool18Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0331 : BasePool := (.node gPool3p18_pool18Part0327
    gPool3p18_pool18Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0332 : BasePool := (.node gPool3p18_pool18Part0324
    gPool3p18_pool18Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0333 : BasePool := (.leaf ⟨((145, 3190,
    -6670), (6250, -3617, -1594), (-3950, -5606, -2767)), 2, 6, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0334 : BasePool := (.leaf ⟨((-5423, 986,
    4930), (2486, -5777, 3890), (4370, 4510, 3905)), 3, 1, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0335 : BasePool := (.node gPool3p18_pool18Part0333
    gPool3p18_pool18Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0336 : BasePool := (.leaf ⟨((-2927, 4814,
    -4790), (5714, -1073, -4570), (-3670, -5510, -3295)), 3, 1, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0337 : BasePool := (.leaf ⟨((-3695, 5990,
    -2270), (5878, 2129, -3950), (-2546, -3778, -5825)), 3, 1, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0338 : BasePool := (.node gPool3p18_pool18Part0336
    gPool3p18_pool18Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0339 : BasePool := (.node gPool3p18_pool18Part0335
    gPool3p18_pool18Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0340 : BasePool := (.leaf ⟨((-6815, -70, -2870), (2842,
    881,
    -6770), (406, -7342, -785)), 3, 1, 13, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0341 : BasePool := (.leaf ⟨((769,
    6650, 3142), (7258, -175, -1406), (-1190, 3230, -6545)), 3, 2, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0342 : BasePool := (.node gPool3p18_pool18Part0340
    gPool3p18_pool18Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0343 : BasePool := (.leaf ⟨((1135,
    4730, -5570), (-7306, 625, -958), (-142, 5650, 4769)), 3, 2, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0344 : BasePool := (.leaf ⟨((4145, -6074,
    782), (4730, 3775, 4250), (-3890, -1882, 6001)), 3, 6, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0345 : BasePool := (.node gPool3p18_pool18Part0343
    gPool3p18_pool18Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0346 : BasePool := (.node gPool3p18_pool18Part0342
    gPool3p18_pool18Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0347 : BasePool := (.node gPool3p18_pool18Part0339
    gPool3p18_pool18Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0348 : BasePool := (.node gPool3p18_pool18Part0332
    gPool3p18_pool18Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0349 : BasePool := (.leaf ⟨((-2255, -6790, 1870), (4970,
    -143, 5474), (-4990, 2926, 4607)), 3, 6, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0350 : BasePool := (.leaf ⟨((4255, 6026, -518), (-5830,
    4255, 1610), (1610, -518, 7199)), 3, 6, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0351 : BasePool := (.node gPool3p18_pool18Part0349
    gPool3p18_pool18Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0352 : BasePool := (.leaf ⟨((4465, -5878, -446), (1930,
    929,
    7078), (-5570, -4390, 2095)), 3, 6, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0353 : BasePool := (.leaf ⟨((545,
    -2630, 6890), (2410, 6593, 2326), (-6970, 2074, 1343)), 3, 6, 8, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0354 : BasePool := (.node gPool3p18_pool18Part0352
    gPool3p18_pool18Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0355 : BasePool := (.node gPool3p18_pool18Part0351
    gPool3p18_pool18Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0356 : BasePool := (.leaf ⟨((-6305, 2378, 3046), (1210,
    -4321, 5878), (3670, 5510, 3295)), 3, 6, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0357 : BasePool := (.leaf ⟨((5185,
    -4318, 3026), (3470, -401, -6518), (3970, 5990, 1745)), 4, 5, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0358 : BasePool := (.node gPool3p18_pool18Part0356
    gPool3p18_pool18Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0359 : BasePool := (.leaf ⟨((2465,
    6670, -2030), (4930, -145, 5510), (4930, -3190, -4495)), 4, 0, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0360 : BasePool := (.leaf ⟨((1131, 0,
    -7308), (0, 7395, 0), (7308, 0, 1131)), 0, 3, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0361 : BasePool := (.node gPool3p18_pool18Part0359
    gPool3p18_pool18Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0362 : BasePool := (.node gPool3p18_pool18Part0358
    gPool3p18_pool18Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0363 : BasePool := (.node gPool3p18_pool18Part0355
    gPool3p18_pool18Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0364 : BasePool := (.leaf ⟨((3915,
    -6264, 348), (3480, 1827, -6264), (5220, 3480, 3915)), 0, 5, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0365 : BasePool := (.leaf ⟨((-1105, 6970,
    -2210), (7310, 1105, -170), (170, -2210, -7055)), 4, 0, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0366 : BasePool := (.node gPool3p18_pool18Part0364
    gPool3p18_pool18Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0367 : BasePool := (.leaf ⟨((2975, 3230,
    5950), (-5270, -2975, 4250), (4250, -5950, 1105)), 2, 0, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0368 : BasePool := (.leaf ⟨((-2805, 6120, 3060),
    (-1224, 2805, -6732), (-6732, -3060, -51)), 0, 2, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0369 : BasePool := (.node gPool3p18_pool18Part0367
    gPool3p18_pool18Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0370 : BasePool := (.node gPool3p18_pool18Part0366
    gPool3p18_pool18Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0371 : BasePool := (.leaf ⟨((-6525,
    -3480, 0), (-2088, 3915, -5916), (2784, -5220, -4437)), 0, 3, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0372 : BasePool := (.leaf ⟨((-5355, -4500,
    -2400), (5100, -4725, -2520), (0, -3480, 6525)), 0, 0, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0373 : BasePool := (.node gPool3p18_pool18Part0371
    gPool3p18_pool18Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0374 : BasePool := (.leaf ⟨((1247, -3190,
    6554), (7250, -145, -1450), (754, 6670, 3103)), 1, 3, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0375 : BasePool := (.leaf ⟨((1615, -6970, -1870),
    (-1258, 1615, -7106), (7106, 1870, -833)), 4, 3, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0376 : BasePool := (.node gPool3p18_pool18Part0374
    gPool3p18_pool18Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0377 : BasePool := (.node gPool3p18_pool18Part0373
    gPool3p18_pool18Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0378 : BasePool := (.node gPool3p18_pool18Part0370
    gPool3p18_pool18Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0379 : BasePool := (.node gPool3p18_pool18Part0363
    gPool3p18_pool18Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0380 : BasePool := (.node gPool3p18_pool18Part0348
    gPool3p18_pool18Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0381 : BasePool := (.node gPool3p18_pool18Part0317
    gPool3p18_pool18Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0382 : BasePool := (.leaf ⟨((-6001, -4250, -782), (-170,
    -1105, 7310), (-4318, 5950, 799)), 4, 3,
    0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0383 : BasePool := (.leaf ⟨((-2465, -2030, -6670), (6902,
    -1711, -2030), (-986, -6902, 2465)), 2, 4, 17,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0384 : BasePool := (.node gPool3p18_pool18Part0382
    gPool3p18_pool18Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0385 : BasePool := (.leaf ⟨((-435, -5220, -5220), (7380,
    -435, -180), (-180, -5220, 5235)), 0, 0, 5,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0386 : BasePool := (.leaf ⟨((5355, 4620, 2160), (-3060,
    405,
    6720), (4080, -5760, 2205)), 0, 0, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0387 : BasePool := (.node gPool3p18_pool18Part0385
    gPool3p18_pool18Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0388 : BasePool := (.node gPool3p18_pool18Part0384
    gPool3p18_pool18Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0389 : BasePool := (.leaf ⟨((1343, -2074, -6970), (-1190,
    -7055, 1870), (-7174, 782, -1615)), 1, 4,
    0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0390 : BasePool := (.leaf ⟨((833, 7106, -1870), (1870,
    1615,
    6970), (7106, -1258, -1615)), 1, 4, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0391 : BasePool := (.node gPool3p18_pool18Part0389
    gPool3p18_pool18Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0392 : BasePool := (.leaf ⟨((2975, -4250, -5270), (-6154,
    -4097, -170), (-2822, 4454, -5185)), 4, 1, 0,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0393 : BasePool := (.leaf ⟨((-4607, 5474, -1870), (-4930,
    -2465, 4930), (3026, 4318, 5185)), 4, 1, 0,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0394 : BasePool := (.node gPool3p18_pool18Part0392
    gPool3p18_pool18Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0395 : BasePool := (.node gPool3p18_pool18Part0391
    gPool3p18_pool18Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0396 : BasePool := (.node gPool3p18_pool18Part0388
    gPool3p18_pool18Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0397 : BasePool := (.leaf ⟨((-7055, -170, -2210), (2210,
    -1105, -6970), (-170,
    -7310, 1105)), 1, 0, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0398 : BasePool := (.leaf ⟨((-5355, 2400, -4500), (0,
    -6525,
    -3480), (-5100, -2520,
    4725)), 0, 0, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0399 : BasePool := (.node gPool3p18_pool18Part0397
    gPool3p18_pool18Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0400 : BasePool := (.leaf ⟨((-765, 7320, -720), (-6120,
    -1035, -4020), (-4080, 180,
    6165)), 0, 0, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0401 : BasePool := (.leaf ⟨((3281, -1870, -6358), (-1870,
    6545, -2890), (6358, 2890,
    2431)), 1, 3, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0402 : BasePool := (.node gPool3p18_pool18Part0400
    gPool3p18_pool18Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0403 : BasePool := (.node gPool3p18_pool18Part0399
    gPool3p18_pool18Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0404 : BasePool := (.leaf ⟨((-2975, -5270, 4250), (-6698,
    1615, -2686),
    (986, -4930, -5423)), 2, 3, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0405 : BasePool := (.leaf ⟨((2465, -6970, -170), (-6902,
    -2465, 986), (-986,
    -170, -7327)), 2, 3, 0, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0406 : BasePool := (.node gPool3p18_pool18Part0404
    gPool3p18_pool18Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0407 : BasePool := (.leaf ⟨((-2465, 4930, 4930), (5678,
    -1615, 4454), (4046,
    5270, -3247)), 1, 2, 0, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0408 : BasePool := (.leaf ⟨((-4097, -170, -6154), (-4454,
    5185, 2822), (4250, 5270,
    -2975)), 2, 3, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0409 : BasePool := (.node gPool3p18_pool18Part0407
    gPool3p18_pool18Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0410 : BasePool := (.node gPool3p18_pool18Part0406
    gPool3p18_pool18Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0411 : BasePool := (.node gPool3p18_pool18Part0403
    gPool3p18_pool18Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0412 : BasePool := (.node gPool3p18_pool18Part0396
    gPool3p18_pool18Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0413 : BasePool := (.leaf ⟨((1055, -2470, -6890), (4030,
    -5615, 2630), (-6110, -4130, 545)), 2, 0, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0414 : BasePool := (.leaf ⟨((3745, -1610, 6170), (290,
    -7105,
    -2030), (6370, 1270, -3535)), 2, 0, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0415 : BasePool := (.node gPool3p18_pool18Part0413
    gPool3p18_pool18Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0416 : BasePool := (.leaf ⟨((-785, -5630, 4730), (-2870,
    -4145, -5410), (6770, -2410, -1745)), 2, 0, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0417 : BasePool := (.leaf ⟨((3723, 6120, 1836), (-6120,
    2805, 3060), (1836, -3060, 6477)), 0, 3, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0418 : BasePool := (.node gPool3p18_pool18Part0416
    gPool3p18_pool18Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0419 : BasePool := (.node gPool3p18_pool18Part0415
    gPool3p18_pool18Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0420 : BasePool := (.leaf ⟨((5355, 2160, 4620),
    (-4080, -2205, 5760), (3060, -6720, -405)), 0, 0, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0421 : BasePool := (.leaf ⟨((2975, 5270, 4250), (2822,
    -5185, 4454), (6154, -170, -4097)), 1, 3, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0422 : BasePool := (.node gPool3p18_pool18Part0420
    gPool3p18_pool18Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0423 : BasePool := (.leaf ⟨((7055, -1870, 1190),
    (-2210, -6239, 3298), (170, -3502, -6511)), 1, 5, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0424 : BasePool := (.leaf ⟨((-2255, 6790, 1870),
    (-1010, -2255, 6970), (6970, 1870, 1615)), 1, 0, 4, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0425 : BasePool := (.node gPool3p18_pool18Part0423
    gPool3p18_pool18Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0426 : BasePool := (.node gPool3p18_pool18Part0422
    gPool3p18_pool18Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0427 : BasePool := (.node gPool3p18_pool18Part0419
    gPool3p18_pool18Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0428 : BasePool := (.leaf ⟨((-1105, -6370, 3590), (6970,
    -2015, -1430), (2210, 3170, 6305)), 1, 0, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0429 : BasePool := (.leaf ⟨((-1855, 350, 7150), (2650,
    6895,
    350), (-6650, 2650, -1855)), 2, 0, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0430 : BasePool := (.node gPool3p18_pool18Part0428
    gPool3p18_pool18Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0431 : BasePool := (.leaf ⟨((-895, 670, 7310), (-5270,
    -5185, -170), (5110, -5230, 1105)), 3, 0, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0432 : BasePool := (.leaf ⟨((385,
    470, -7370), (3170, 6655, 590), (6670, -3190, 145)), 3, 0, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0433 : BasePool := (.node gPool3p18_pool18Part0431
    gPool3p18_pool18Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0434 : BasePool := (.node gPool3p18_pool18Part0430
    gPool3p18_pool18Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0435 : BasePool := (.leaf ⟨((-2465, -4930, 4930), (3130,
    -5455, -3890), (6230, 790, 3905)), 3, 0, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0436 : BasePool := (.leaf ⟨((-2975, 5270, 4250), (5650,
    -625, 4730), (3730, 5150, -3775)), 4, 0, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0437 : BasePool := (.node gPool3p18_pool18Part0435
    gPool3p18_pool18Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0438 : BasePool := (.leaf ⟨((-1245, -6120, -3960),
    (-7272,
    765, 1104), (-504, 4080, -6147)), 0, 2, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0439 : BasePool := (.leaf ⟨((-3837, -1584, -6120),
    (-5040,
    -3555, 4080), (-3816, 6288, 765)), 0, 4, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0440 : BasePool := (.node gPool3p18_pool18Part0438
    gPool3p18_pool18Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0441 : BasePool := (.node gPool3p18_pool18Part0437
    gPool3p18_pool18Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0442 : BasePool := (.node gPool3p18_pool18Part0434
    gPool3p18_pool18Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0443 : BasePool := (.node gPool3p18_pool18Part0427
    gPool3p18_pool18Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0444 : BasePool := (.node gPool3p18_pool18Part0412
    gPool3p18_pool18Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0445 : BasePool := (.leaf ⟨((-5661, -4752, -240), (2448,
    -2589, -6480), (4080, -5040,
    3555)), 0, 4, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0446 : BasePool := (.leaf ⟨((51, -468, -7380), (6732,
    -3051,
    240), (-3060, -6720, 405)),
    0, 4, 18, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0447 : BasePool := (.node gPool3p18_pool18Part0445
    gPool3p18_pool18Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0448 : BasePool := (.leaf ⟨((1245, 6984, 2088), (6840,
    -387,
    -2784), (-2520, 2400,
    -6525)), 0, 6, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0449 : BasePool := (.leaf ⟨((4725, 2520, 5100), (-3480,
    6525, 0), (-4500, -2400, 5355)), 0,
    0, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0450 : BasePool := (.node gPool3p18_pool18Part0448
    gPool3p18_pool18Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0451 : BasePool := (.node gPool3p18_pool18Part0447
    gPool3p18_pool18Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0452 : BasePool := (.leaf ⟨((-6545, -3434, -238), (-1190,
    2737, -6766), (3230, -5950,
    -2975)), 2, 6, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0453 : BasePool := (.leaf ⟨((1265, -6070, -4030), (-4370,
    -3905, 4510), (-5830, 1610,
    -4255)), 1, 0, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0454 : BasePool := (.node gPool3p18_pool18Part0452
    gPool3p18_pool18Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0455 : BasePool := (.leaf ⟨((-545, -2630, -6890), (4130,
    5615, -2470), (6110,
    -4030, 1055)), 1, 0, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0456 : BasePool := (.leaf ⟨((-2465, 4930, 4930), (6230,
    3905, -790), (-3130, 3890,
    -5455)), 1, 0, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0457 : BasePool := (.node gPool3p18_pool18Part0455
    gPool3p18_pool18Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0458 : BasePool := (.node gPool3p18_pool18Part0454
    gPool3p18_pool18Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0459 : BasePool := (.node gPool3p18_pool18Part0451
    gPool3p18_pool18Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0460 : BasePool := (.leaf ⟨((-4705, -1870, -5390), (4730,
    -5185,
    -2330), (-3190, -4930, 4495)), 2, 0, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0461 : BasePool := (.leaf ⟨((5615, 4130, 2470), (-2630,
    -545, 6890),
    (4030, -6110, 1055)), 2, 0, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0462 : BasePool := (.node gPool3p18_pool18Part0460
    gPool3p18_pool18Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0463 : BasePool := (.leaf ⟨((5185, 4570, 2630), (1870,
    1855,
    -6910),
    (-4930, 5510, 145)), 2, 0, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0464 : BasePool := (.leaf ⟨((6335, 3430, 1670), (3230,
    -6545, 1190), (2030,
    -290, -7105)), 3, 0, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0465 : BasePool := (.node gPool3p18_pool18Part0463
    gPool3p18_pool18Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0466 : BasePool := (.node gPool3p18_pool18Part0462
    gPool3p18_pool18Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0467 : BasePool := (.leaf ⟨((-3425, 230, 6550), (3950,
    -5825, 2270),
    (5230, 4550, 2575)), 3, 0, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0468 : BasePool := (.leaf ⟨((-2465, 2030, 6670), (6970,
    545,
    2410), (170,
    7090, -2095)), 3, 0, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0469 : BasePool := (.node gPool3p18_pool18Part0467
    gPool3p18_pool18Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0470 : BasePool := (.leaf ⟨((1855, -2650, 6650), (350,
    6895,
    2650), (-7150,
    -350, 1855)), 4, 0, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0471 : BasePool := (.leaf ⟨((-5661, 240, 4752), (-4080,
    3555, -5040), (-2448, -6480,
    -2589)), 0, 2, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0472 : BasePool := (.node gPool3p18_pool18Part0470
    gPool3p18_pool18Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0473 : BasePool := (.node gPool3p18_pool18Part0469
    gPool3p18_pool18Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0474 : BasePool := (.node gPool3p18_pool18Part0466
    gPool3p18_pool18Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0475 : BasePool := (.node gPool3p18_pool18Part0459
    gPool3p18_pool18Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0476 : BasePool := (.leaf ⟨((-3789, -180, -6348), (2700,
    6645, -1800), (5748, -3240, -3339)), 0, 3, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0477 : BasePool := (.leaf ⟨((7293, 0, -1224), (-576,
    -6525,
    -3432), (-1080, 3480, -6435)), 0, 3, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0478 : BasePool := (.node gPool3p18_pool18Part0476
    gPool3p18_pool18Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0479 : BasePool := (.leaf ⟨((3573, 2520, -5964), (4536,
    -5835, 252), (-4620, -3780, -4365)), 0, 3, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0480 : BasePool := (.leaf ⟨((693, 6840, -2724), (-1224,
    2805,
    6732), (7260, -180, 1395)), 0, 3, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0481 : BasePool := (.node gPool3p18_pool18Part0479
    gPool3p18_pool18Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0482 : BasePool := (.node gPool3p18_pool18Part0478
    gPool3p18_pool18Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0483 : BasePool := (.leaf ⟨((3213, 3780, -5484),
    (4284, -5835, -1512), (-5100, -2520, -4725)), 0, 3, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0484 : BasePool := (.leaf ⟨((-4779, -5328, -1860),
    (5472, -4971, 180), (-1380, -1260, 7155)), 0, 4, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0485 : BasePool := (.node gPool3p18_pool18Part0483
    gPool3p18_pool18Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0486 : BasePool := (.leaf ⟨((1035, 7320, 180),
    (-456, -117, 7380), (7308, -1044, 435)), 0, 4, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0487 : BasePool := (.leaf ⟨((-3915, -1080, -6180),
    (-6264,
    1077, 3780), (348, 7236, -1485)), 0, 4, 5, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0488 : BasePool := (.node gPool3p18_pool18Part0486
    gPool3p18_pool18Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0489 : BasePool := (.node gPool3p18_pool18Part0485
    gPool3p18_pool18Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0490 : BasePool := (.node gPool3p18_pool18Part0482
    gPool3p18_pool18Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0491 : BasePool := (.leaf ⟨((-3915, 5220,
    3480), (5724, 1293, 4500), (2568, 5076, -4725)), 0, 4, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0492 : BasePool := (.leaf ⟨((-765, -6480, 3480),
    (-7344, 867, 0), (-408, -3456, -6525)), 0, 4, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0493 : BasePool := (.node gPool3p18_pool18Part0491
    gPool3p18_pool18Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0494 : BasePool := (.leaf ⟨((-405, -6048, 4236),
    (6480, -2325, -2700), (3540, 3564, 5427)), 0, 5, 15, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0495 : BasePool := (.leaf ⟨((405, -7152, 1836), (6720,
    -405, -3060), (3060, 1836, 6477)), 0, 6, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0496 : BasePool := (.node gPool3p18_pool18Part0494
    gPool3p18_pool18Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0497 : BasePool := (.node gPool3p18_pool18Part0493
    gPool3p18_pool18Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0498 : BasePool := (.leaf ⟨((405, -240, -7380),
    (-6720, 3051, -468), (3060, 6732, -51)), 0, 6, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0499 : BasePool := (.leaf ⟨((5355, 0, 5100), (-5040,
    1131,
    5292), (-780, -7308, 819)), 0, 6, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0500 : BasePool := (.node gPool3p18_pool18Part0498
    gPool3p18_pool18Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0501 : BasePool := (.leaf ⟨((2805, 6732, 1224), (5580,
    -1485,
    -4620), (-3960, 2676, -5643)), 0, 6, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0502 : BasePool := (.leaf ⟨((1995, -6660, -2520), (-1980,
    1995,
    -6840), (6840, 2520, -1245)), 0, 0, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0503 : BasePool := (.node gPool3p18_pool18Part0501
    gPool3p18_pool18Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0504 : BasePool := (.node gPool3p18_pool18Part0500
    gPool3p18_pool18Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0505 : BasePool := (.node gPool3p18_pool18Part0497
    gPool3p18_pool18Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0506 : BasePool := (.node gPool3p18_pool18Part0490
    gPool3p18_pool18Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0507 : BasePool := (.node gPool3p18_pool18Part0475
    gPool3p18_pool18Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0508 : BasePool := (.node gPool3p18_pool18Part0444
    gPool3p18_pool18Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0509 : BasePool := (.node gPool3p18_pool18Part0381
    gPool3p18_pool18Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18Part0510 : BasePool := (.node gPool3p18_pool18Part0254
    gPool3p18_pool18Part0509)

/-- Generated certificate root. -/
noncomputable def pool18 : BasePool := gPool3p18_pool18Part0510

theorem pool18_ok : poolValid 17 29 dirs17 dirs29 pool18 = true := by
  decide +kernel

end Sun273568.Quad.Geo3
