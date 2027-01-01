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
noncomputable abbrev gPool3p18_pool18_part_0000 : BasePool := (.leaf ⟨((5537, 1666, 4610), (4334,
    -4913, -3430), (2290, 5270, -4655)), 3, 1, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0001 : BasePool := (.leaf ⟨((6127, -4114, -470), (-3886,
    -5423,
    -3190), (1430, 2890, -6655)), 3, 1, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0002 : BasePool := (.node gPool3p18_pool18_part_0000
    gPool3p18_pool18_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0003 : BasePool := (.leaf ⟨((3905, 790, 6230), (-6278,
    671,
    3850), (-154, -7322, 1025)), 3, 1, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0004 : BasePool := (.leaf ⟨((5887, 2066, 3970), (-4466,
    3137, 4990),
    (-290, -6370, 3745)), 3, 1, 5, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0005 : BasePool := (.node gPool3p18_pool18_part_0003
    gPool3p18_pool18_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0006 : BasePool := (.node gPool3p18_pool18_part_0002
    gPool3p18_pool18_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0007 : BasePool := (.leaf ⟨((7295, 1210, -70), (1142,
    -6719,
    2870), (406, -2842, -6815)), 3, 1, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0008 : BasePool := (.leaf ⟨((-959, 4838, -5510), (-6170,
    -3535,
    -2030), (-3962, 4334, 4495)), 3, 1, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0009 : BasePool := (.node gPool3p18_pool18_part_0007
    gPool3p18_pool18_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0010 : BasePool := (.leaf ⟨((5423, 4114, -2890), (3886,
    -6127, -1430), (-3190, -470, -6655)), 3, 1, 11, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0011 : BasePool := (.leaf ⟨((7183, -706, -1610), (-994,
    -7217, -1270), (-1450, 1450, -7105)), 3, 1, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0012 : BasePool := (.node gPool3p18_pool18_part_0010
    gPool3p18_pool18_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0013 : BasePool := (.node gPool3p18_pool18_part_0009
    gPool3p18_pool18_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0014 : BasePool := (.node gPool3p18_pool18_part_0006
    gPool3p18_pool18_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0015 : BasePool := (.leaf ⟨((5729,
    4522, 1190), (4550, -5825, 230), (1078, 554, -7295)), 3, 1, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0016 : BasePool := (.leaf ⟨((-6335, 2030,
    -3230), (3746, 4495, -4522), (722, -5510, -4879)), 3, 2, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0017 : BasePool := (.node gPool3p18_pool18_part_0015
    gPool3p18_pool18_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0018 : BasePool := (.leaf ⟨((5137, 950,
    -5234), (-4730, 4145, -3890), (2434, 6050, 3487)), 3, 2, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0019 : BasePool := (.leaf ⟨((-2575, -2270,
    -6550), (-1454, -6655, 2878), (-6778, 2290, 1871)), 3, 2, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0020 : BasePool := (.node gPool3p18_pool18_part_0018
    gPool3p18_pool18_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0021 : BasePool := (.node gPool3p18_pool18_part_0017
    gPool3p18_pool18_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0022 : BasePool := (.leaf ⟨((4031, -5510, -2842), (2842,
    4655, -4994), (5510, 1630, 4655)), 3, 2, 14, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0023 : BasePool := (.leaf ⟨((4063, -4270, -4466), (-5950,
    -4145, -1450), (-1666, 4390, -5713)), 3, 2, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0024 : BasePool := (.node gPool3p18_pool18_part_0022
    gPool3p18_pool18_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0025 : BasePool := (.leaf ⟨((3695, 4090, -4930), (-502,
    -5489, -4930), (-6386, 2798, -2465)), 3, 4, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0026 : BasePool := (.leaf ⟨((-7183, 1294, 1190), (1694,
    6433, 3230), (-470, 3410, -6545)), 3, 4, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0027 : BasePool := (.node gPool3p18_pool18_part_0025
    gPool3p18_pool18_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0028 : BasePool := (.node gPool3p18_pool18_part_0024
    gPool3p18_pool18_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0029 : BasePool := (.node gPool3p18_pool18_part_0021
    gPool3p18_pool18_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0030 : BasePool := (.node gPool3p18_pool18_part_0014
    gPool3p18_pool18_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0031 : BasePool := (.leaf ⟨((-6335, 3230, -2030), (722,
    4879, 5510), (3746, 4522, -4495)),
    3, 4, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0032 : BasePool := (.leaf ⟨((3151, -4318, 5110), (-6670,
    -2465, 2030), (518, -5474, -4945)), 3, 4,
    2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0033 : BasePool := (.node gPool3p18_pool18_part_0031
    gPool3p18_pool18_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0034 : BasePool := (.leaf ⟨((-3103, 754, -6670), (-3746,
    5903, 2410), (5570, 4390, -2095)), 3, 4,
    7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0035 : BasePool := (.leaf ⟨((1727, 5914, -4090), (86,
    -4223,
    -6070), (-7190, 1370, -1055)), 3, 4, 10,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0036 : BasePool := (.node gPool3p18_pool18_part_0034
    gPool3p18_pool18_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0037 : BasePool := (.node gPool3p18_pool18_part_0033
    gPool3p18_pool18_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0038 : BasePool := (.leaf ⟨((-4927, 4186, 3590), (-3514,
    1327, -6370), (-4250, -5950,
    1105)), 3, 4, 15, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0039 : BasePool := (.leaf ⟨((5215, -4798, -2114), (-370,
    -3311, 6602), (-5230, -4550,
    -2575)), 3, 5, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0040 : BasePool := (.node gPool3p18_pool18_part_0038
    gPool3p18_pool18_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0041 : BasePool := (.leaf ⟨((4495, 3746, 4522), (2030,
    -6335, 3230), (5510, -722,
    -4879)), 3, 6, 1, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0042 : BasePool := (.leaf ⟨((7105, -1450, 1450), (1270,
    7217, 994), (-1610, -706, 7183)),
    3, 6, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0043 : BasePool := (.node gPool3p18_pool18_part_0041
    gPool3p18_pool18_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0044 : BasePool := (.node gPool3p18_pool18_part_0040
    gPool3p18_pool18_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0045 : BasePool := (.node gPool3p18_pool18_part_0037
    gPool3p18_pool18_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0046 : BasePool := (.leaf ⟨((7055, 1462, -1666), (-1190,
    -2191, -6962),
    (-1870, 6910, -1855)), 3, 6, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0047 : BasePool := (.leaf ⟨((-527, 2414, -6970), (5986,
    4223, 1010), (4310,
    -5570, -2255)), 4, 1, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0048 : BasePool := (.node gPool3p18_pool18_part_0046
    gPool3p18_pool18_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0049 : BasePool := (.leaf ⟨((799, 782, 7310), (-6610,
    3295,
    370), (-3218,
    -6574, 1055)), 4, 1, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0050 : BasePool := (.leaf ⟨((-3905, 1610, -6070), (6202,
    2111, -3430), (986, -6902,
    -2465)), 4, 1, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0051 : BasePool := (.node gPool3p18_pool18_part_0049
    gPool3p18_pool18_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0052 : BasePool := (.node gPool3p18_pool18_part_0048
    gPool3p18_pool18_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0053 : BasePool := (.leaf ⟨((6545, -1190, -3230), (2918,
    5599, 3850),
    (1826, -4682, 5425)), 4, 1, 13, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0054 : BasePool := (.leaf ⟨((4097, 3046, 5350), (4454,
    -5903, -50), (4250,
    3250, -5105)), 4, 1, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0055 : BasePool := (.node gPool3p18_pool18_part_0053
    gPool3p18_pool18_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0056 : BasePool := (.leaf ⟨((6001, -2182, -3730), (4250,
    1825, 5770),
    (-782, -6826, 2735)), 4, 1, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0057 : BasePool := (.leaf ⟨((5903, -4454, -50), (-3046,
    -4097, 5350),
    (-3250, -4250, -5105)), 4, 4, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0058 : BasePool := (.node gPool3p18_pool18_part_0056
    gPool3p18_pool18_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0059 : BasePool := (.node gPool3p18_pool18_part_0055
    gPool3p18_pool18_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0060 : BasePool := (.node gPool3p18_pool18_part_0052
    gPool3p18_pool18_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0061 : BasePool := (.node gPool3p18_pool18_part_0045
    gPool3p18_pool18_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0062 : BasePool := (.node gPool3p18_pool18_part_0030
    gPool3p18_pool18_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0063 : BasePool := (.leaf ⟨((-2975,
    -5950, 3230), (4558, -4369, -3850), (5006, 442, 5425)), 4, 4, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0064 : BasePool := (.leaf ⟨((4879, -4522,
    3230), (-5510, -4495, 2030), (722, -3746, -6335)), 4, 4, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0065 : BasePool := (.node gPool3p18_pool18_part_0063
    gPool3p18_pool18_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0066 : BasePool := (.leaf ⟨((6385,
    -3730, -70), (2738, 4591, 5110), (-2534, -4438, 5345)), 4, 4, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0067 : BasePool := (.leaf ⟨((-5345, 3122,
    4046), (-4690, -671, -5678), (-2030, -6670, 2465)), 4, 5, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0068 : BasePool := (.node gPool3p18_pool18_part_0066
    gPool3p18_pool18_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0069 : BasePool := (.node gPool3p18_pool18_part_0065
    gPool3p18_pool18_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0070 : BasePool := (.leaf ⟨((5825, 2914, 3502), (-2270,
    6785, -1870), (-3950, 398, 6239)), 4, 5, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0071 : BasePool := (.leaf ⟨((-1745, 4730, -5410), (5990,
    4033, 1594), (3970, -4006, -4783)), 4, 5, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0072 : BasePool := (.node gPool3p18_pool18_part_0070
    gPool3p18_pool18_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0073 : BasePool := (.leaf ⟨((-1105, 4522, 5746), (7190,
    1729, 22), (-1330, 5590, -4655)), 4, 5, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0074 : BasePool := (.leaf ⟨((2975, 6562, 1666), (-50,
    1841,
    -7162), (-6770, 2870, 785)), 4, 5, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0075 : BasePool := (.node gPool3p18_pool18_part_0073
    gPool3p18_pool18_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0076 : BasePool := (.node gPool3p18_pool18_part_0072
    gPool3p18_pool18_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0077 : BasePool := (.node gPool3p18_pool18_part_0069
    gPool3p18_pool18_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0078 : BasePool := (.leaf ⟨((-1855, 3730, -6110), (-350,
    6257, 3926), (7150, 1274, -1393)), 4, 5, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0079 : BasePool := (.leaf ⟨((5185, -3298, -4114), (-670,
    5311, -5102), (5230, 3950, 3425)), 4, 5, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0080 : BasePool := (.node gPool3p18_pool18_part_0078
    gPool3p18_pool18_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0081 : BasePool := (.leaf ⟨((5215, 2114, -4798), (5230,
    -2575, 4550), (-370, -6602, -3311)), 4, 5, 15,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0082 : BasePool := (.leaf ⟨((5215, 686, 5198), (-370,
    -7265,
    1330), (5230, -1198, -5089)), 4, 5, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0083 : BasePool := (.node gPool3p18_pool18_part_0081
    gPool3p18_pool18_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0084 : BasePool := (.node gPool3p18_pool18_part_0080
    gPool3p18_pool18_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0085 : BasePool := (.leaf ⟨((7105, 986, -1798), (1270,
    2975,
    6650), (1610, -6698, 2689)), 4, 6, 2,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0086 : BasePool := (.leaf ⟨((5455, -790, -4930), (170,
    7327,
    -986), (4990, 614, 5423)), 4, 6, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0087 : BasePool := (.node gPool3p18_pool18_part_0085
    gPool3p18_pool18_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0088 : BasePool := (.leaf ⟨((5105, 4990, 1930), (-50,
    -2623,
    6914), (5350, -4786, -1777)), 4, 6, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0089 : BasePool := (.leaf ⟨((5185, -1462, 5066), (-2330,
    -7009, 362), (4730, -1850, -5375)), 4, 6, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0090 : BasePool := (.node gPool3p18_pool18_part_0088
    gPool3p18_pool18_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0091 : BasePool := (.node gPool3p18_pool18_part_0087
    gPool3p18_pool18_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0092 : BasePool := (.node gPool3p18_pool18_part_0084
    gPool3p18_pool18_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0093 : BasePool := (.node gPool3p18_pool18_part_0077
    gPool3p18_pool18_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0094 : BasePool := (.leaf ⟨((-5185, -974, 5182), (1870,
    -7135, 530), (4930, 1682, 5249)), 4,
    6, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0095 : BasePool := (.leaf ⟨((6525, -3480, 0), (-3480,
    -6525,
    0), (0, 0, -7395)), 0, 0, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0096 : BasePool := (.node gPool3p18_pool18_part_0094
    gPool3p18_pool18_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0097 : BasePool := (.leaf ⟨((2465, -6902, -986), (4930,
    2465, -4930), (4930, 986, 5423)), 4, 5, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0098 : BasePool := (.leaf ⟨((6525, 0, 3480), (0, -7395,
    0),
    (3480, 0, -6525)), 0, 0, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0099 : BasePool := (.node gPool3p18_pool18_part_0097
    gPool3p18_pool18_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0100 : BasePool := (.node gPool3p18_pool18_part_0096
    gPool3p18_pool18_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0101 : BasePool := (.leaf ⟨((145, -6670, 3190), (4930,
    2465,
    4930), (-5510, 2030, 4495)), 3, 0, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0102 : BasePool := (.leaf ⟨((3915,
    6264, 348), (-3480, 1827, 6264), (5220, -3480, 3915)), 0, 6, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0103 : BasePool := (.node gPool3p18_pool18_part_0101
    gPool3p18_pool18_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0104 : BasePool := (.leaf ⟨((3213,
    4284, 5100), (-5916, 4437, 0), (-3060, -4080, 5355)), 0, 1, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0105 : BasePool := (.leaf ⟨((3915, 5220,
    -3480), (-5916, 4437, 0), (2088, 2784, 6525)), 0, 1, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0106 : BasePool := (.node gPool3p18_pool18_part_0104
    gPool3p18_pool18_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0107 : BasePool := (.node gPool3p18_pool18_part_0103
    gPool3p18_pool18_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0108 : BasePool := (.node gPool3p18_pool18_part_0100
    gPool3p18_pool18_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0109 : BasePool := (.leaf ⟨((-2465, -6902, 986), (-2030,
    1711, 6902), (-6670, 2030, -2465)), 2, 6, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0110 : BasePool := (.leaf ⟨((-6579, -1428, -3060), (3060,
    -5355, -4080), (-1428, -4896, 5355)), 0, 4, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0111 : BasePool := (.node gPool3p18_pool18_part_0109
    gPool3p18_pool18_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0112 : BasePool := (.leaf ⟨((-145, 6554, 3422), (4930,
    -2465, 4930), (5510, 2378, -4321)), 1, 5, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0113 : BasePool := (.leaf ⟨((-6815, 406, -2842), (2030,
    -4495, -5510), (-2030, -5858, 4031)), 2, 5, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0114 : BasePool := (.node gPool3p18_pool18_part_0112
    gPool3p18_pool18_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0115 : BasePool := (.node gPool3p18_pool18_part_0111
    gPool3p18_pool18_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0116 : BasePool := (.leaf ⟨((6815, 2030, 2030), (-2030,
    7105, -290), (-2030, -290, 7105)), 1, 0, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0117 : BasePool := (.leaf ⟨((-765, -6120, -4080), (-408,
    4131, -6120), (7344, -408, -765)), 0, 1, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0118 : BasePool := (.node gPool3p18_pool18_part_0116
    gPool3p18_pool18_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0119 : BasePool := (.leaf ⟨((4321, 3422, -4930), (-5510,
    -145, -4930), (-2378, 6554, 2465)), 4, 4, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0120 : BasePool := (.leaf ⟨((2805, -6840, 180), (6120,
    2595,
    3240), (-3060, -1080, 6645)), 0, 0, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0121 : BasePool := (.node gPool3p18_pool18_part_0119
    gPool3p18_pool18_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0122 : BasePool := (.node gPool3p18_pool18_part_0118
    gPool3p18_pool18_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0123 : BasePool := (.node gPool3p18_pool18_part_0115
    gPool3p18_pool18_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0124 : BasePool := (.node gPool3p18_pool18_part_0108
    gPool3p18_pool18_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0125 : BasePool := (.node gPool3p18_pool18_part_0093
    gPool3p18_pool18_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0126 : BasePool := (.node gPool3p18_pool18_part_0062
    gPool3p18_pool18_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0127 : BasePool := (.leaf ⟨((-2465, 986, 6902), (170,
    7327,
    -986), (-6970,
    -170, -2465)), 4, 6, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0128 : BasePool := (.leaf ⟨((1265, 4030, -6070), (5830,
    -4255, -1610), (-4370, -4510,
    -3905)), 3, 0, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0129 : BasePool := (.node gPool3p18_pool18_part_0127
    gPool3p18_pool18_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0130 : BasePool := (.leaf ⟨((-145, -6670, -3190), (1450,
    3103, -6554), (7250, -754,
    1247)), 1, 6, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0131 : BasePool := (.leaf ⟨((-2205, 5760, -4080), (-6720,
    -405, 3060), (2160, 4620, 5355)),
    0, 0, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0132 : BasePool := (.node gPool3p18_pool18_part_0130
    gPool3p18_pool18_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0133 : BasePool := (.node gPool3p18_pool18_part_0129
    gPool3p18_pool18_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0134 : BasePool := (.leaf ⟨((1995, -1980, 6840), (-6660,
    1995, 2520), (-2520,
    -6840, -1245)), 0, 0, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0135 : BasePool := (.leaf ⟨((-4097, -6154, 170), (-4250,
    2975, 5270), (-4454, 2822,
    -5185)), 4, 4, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0136 : BasePool := (.node gPool3p18_pool18_part_0134
    gPool3p18_pool18_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0137 : BasePool := (.leaf ⟨((-2805, 3060, 6120), (-180,
    -6645, 3240), (6840, 1080,
    2595)), 0, 0, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0138 : BasePool := (.leaf ⟨((5185, -3298, 4114), (-1870,
    -6545, -2890), (4930, 986,
    -5423)), 3, 6, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0139 : BasePool := (.node gPool3p18_pool18_part_0137
    gPool3p18_pool18_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0140 : BasePool := (.node gPool3p18_pool18_part_0136
    gPool3p18_pool18_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0141 : BasePool := (.node gPool3p18_pool18_part_0133
    gPool3p18_pool18_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0142 : BasePool := (.leaf ⟨((-5185, -1870, -4930),
    (-4570,
    -1855,
    5510), (-2630, 6910, 145)), 1, 0, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0143 : BasePool := (.leaf ⟨((-3695, -1490, -6230),
    (-5990,
    -1745, 3970),
    (-2270, 7030, -335)), 1, 0, 14, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0144 : BasePool := (.node gPool3p18_pool18_part_0142
    gPool3p18_pool18_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0145 : BasePool := (.leaf ⟨((-4145, 5410, -2870), (2410,
    -1745,
    -6770), (-5630, -4730, -785)), 1, 0, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0146 : BasePool := (.leaf ⟨((-1825, 5770, 4250), (2350,
    4625,
    -5270), (-6770, 50, -2975)), 3, 0, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0147 : BasePool := (.node gPool3p18_pool18_part_0145
    gPool3p18_pool18_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0148 : BasePool := (.node gPool3p18_pool18_part_0144
    gPool3p18_pool18_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0149 : BasePool := (.leaf ⟨((7105, -1450, 1450), (-50,
    5105, 5350), (-2050, -5150, 4895)), 3, 0, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0150 : BasePool := (.leaf ⟨((-6545, 290, -3430), (1190,
    7105,
    -1670), (3230, -2030, -6335)), 4, 0, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0151 : BasePool := (.node gPool3p18_pool18_part_0149
    gPool3p18_pool18_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0152 : BasePool := (.leaf ⟨((3555, -5040, -4080), (6480,
    2589, 2448), (-240, -4752, 5661)), 0, 6, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0153 : BasePool := (.leaf ⟨((1395, -5700, -4500), (1860,
    -4149,
    5832), (-7020, -2232, 651)), 0, 6, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0154 : BasePool := (.node gPool3p18_pool18_part_0152
    gPool3p18_pool18_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0155 : BasePool := (.node gPool3p18_pool18_part_0151
    gPool3p18_pool18_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0156 : BasePool := (.node gPool3p18_pool18_part_0148
    gPool3p18_pool18_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0157 : BasePool := (.node gPool3p18_pool18_part_0141
    gPool3p18_pool18_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0158 : BasePool := (.leaf ⟨((765,
    -6672, 3096), (-4080, 2205, 5760), (-6120, -2304, -3453)), 0, 6, 18, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0159 : BasePool := (.leaf ⟨((2465,
    -4930, 4930), (170, -5185, -5270), (6970, 1870, -1615)), 2, 0, 0, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0160 : BasePool := (.node gPool3p18_pool18_part_0158
    gPool3p18_pool18_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0161 : BasePool := (.leaf ⟨((-1035, 180, 7320), (4020,
    -6165, 720), (6120, 4080, 765)), 0, 0, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0162 : BasePool := (.leaf ⟨((2205,
    2160, 6720), (-4080, -5355, 3060), (5760, -4620, -405)), 0, 0, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0163 : BasePool := (.node gPool3p18_pool18_part_0161
    gPool3p18_pool18_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0164 : BasePool := (.node gPool3p18_pool18_part_0160
    gPool3p18_pool18_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0165 : BasePool := (.leaf ⟨((-405, 3540, 6480), (7380,
    405,
    240), (-240, 6480, -3555)), 0, 0, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0166 : BasePool := (.leaf ⟨((1105,
    -2414, 6902), (7310, 527, -986), (-170, 6970, 2465)), 2, 6, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0167 : BasePool := (.node gPool3p18_pool18_part_0165
    gPool3p18_pool18_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0168 : BasePool := (.leaf ⟨((5185,
    3026, 4318), (-1870, -4607, 5474), (4930, -4930, -2465)), 3, 5, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0169 : BasePool := (.leaf ⟨((2975, 1666,
    -6562), (5950, -4063, 1666), (-3230, -5950, -2975)), 3, 5, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0170 : BasePool := (.node gPool3p18_pool18_part_0168
    gPool3p18_pool18_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0171 : BasePool := (.node gPool3p18_pool18_part_0167
    gPool3p18_pool18_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0172 : BasePool := (.node gPool3p18_pool18_part_0164
    gPool3p18_pool18_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0173 : BasePool := (.leaf ⟨((-4415, -5630, 1870), (-5930,
    4255, -1190), (-170, -2210, -7055)), 1, 0, 1, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0174 : BasePool := (.leaf ⟨((4415, 170, 5930), (-1870,
    7055,
    1190), (-5630, -2210, 4255)), 1, 0, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0175 : BasePool := (.node gPool3p18_pool18_part_0173
    gPool3p18_pool18_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0176 : BasePool := (.leaf ⟨((-4655, -5270, 2290), (1630,
    1615, 7030), (-5510, 4930, 145)), 1, 0, 3, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0177 : BasePool := (.leaf ⟨((1055, -2470, 6890), (4030,
    -5615, -2630), (6110, 4130, 545)), 1, 0, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0178 : BasePool := (.node gPool3p18_pool18_part_0176
    gPool3p18_pool18_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0179 : BasePool := (.node gPool3p18_pool18_part_0175
    gPool3p18_pool18_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0180 : BasePool := (.leaf ⟨((-145, -2290, -7030), (-5510,
    -4655, 1630), (-4930, 5270, -1615)), 1, 0, 15, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0181 : BasePool := (.leaf ⟨((5185, 4570, -2630), (1870,
    1855, 6910), (4930, -5510, 145)), 1, 0, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0182 : BasePool := (.node gPool3p18_pool18_part_0180
    gPool3p18_pool18_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0183 : BasePool := (.leaf ⟨((5105, 4250, 3250), (-3250,
    -1105, 6550), (4250, -5950, 1105)), 2, 0, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0184 : BasePool := (.leaf ⟨((4495, -5270, -2590), (4930,
    1615, 5270), (-3190, -4930, 4495)), 2, 0, 3, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0185 : BasePool := (.node gPool3p18_pool18_part_0183
    gPool3p18_pool18_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0186 : BasePool := (.node gPool3p18_pool18_part_0182
    gPool3p18_pool18_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0187 : BasePool := (.node gPool3p18_pool18_part_0179
    gPool3p18_pool18_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0188 : BasePool := (.node gPool3p18_pool18_part_0172
    gPool3p18_pool18_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0189 : BasePool := (.node gPool3p18_pool18_part_0157
    gPool3p18_pool18_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0190 : BasePool := (.leaf ⟨((3295, -5510, -3670), (1090,
    4495, -5770), (6530, 2030,
    2815)), 2, 0, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0191 : BasePool := (.leaf ⟨((-335, 3970, 6230), (-7030,
    1745, -1490), (-2270, -5990, 3695)),
    2, 0, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0192 : BasePool := (.node gPool3p18_pool18_part_0190
    gPool3p18_pool18_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0193 : BasePool := (.leaf ⟨((-145, -7030, 2290), (-4930,
    -1615, -5270), (5510, -1630,
    -4655)), 2, 0, 11, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0194 : BasePool := (.leaf ⟨((-2255, -6790, 1870), (1010,
    -2255, -6970), (6970, -1870,
    1615)), 3, 0, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0195 : BasePool := (.node gPool3p18_pool18_part_0193
    gPool3p18_pool18_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0196 : BasePool := (.node gPool3p18_pool18_part_0192
    gPool3p18_pool18_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0197 : BasePool := (.leaf ⟨((-6145, 1150, 3950), (-3850,
    895, -6250),
    (-1450, -7250, -145)), 3, 0, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0198 : BasePool := (.leaf ⟨((-6145, 1450, -3850), (3950,
    145, -6250),
    (-1150, -7250, -895)), 3, 0, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0199 : BasePool := (.node gPool3p18_pool18_part_0197
    gPool3p18_pool18_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0200 : BasePool := (.leaf ⟨((-4145, -5410, -2870),
    (-2410,
    -1745,
    6770), (-5630, 4730, -785)), 3, 0, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0201 : BasePool := (.leaf ⟨((3185, 6670, 230), (-230,
    -145,
    7390),
    (6670, -3190, 145)), 3, 0, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0202 : BasePool := (.node gPool3p18_pool18_part_0200
    gPool3p18_pool18_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0203 : BasePool := (.node gPool3p18_pool18_part_0199
    gPool3p18_pool18_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0204 : BasePool := (.node gPool3p18_pool18_part_0196
    gPool3p18_pool18_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0205 : BasePool := (.leaf ⟨((1745, 5410, -4730),
    (-2410, -4145, -5630), (-6770, 2870, 785)), 4, 0, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0206 : BasePool := (.leaf ⟨((-385, 6670, -3170),
    (-7370, -145, 590), (470, 3190, 6655)), 4, 0, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0207 : BasePool := (.node gPool3p18_pool18_part_0205
    gPool3p18_pool18_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0208 : BasePool := (.leaf ⟨((-1131, -7308, 0),
    (-5292, 819, 5100), (-5040, 780, -5355)), 0, 1, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0209 : BasePool := (.leaf ⟨((819, 5292, 5100), (7308,
    -1131, 0), (780, 5040, -5355)), 0, 1, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0210 : BasePool := (.node gPool3p18_pool18_part_0208
    gPool3p18_pool18_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0211 : BasePool := (.node gPool3p18_pool18_part_0207
    gPool3p18_pool18_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0212 : BasePool := (.leaf ⟨((3723, 6264, -1260),
    (6120, -3915, -1380), (-1836, -348, -7155)), 0, 1, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0213 : BasePool := (.leaf ⟨((5355, 5040, 780), (4896,
    -5397, 1260), (1428, -396, -7245)), 0, 1, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0214 : BasePool := (.node gPool3p18_pool18_part_0212
    gPool3p18_pool18_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0215 : BasePool := (.leaf ⟨((-3123, -3060, -5964),
    (-5364, -2805, 4248), (-4020, 6120, -1035)), 0, 2, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0216 : BasePool := (.leaf ⟨((3723, 6120, -1836), (6264,
    -3915, -348), (-1260, -1380, -7155)), 0, 2, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0217 : BasePool := (.node gPool3p18_pool18_part_0215
    gPool3p18_pool18_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0218 : BasePool := (.node gPool3p18_pool18_part_0214
    gPool3p18_pool18_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0219 : BasePool := (.node gPool3p18_pool18_part_0211
    gPool3p18_pool18_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0220 : BasePool := (.node gPool3p18_pool18_part_0204
    gPool3p18_pool18_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0221 : BasePool := (.leaf ⟨((-651, -7020, 2232), (4500,
    1395, 5700), (-5832, 1860, 4149)), 0, 2, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0222 : BasePool := (.leaf ⟨((3723, 1836, 6120), (4500,
    4275,
    -4020), (-4536, 5748, 1035)), 0, 4, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0223 : BasePool := (.node gPool3p18_pool18_part_0221
    gPool3p18_pool18_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0224 : BasePool := (.leaf ⟨((-3915, -2088, 5916), (6120,
    -2805, 3060), (1380, 6516, 3213)), 0, 5, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0225 : BasePool := (.leaf ⟨((-405,
    -7212, -1584), (-4620, 1485, -5580), (5760, 684, -4587)), 0, 6, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0226 : BasePool := (.node gPool3p18_pool18_part_0224
    gPool3p18_pool18_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0227 : BasePool := (.node gPool3p18_pool18_part_0223
    gPool3p18_pool18_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0228 : BasePool := (.leaf ⟨((3745, -3590, -5270), (182,
    -6049, 4250), (-6374, -2282, -2975)), 1, 1, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0229 : BasePool := (.leaf ⟨((-4031, -5858, -2030),
    (-2030,
    3535, -6170), (5858, -2806, -3535)), 1, 1, 7, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0230 : BasePool := (.node gPool3p18_pool18_part_0228
    gPool3p18_pool18_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0231 : BasePool := (.leaf ⟨((5423, 4814, -1450), (2686,
    -4577, -5150), (-4250, 3250, -5105)), 1, 1, 18,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0232 : BasePool := (.leaf ⟨((959, 6170, 3962), (-4838,
    3535,
    -4334), (-5510, -2030, 4495)), 1, 2, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0233 : BasePool := (.node gPool3p18_pool18_part_0231
    gPool3p18_pool18_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0234 : BasePool := (.node gPool3p18_pool18_part_0230
    gPool3p18_pool18_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0235 : BasePool := (.node gPool3p18_pool18_part_0227
    gPool3p18_pool18_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0236 : BasePool := (.leaf ⟨((6305, 1430, 3590), (134,
    6785,
    -2938), (-3862, 2570, 5759)), 1,
    2, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0237 : BasePool := (.leaf ⟨((-7055, -1190, -1870), (1462,
    2191, -6910), (1666, -6962, -1855)), 2, 1,
    18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0238 : BasePool := (.node gPool3p18_pool18_part_0236
    gPool3p18_pool18_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0239 : BasePool := (.leaf ⟨((-145, -4618, -5774), (-3190,
    5249, -4118), (6670, 2410, -2095)), 2,
    5, 8, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0240 : BasePool := (.leaf ⟨((3505, 3470, -5510), (-6446,
    2735, -2378), (922, 5930, 4321)), 3, 2, 6,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0241 : BasePool := (.node gPool3p18_pool18_part_0239
    gPool3p18_pool18_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0242 : BasePool := (.node gPool3p18_pool18_part_0238
    gPool3p18_pool18_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0243 : BasePool := (.leaf ⟨((-1217, 50, 7294), (-2030,
    -7105, -290), (7006, -2050, 1183)), 3,
    2, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0244 : BasePool := (.leaf ⟨((4223, 5986, 1010), (2414,
    -527,
    -6970), (-5570, 4310, -2255)), 3, 4, 9,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0245 : BasePool := (.node gPool3p18_pool18_part_0243
    gPool3p18_pool18_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0246 : BasePool := (.leaf ⟨((545, 2410, 6970), (-2630,
    6593,
    -2074), (-6890, -2326, 1343)), 4, 6, 1,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0247 : BasePool := (.leaf ⟨((-7055, 506, -2158), (170,
    -7055, -2210), (-2210, -2158, 6719)), 4, 6, 18,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0248 : BasePool := (.node gPool3p18_pool18_part_0246
    gPool3p18_pool18_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0249 : BasePool := (.node gPool3p18_pool18_part_0245
    gPool3p18_pool18_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0250 : BasePool := (.node gPool3p18_pool18_part_0242
    gPool3p18_pool18_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0251 : BasePool := (.node gPool3p18_pool18_part_0235
    gPool3p18_pool18_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0252 : BasePool := (.node gPool3p18_pool18_part_0220
    gPool3p18_pool18_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0253 : BasePool := (.node gPool3p18_pool18_part_0189
    gPool3p18_pool18_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0254 : BasePool := (.node gPool3p18_pool18_part_0126
    gPool3p18_pool18_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0255 : BasePool := (.leaf ⟨((2465, -4930, -4930),
    (-986, -5423, 4930), (-6902, -986, -2465)), 1, 1, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0256 : BasePool := (.leaf ⟨((-4495, 2030, -5510),
    (-4930, 2465, 4930), (3190, 6670, -145)), 2, 0, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0257 : BasePool := (.node gPool3p18_pool18_part_0255
    gPool3p18_pool18_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0258 : BasePool := (.leaf ⟨((145, 7250, -1450),
    (7250, 145, 1450), (1450, -1450, -7105)), 4, 0, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0259 : BasePool := (.leaf ⟨((-1073, 5510, -4814), (7250,
    145, -1450), (-986, -4930, -5423)), 3, 2, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0260 : BasePool := (.node gPool3p18_pool18_part_0258
    gPool3p18_pool18_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0261 : BasePool := (.node gPool3p18_pool18_part_0257
    gPool3p18_pool18_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0262 : BasePool := (.leaf ⟨((5355, -5100, 0),
    (3060, 3213, 5916), (-4080, -4284, 4437)), 0, 6, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0263 : BasePool := (.leaf ⟨((7055, 1190, 1870), (-1870,
    6545, 2890), (-1190, -3230, 6545)), 2, 0, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0264 : BasePool := (.node gPool3p18_pool18_part_0262
    gPool3p18_pool18_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0265 : BasePool := (.leaf ⟨((-2465, 5678, -4046),
    (-4930, 1615, 5270), (4930, 4454, 3247)), 3, 5, 0, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0266 : BasePool := (.leaf ⟨((-5185, 5270, 170), (-1870,
    -1615, -6970), (-4930, -4930, 2465)), 1, 0, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0267 : BasePool := (.node gPool3p18_pool18_part_0265
    gPool3p18_pool18_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0268 : BasePool := (.node gPool3p18_pool18_part_0264
    gPool3p18_pool18_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0269 : BasePool := (.node gPool3p18_pool18_part_0261
    gPool3p18_pool18_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0270 : BasePool := (.leaf ⟨((-2975,
    4250, 5270), (-5950, 1105, -4250), (-3230, -5950, 2975)), 4, 0, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0271 : BasePool := (.leaf ⟨((7055, -1462,
    -1666), (170, -5185, 5270), (-2210, -5066, -4913)), 1, 5, 0, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0272 : BasePool := (.node gPool3p18_pool18_part_0270
    gPool3p18_pool18_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0273 : BasePool := (.leaf ⟨((-6545,
    1190, -3230), (1190, -5729, -4522), (-3230, -4522, 4879)), 3, 5, 0, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0274 : BasePool := (.leaf ⟨((-1105,
    4250, 5950), (6970, 2431, -442), (-2210, 5542, -4369)), 2, 5, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0275 : BasePool := (.node gPool3p18_pool18_part_0273
    gPool3p18_pool18_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0276 : BasePool := (.node gPool3p18_pool18_part_0272
    gPool3p18_pool18_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0277 : BasePool := (.leaf ⟨((-1105, 6970, -2210), (-4250,
    -2431, -5542), (-5950, 442, 4369)), 4, 6, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0278 : BasePool := (.leaf ⟨((-6645, 3240, 180), (1080,
    2595,
    -6840), (-3060, -6120, -2805)), 0, 0, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0279 : BasePool := (.node gPool3p18_pool18_part_0277
    gPool3p18_pool18_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0280 : BasePool := (.leaf ⟨((-1485, 3780, -6180), (-4620,
    4365, 3780), (5580, 4620, 1485)), 0, 0, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0281 : BasePool := (.leaf ⟨((-1245, 2520, -6840), (-6840,
    1995, 1980), (2520, 6660, 1995)), 0, 0, 13, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0282 : BasePool := (.node gPool3p18_pool18_part_0280
    gPool3p18_pool18_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0283 : BasePool := (.node gPool3p18_pool18_part_0279
    gPool3p18_pool18_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0284 : BasePool := (.node gPool3p18_pool18_part_0276
    gPool3p18_pool18_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0285 : BasePool := (.node gPool3p18_pool18_part_0269
    gPool3p18_pool18_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0286 : BasePool := (.leaf ⟨((-1025, -3850, -6230),
    (-4270,
    5425, -2650), (5950, 3230,
    -2975)), 3, 0, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0287 : BasePool := (.leaf ⟨((5355, 1428, -4896), (-4620,
    4365, -3780), (2160, 5796, 4053)),
    0, 5, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0288 : BasePool := (.node gPool3p18_pool18_part_0286
    gPool3p18_pool18_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0289 : BasePool := (.leaf ⟨((-3915, -2088, -5916),
    (-1080,
    -6645, 3060), (-6180, 2484,
    3213)), 0, 6, 1, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0290 : BasePool := (.leaf ⟨((-1245, 3960, -6120), (-6120,
    2805, 3060), (3960, 5580, 2805)),
    0, 0, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0291 : BasePool := (.node gPool3p18_pool18_part_0289
    gPool3p18_pool18_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0292 : BasePool := (.node gPool3p18_pool18_part_0288
    gPool3p18_pool18_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0293 : BasePool := (.leaf ⟨((7245, 780, 1260), (-540,
    7245,
    -1380), (-1380, 1260,
    7155)), 0, 0, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0294 : BasePool := (.leaf ⟨((6525, 2520, 2400), (-3480,
    4725, 4500), (0, -5100, 5355)), 0,
    0, 10, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0295 : BasePool := (.node gPool3p18_pool18_part_0293
    gPool3p18_pool18_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0296 : BasePool := (.leaf ⟨((765, -6120, 4080), (3480,
    3915,
    5220), (-6480, 1380, 3285)), 0,
    0, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0297 : BasePool := (.leaf ⟨((1615, -7106, 1258), (1870,
    -833, -7106), (6970, 1870, 1615)), 1, 6, 0,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0298 : BasePool := (.node gPool3p18_pool18_part_0296
    gPool3p18_pool18_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0299 : BasePool := (.node gPool3p18_pool18_part_0295
    gPool3p18_pool18_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0300 : BasePool := (.node gPool3p18_pool18_part_0292
    gPool3p18_pool18_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0301 : BasePool := (.leaf ⟨((-7105, -1270, 1610), (2030,
    -3535, 6170), (-290, 6370,
    3745)), 1, 0, 7, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0302 : BasePool := (.leaf ⟨((3185, -6670, 230), (230,
    -145,
    -7390), (6670, 3190, 145)), 1,
    0, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0303 : BasePool := (.node gPool3p18_pool18_part_0301
    gPool3p18_pool18_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0304 : BasePool := (.leaf ⟨((-7105, 2030, 290), (1670,
    6335,
    -3430), (-1190, -3230, -6545)),
    1, 0, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0305 : BasePool := (.leaf ⟨((4495, 2590, 5270), (3190,
    4495,
    -4930), (-4930, 5270, 1615)), 2, 0,
    1, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0306 : BasePool := (.node gPool3p18_pool18_part_0304
    gPool3p18_pool18_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0307 : BasePool := (.node gPool3p18_pool18_part_0303
    gPool3p18_pool18_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0308 : BasePool := (.leaf ⟨((-4145, 2410, 5630), (-5410,
    1745, -4730), (-2870, -6770,
    785)), 2, 0, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0309 : BasePool := (.leaf ⟨((-6815, 2030, -2030), (70,
    5345,
    5110), (2870, 4690, -4945)), 3,
    0, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0310 : BasePool := (.node gPool3p18_pool18_part_0308
    gPool3p18_pool18_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0311 : BasePool := (.leaf ⟨((-5185, -5270, 170), (-3970,
    3745, -4990), (3470, -3590, -5455)),
    3, 0, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0312 : BasePool := (.leaf ⟨((-765, 4080, -6120), (6672,
    -2205, -2304), (-3096, -5760, -3453)), 0,
    2, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0313 : BasePool := (.node gPool3p18_pool18_part_0311
    gPool3p18_pool18_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0314 : BasePool := (.node gPool3p18_pool18_part_0310
    gPool3p18_pool18_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0315 : BasePool := (.node gPool3p18_pool18_part_0307
    gPool3p18_pool18_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0316 : BasePool := (.node gPool3p18_pool18_part_0300
    gPool3p18_pool18_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0317 : BasePool := (.node gPool3p18_pool18_part_0285
    gPool3p18_pool18_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0318 : BasePool := (.leaf ⟨((51, 3060, -6732), (7380,
    405,
    240), (468, -6720, -3051)), 0, 2, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0319 : BasePool := (.leaf ⟨((405, -240, 7380), (-6720,
    3051,
    468),
    (-3060, -6732, -51)), 0, 5, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0320 : BasePool := (.node gPool3p18_pool18_part_0318
    gPool3p18_pool18_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0321 : BasePool := (.leaf ⟨((2325, -6048, -3564), (6480,
    405, 3540),
    (-2700, -4236, 5427)), 0, 5, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0322 : BasePool := (.leaf ⟨((-1485, 1692, -7044), (3780,
    6315, 720), (6180,
    -3456, -2133)), 0, 5, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0323 : BasePool := (.node gPool3p18_pool18_part_0321
    gPool3p18_pool18_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0324 : BasePool := (.node gPool3p18_pool18_part_0320
    gPool3p18_pool18_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0325 : BasePool := (.leaf ⟨((5345, -3934, -3262), (4130,
    545,
    6110), (-3010, -6238, 2591)), 1, 5, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0326 : BasePool := (.leaf ⟨((-4655, -3674, -4418),
    (-3430,
    -2785,
    5930), (-4610, 5782, 49)), 1, 6, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0327 : BasePool := (.node gPool3p18_pool18_part_0325
    gPool3p18_pool18_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0328 : BasePool := (.leaf ⟨((2689, -6830, -898), (6802,
    2785,
    -814), (1090, -530, 7295)), 2, 2, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0329 : BasePool := (.leaf ⟨((-6895, 1910, 1870), (-2650,
    -4207,
    -5474), (-350, -5774, 4607)), 2, 6, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0330 : BasePool := (.node gPool3p18_pool18_part_0328
    gPool3p18_pool18_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0331 : BasePool := (.node gPool3p18_pool18_part_0327
    gPool3p18_pool18_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0332 : BasePool := (.node gPool3p18_pool18_part_0324
    gPool3p18_pool18_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0333 : BasePool := (.leaf ⟨((145, 3190,
    -6670), (6250, -3617, -1594), (-3950, -5606, -2767)), 2, 6, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0334 : BasePool := (.leaf ⟨((-5423, 986,
    4930), (2486, -5777, 3890), (4370, 4510, 3905)), 3, 1, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0335 : BasePool := (.node gPool3p18_pool18_part_0333
    gPool3p18_pool18_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0336 : BasePool := (.leaf ⟨((-2927, 4814,
    -4790), (5714, -1073, -4570), (-3670, -5510, -3295)), 3, 1, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0337 : BasePool := (.leaf ⟨((-3695, 5990,
    -2270), (5878, 2129, -3950), (-2546, -3778, -5825)), 3, 1, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0338 : BasePool := (.node gPool3p18_pool18_part_0336
    gPool3p18_pool18_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0339 : BasePool := (.node gPool3p18_pool18_part_0335
    gPool3p18_pool18_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0340 : BasePool := (.leaf ⟨((-6815, -70, -2870), (2842,
    881,
    -6770), (406, -7342, -785)), 3, 1, 13, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0341 : BasePool := (.leaf ⟨((769,
    6650, 3142), (7258, -175, -1406), (-1190, 3230, -6545)), 3, 2, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0342 : BasePool := (.node gPool3p18_pool18_part_0340
    gPool3p18_pool18_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0343 : BasePool := (.leaf ⟨((1135,
    4730, -5570), (-7306, 625, -958), (-142, 5650, 4769)), 3, 2, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0344 : BasePool := (.leaf ⟨((4145, -6074,
    782), (4730, 3775, 4250), (-3890, -1882, 6001)), 3, 6, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0345 : BasePool := (.node gPool3p18_pool18_part_0343
    gPool3p18_pool18_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0346 : BasePool := (.node gPool3p18_pool18_part_0342
    gPool3p18_pool18_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0347 : BasePool := (.node gPool3p18_pool18_part_0339
    gPool3p18_pool18_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0348 : BasePool := (.node gPool3p18_pool18_part_0332
    gPool3p18_pool18_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0349 : BasePool := (.leaf ⟨((-2255, -6790, 1870), (4970,
    -143, 5474), (-4990, 2926, 4607)), 3, 6, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0350 : BasePool := (.leaf ⟨((4255, 6026, -518), (-5830,
    4255, 1610), (1610, -518, 7199)), 3, 6, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0351 : BasePool := (.node gPool3p18_pool18_part_0349
    gPool3p18_pool18_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0352 : BasePool := (.leaf ⟨((4465, -5878, -446), (1930,
    929,
    7078), (-5570, -4390, 2095)), 3, 6, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0353 : BasePool := (.leaf ⟨((545,
    -2630, 6890), (2410, 6593, 2326), (-6970, 2074, 1343)), 3, 6, 8, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0354 : BasePool := (.node gPool3p18_pool18_part_0352
    gPool3p18_pool18_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0355 : BasePool := (.node gPool3p18_pool18_part_0351
    gPool3p18_pool18_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0356 : BasePool := (.leaf ⟨((-6305, 2378, 3046), (1210,
    -4321, 5878), (3670, 5510, 3295)), 3, 6, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0357 : BasePool := (.leaf ⟨((5185,
    -4318, 3026), (3470, -401, -6518), (3970, 5990, 1745)), 4, 5, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0358 : BasePool := (.node gPool3p18_pool18_part_0356
    gPool3p18_pool18_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0359 : BasePool := (.leaf ⟨((2465,
    6670, -2030), (4930, -145, 5510), (4930, -3190, -4495)), 4, 0, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0360 : BasePool := (.leaf ⟨((1131, 0,
    -7308), (0, 7395, 0), (7308, 0, 1131)), 0, 3, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0361 : BasePool := (.node gPool3p18_pool18_part_0359
    gPool3p18_pool18_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0362 : BasePool := (.node gPool3p18_pool18_part_0358
    gPool3p18_pool18_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0363 : BasePool := (.node gPool3p18_pool18_part_0355
    gPool3p18_pool18_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0364 : BasePool := (.leaf ⟨((3915,
    -6264, 348), (3480, 1827, -6264), (5220, 3480, 3915)), 0, 5, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0365 : BasePool := (.leaf ⟨((-1105, 6970,
    -2210), (7310, 1105, -170), (170, -2210, -7055)), 4, 0, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0366 : BasePool := (.node gPool3p18_pool18_part_0364
    gPool3p18_pool18_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0367 : BasePool := (.leaf ⟨((2975, 3230,
    5950), (-5270, -2975, 4250), (4250, -5950, 1105)), 2, 0, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0368 : BasePool := (.leaf ⟨((-2805, 6120, 3060),
    (-1224, 2805, -6732), (-6732, -3060, -51)), 0, 2, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0369 : BasePool := (.node gPool3p18_pool18_part_0367
    gPool3p18_pool18_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0370 : BasePool := (.node gPool3p18_pool18_part_0366
    gPool3p18_pool18_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0371 : BasePool := (.leaf ⟨((-6525,
    -3480, 0), (-2088, 3915, -5916), (2784, -5220, -4437)), 0, 3, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0372 : BasePool := (.leaf ⟨((-5355, -4500,
    -2400), (5100, -4725, -2520), (0, -3480, 6525)), 0, 0, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0373 : BasePool := (.node gPool3p18_pool18_part_0371
    gPool3p18_pool18_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0374 : BasePool := (.leaf ⟨((1247, -3190,
    6554), (7250, -145, -1450), (754, 6670, 3103)), 1, 3, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0375 : BasePool := (.leaf ⟨((1615, -6970, -1870),
    (-1258, 1615, -7106), (7106, 1870, -833)), 4, 3, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0376 : BasePool := (.node gPool3p18_pool18_part_0374
    gPool3p18_pool18_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0377 : BasePool := (.node gPool3p18_pool18_part_0373
    gPool3p18_pool18_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0378 : BasePool := (.node gPool3p18_pool18_part_0370
    gPool3p18_pool18_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0379 : BasePool := (.node gPool3p18_pool18_part_0363
    gPool3p18_pool18_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0380 : BasePool := (.node gPool3p18_pool18_part_0348
    gPool3p18_pool18_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0381 : BasePool := (.node gPool3p18_pool18_part_0317
    gPool3p18_pool18_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0382 : BasePool := (.leaf ⟨((-6001, -4250, -782), (-170,
    -1105, 7310), (-4318, 5950, 799)), 4, 3,
    0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0383 : BasePool := (.leaf ⟨((-2465, -2030, -6670), (6902,
    -1711, -2030), (-986, -6902, 2465)), 2, 4, 17,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0384 : BasePool := (.node gPool3p18_pool18_part_0382
    gPool3p18_pool18_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0385 : BasePool := (.leaf ⟨((-435, -5220, -5220), (7380,
    -435, -180), (-180, -5220, 5235)), 0, 0, 5,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0386 : BasePool := (.leaf ⟨((5355, 4620, 2160), (-3060,
    405,
    6720), (4080, -5760, 2205)), 0, 0, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0387 : BasePool := (.node gPool3p18_pool18_part_0385
    gPool3p18_pool18_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0388 : BasePool := (.node gPool3p18_pool18_part_0384
    gPool3p18_pool18_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0389 : BasePool := (.leaf ⟨((1343, -2074, -6970), (-1190,
    -7055, 1870), (-7174, 782, -1615)), 1, 4,
    0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0390 : BasePool := (.leaf ⟨((833, 7106, -1870), (1870,
    1615,
    6970), (7106, -1258, -1615)), 1, 4, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0391 : BasePool := (.node gPool3p18_pool18_part_0389
    gPool3p18_pool18_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0392 : BasePool := (.leaf ⟨((2975, -4250, -5270), (-6154,
    -4097, -170), (-2822, 4454, -5185)), 4, 1, 0,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0393 : BasePool := (.leaf ⟨((-4607, 5474, -1870), (-4930,
    -2465, 4930), (3026, 4318, 5185)), 4, 1, 0,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0394 : BasePool := (.node gPool3p18_pool18_part_0392
    gPool3p18_pool18_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0395 : BasePool := (.node gPool3p18_pool18_part_0391
    gPool3p18_pool18_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0396 : BasePool := (.node gPool3p18_pool18_part_0388
    gPool3p18_pool18_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0397 : BasePool := (.leaf ⟨((-7055, -170, -2210), (2210,
    -1105, -6970), (-170,
    -7310, 1105)), 1, 0, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0398 : BasePool := (.leaf ⟨((-5355, 2400, -4500), (0,
    -6525,
    -3480), (-5100, -2520,
    4725)), 0, 0, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0399 : BasePool := (.node gPool3p18_pool18_part_0397
    gPool3p18_pool18_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0400 : BasePool := (.leaf ⟨((-765, 7320, -720), (-6120,
    -1035, -4020), (-4080, 180,
    6165)), 0, 0, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0401 : BasePool := (.leaf ⟨((3281, -1870, -6358), (-1870,
    6545, -2890), (6358, 2890,
    2431)), 1, 3, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0402 : BasePool := (.node gPool3p18_pool18_part_0400
    gPool3p18_pool18_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0403 : BasePool := (.node gPool3p18_pool18_part_0399
    gPool3p18_pool18_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0404 : BasePool := (.leaf ⟨((-2975, -5270, 4250), (-6698,
    1615, -2686),
    (986, -4930, -5423)), 2, 3, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0405 : BasePool := (.leaf ⟨((2465, -6970, -170), (-6902,
    -2465, 986), (-986,
    -170, -7327)), 2, 3, 0, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0406 : BasePool := (.node gPool3p18_pool18_part_0404
    gPool3p18_pool18_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0407 : BasePool := (.leaf ⟨((-2465, 4930, 4930), (5678,
    -1615, 4454), (4046,
    5270, -3247)), 1, 2, 0, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0408 : BasePool := (.leaf ⟨((-4097, -170, -6154), (-4454,
    5185, 2822), (4250, 5270,
    -2975)), 2, 3, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0409 : BasePool := (.node gPool3p18_pool18_part_0407
    gPool3p18_pool18_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0410 : BasePool := (.node gPool3p18_pool18_part_0406
    gPool3p18_pool18_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0411 : BasePool := (.node gPool3p18_pool18_part_0403
    gPool3p18_pool18_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0412 : BasePool := (.node gPool3p18_pool18_part_0396
    gPool3p18_pool18_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0413 : BasePool := (.leaf ⟨((1055, -2470, -6890), (4030,
    -5615, 2630), (-6110, -4130, 545)), 2, 0, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0414 : BasePool := (.leaf ⟨((3745, -1610, 6170), (290,
    -7105,
    -2030), (6370, 1270, -3535)), 2, 0, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0415 : BasePool := (.node gPool3p18_pool18_part_0413
    gPool3p18_pool18_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0416 : BasePool := (.leaf ⟨((-785, -5630, 4730), (-2870,
    -4145, -5410), (6770, -2410, -1745)), 2, 0, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0417 : BasePool := (.leaf ⟨((3723, 6120, 1836), (-6120,
    2805, 3060), (1836, -3060, 6477)), 0, 3, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0418 : BasePool := (.node gPool3p18_pool18_part_0416
    gPool3p18_pool18_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0419 : BasePool := (.node gPool3p18_pool18_part_0415
    gPool3p18_pool18_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0420 : BasePool := (.leaf ⟨((5355, 2160, 4620),
    (-4080, -2205, 5760), (3060, -6720, -405)), 0, 0, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0421 : BasePool := (.leaf ⟨((2975, 5270, 4250), (2822,
    -5185, 4454), (6154, -170, -4097)), 1, 3, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0422 : BasePool := (.node gPool3p18_pool18_part_0420
    gPool3p18_pool18_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0423 : BasePool := (.leaf ⟨((7055, -1870, 1190),
    (-2210, -6239, 3298), (170, -3502, -6511)), 1, 5, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0424 : BasePool := (.leaf ⟨((-2255, 6790, 1870),
    (-1010, -2255, 6970), (6970, 1870, 1615)), 1, 0, 4, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0425 : BasePool := (.node gPool3p18_pool18_part_0423
    gPool3p18_pool18_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0426 : BasePool := (.node gPool3p18_pool18_part_0422
    gPool3p18_pool18_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0427 : BasePool := (.node gPool3p18_pool18_part_0419
    gPool3p18_pool18_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0428 : BasePool := (.leaf ⟨((-1105, -6370, 3590), (6970,
    -2015, -1430), (2210, 3170, 6305)), 1, 0, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0429 : BasePool := (.leaf ⟨((-1855, 350, 7150), (2650,
    6895,
    350), (-6650, 2650, -1855)), 2, 0, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0430 : BasePool := (.node gPool3p18_pool18_part_0428
    gPool3p18_pool18_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0431 : BasePool := (.leaf ⟨((-895, 670, 7310), (-5270,
    -5185, -170), (5110, -5230, 1105)), 3, 0, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0432 : BasePool := (.leaf ⟨((385,
    470, -7370), (3170, 6655, 590), (6670, -3190, 145)), 3, 0, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0433 : BasePool := (.node gPool3p18_pool18_part_0431
    gPool3p18_pool18_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0434 : BasePool := (.node gPool3p18_pool18_part_0430
    gPool3p18_pool18_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0435 : BasePool := (.leaf ⟨((-2465, -4930, 4930), (3130,
    -5455, -3890), (6230, 790, 3905)), 3, 0, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0436 : BasePool := (.leaf ⟨((-2975, 5270, 4250), (5650,
    -625, 4730), (3730, 5150, -3775)), 4, 0, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0437 : BasePool := (.node gPool3p18_pool18_part_0435
    gPool3p18_pool18_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0438 : BasePool := (.leaf ⟨((-1245, -6120, -3960),
    (-7272,
    765, 1104), (-504, 4080, -6147)), 0, 2, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0439 : BasePool := (.leaf ⟨((-3837, -1584, -6120),
    (-5040,
    -3555, 4080), (-3816, 6288, 765)), 0, 4, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0440 : BasePool := (.node gPool3p18_pool18_part_0438
    gPool3p18_pool18_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0441 : BasePool := (.node gPool3p18_pool18_part_0437
    gPool3p18_pool18_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0442 : BasePool := (.node gPool3p18_pool18_part_0434
    gPool3p18_pool18_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0443 : BasePool := (.node gPool3p18_pool18_part_0427
    gPool3p18_pool18_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0444 : BasePool := (.node gPool3p18_pool18_part_0412
    gPool3p18_pool18_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0445 : BasePool := (.leaf ⟨((-5661, -4752, -240), (2448,
    -2589, -6480), (4080, -5040,
    3555)), 0, 4, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0446 : BasePool := (.leaf ⟨((51, -468, -7380), (6732,
    -3051,
    240), (-3060, -6720, 405)),
    0, 4, 18, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0447 : BasePool := (.node gPool3p18_pool18_part_0445
    gPool3p18_pool18_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0448 : BasePool := (.leaf ⟨((1245, 6984, 2088), (6840,
    -387,
    -2784), (-2520, 2400,
    -6525)), 0, 6, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0449 : BasePool := (.leaf ⟨((4725, 2520, 5100), (-3480,
    6525, 0), (-4500, -2400, 5355)), 0,
    0, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0450 : BasePool := (.node gPool3p18_pool18_part_0448
    gPool3p18_pool18_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0451 : BasePool := (.node gPool3p18_pool18_part_0447
    gPool3p18_pool18_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0452 : BasePool := (.leaf ⟨((-6545, -3434, -238), (-1190,
    2737, -6766), (3230, -5950,
    -2975)), 2, 6, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0453 : BasePool := (.leaf ⟨((1265, -6070, -4030), (-4370,
    -3905, 4510), (-5830, 1610,
    -4255)), 1, 0, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0454 : BasePool := (.node gPool3p18_pool18_part_0452
    gPool3p18_pool18_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0455 : BasePool := (.leaf ⟨((-545, -2630, -6890), (4130,
    5615, -2470), (6110,
    -4030, 1055)), 1, 0, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0456 : BasePool := (.leaf ⟨((-2465, 4930, 4930), (6230,
    3905, -790), (-3130, 3890,
    -5455)), 1, 0, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0457 : BasePool := (.node gPool3p18_pool18_part_0455
    gPool3p18_pool18_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0458 : BasePool := (.node gPool3p18_pool18_part_0454
    gPool3p18_pool18_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0459 : BasePool := (.node gPool3p18_pool18_part_0451
    gPool3p18_pool18_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0460 : BasePool := (.leaf ⟨((-4705, -1870, -5390), (4730,
    -5185,
    -2330), (-3190, -4930, 4495)), 2, 0, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0461 : BasePool := (.leaf ⟨((5615, 4130, 2470), (-2630,
    -545, 6890),
    (4030, -6110, 1055)), 2, 0, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0462 : BasePool := (.node gPool3p18_pool18_part_0460
    gPool3p18_pool18_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0463 : BasePool := (.leaf ⟨((5185, 4570, 2630), (1870,
    1855,
    -6910),
    (-4930, 5510, 145)), 2, 0, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0464 : BasePool := (.leaf ⟨((6335, 3430, 1670), (3230,
    -6545, 1190), (2030,
    -290, -7105)), 3, 0, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0465 : BasePool := (.node gPool3p18_pool18_part_0463
    gPool3p18_pool18_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0466 : BasePool := (.node gPool3p18_pool18_part_0462
    gPool3p18_pool18_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0467 : BasePool := (.leaf ⟨((-3425, 230, 6550), (3950,
    -5825, 2270),
    (5230, 4550, 2575)), 3, 0, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0468 : BasePool := (.leaf ⟨((-2465, 2030, 6670), (6970,
    545,
    2410), (170,
    7090, -2095)), 3, 0, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0469 : BasePool := (.node gPool3p18_pool18_part_0467
    gPool3p18_pool18_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0470 : BasePool := (.leaf ⟨((1855, -2650, 6650), (350,
    6895,
    2650), (-7150,
    -350, 1855)), 4, 0, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0471 : BasePool := (.leaf ⟨((-5661, 240, 4752), (-4080,
    3555, -5040), (-2448, -6480,
    -2589)), 0, 2, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0472 : BasePool := (.node gPool3p18_pool18_part_0470
    gPool3p18_pool18_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0473 : BasePool := (.node gPool3p18_pool18_part_0469
    gPool3p18_pool18_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0474 : BasePool := (.node gPool3p18_pool18_part_0466
    gPool3p18_pool18_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0475 : BasePool := (.node gPool3p18_pool18_part_0459
    gPool3p18_pool18_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0476 : BasePool := (.leaf ⟨((-3789, -180, -6348), (2700,
    6645, -1800), (5748, -3240, -3339)), 0, 3, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0477 : BasePool := (.leaf ⟨((7293, 0, -1224), (-576,
    -6525,
    -3432), (-1080, 3480, -6435)), 0, 3, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0478 : BasePool := (.node gPool3p18_pool18_part_0476
    gPool3p18_pool18_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0479 : BasePool := (.leaf ⟨((3573, 2520, -5964), (4536,
    -5835, 252), (-4620, -3780, -4365)), 0, 3, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0480 : BasePool := (.leaf ⟨((693, 6840, -2724), (-1224,
    2805,
    6732), (7260, -180, 1395)), 0, 3, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0481 : BasePool := (.node gPool3p18_pool18_part_0479
    gPool3p18_pool18_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0482 : BasePool := (.node gPool3p18_pool18_part_0478
    gPool3p18_pool18_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0483 : BasePool := (.leaf ⟨((3213, 3780, -5484),
    (4284, -5835, -1512), (-5100, -2520, -4725)), 0, 3, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0484 : BasePool := (.leaf ⟨((-4779, -5328, -1860),
    (5472, -4971, 180), (-1380, -1260, 7155)), 0, 4, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0485 : BasePool := (.node gPool3p18_pool18_part_0483
    gPool3p18_pool18_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0486 : BasePool := (.leaf ⟨((1035, 7320, 180),
    (-456, -117, 7380), (7308, -1044, 435)), 0, 4, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0487 : BasePool := (.leaf ⟨((-3915, -1080, -6180),
    (-6264,
    1077, 3780), (348, 7236, -1485)), 0, 4, 5, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0488 : BasePool := (.node gPool3p18_pool18_part_0486
    gPool3p18_pool18_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0489 : BasePool := (.node gPool3p18_pool18_part_0485
    gPool3p18_pool18_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0490 : BasePool := (.node gPool3p18_pool18_part_0482
    gPool3p18_pool18_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0491 : BasePool := (.leaf ⟨((-3915, 5220,
    3480), (5724, 1293, 4500), (2568, 5076, -4725)), 0, 4, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0492 : BasePool := (.leaf ⟨((-765, -6480, 3480),
    (-7344, 867, 0), (-408, -3456, -6525)), 0, 4, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0493 : BasePool := (.node gPool3p18_pool18_part_0491
    gPool3p18_pool18_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0494 : BasePool := (.leaf ⟨((-405, -6048, 4236),
    (6480, -2325, -2700), (3540, 3564, 5427)), 0, 5, 15, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0495 : BasePool := (.leaf ⟨((405, -7152, 1836), (6720,
    -405, -3060), (3060, 1836, 6477)), 0, 6, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0496 : BasePool := (.node gPool3p18_pool18_part_0494
    gPool3p18_pool18_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0497 : BasePool := (.node gPool3p18_pool18_part_0493
    gPool3p18_pool18_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0498 : BasePool := (.leaf ⟨((405, -240, -7380),
    (-6720, 3051, -468), (3060, 6732, -51)), 0, 6, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0499 : BasePool := (.leaf ⟨((5355, 0, 5100), (-5040,
    1131,
    5292), (-780, -7308, 819)), 0, 6, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0500 : BasePool := (.node gPool3p18_pool18_part_0498
    gPool3p18_pool18_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0501 : BasePool := (.leaf ⟨((2805, 6732, 1224), (5580,
    -1485,
    -4620), (-3960, 2676, -5643)), 0, 6, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0502 : BasePool := (.leaf ⟨((1995, -6660, -2520), (-1980,
    1995,
    -6840), (6840, 2520, -1245)), 0, 0, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0503 : BasePool := (.node gPool3p18_pool18_part_0501
    gPool3p18_pool18_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0504 : BasePool := (.node gPool3p18_pool18_part_0500
    gPool3p18_pool18_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0505 : BasePool := (.node gPool3p18_pool18_part_0497
    gPool3p18_pool18_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0506 : BasePool := (.node gPool3p18_pool18_part_0490
    gPool3p18_pool18_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0507 : BasePool := (.node gPool3p18_pool18_part_0475
    gPool3p18_pool18_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0508 : BasePool := (.node gPool3p18_pool18_part_0444
    gPool3p18_pool18_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0509 : BasePool := (.node gPool3p18_pool18_part_0381
    gPool3p18_pool18_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p18_pool18_part_0510 : BasePool := (.node gPool3p18_pool18_part_0254
    gPool3p18_pool18_part_0509)

/-- Generated certificate root. -/
noncomputable def pool18 : BasePool := gPool3p18_pool18_part_0510

theorem pool18_ok : poolValid 17 29 dirs17 dirs29 pool18 = true := by
  decide +kernel

end Sun273568.Quad.Geo3
