/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable3

/-! # Quad Geo Pool3p0 -/

@[expose] public section

namespace Sun273568.Quad.Geo3
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool0` for the quad geo pool3p0 case. -/
noncomputable abbrev gPool3p0_pool0Part0000 : BasePool := (.leaf ⟨((-2465, -4930, -4930), (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0001 : BasePool := (.leaf ⟨((4437, 5916, 0), (5916, -4437,
    0),
    (0, 0, -7395)), 0, 1, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0002 : BasePool := (.node gPool3p0_pool0Part0000
    gPool3p0_pool0Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0003 : BasePool := (.leaf ⟨((-7395, 0, 0), (0, 4437, 5916),
    (0, 5916,
    -4437)), 0, 5, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0004 : BasePool := (.leaf ⟨((-2805, -3060, -6120), (-3060,
    -5355, 4080), (-6120, 4080,
    765)), 0, 0, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0005 : BasePool := (.node gPool3p0_pool0Part0003
    gPool3p0_pool0Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0006 : BasePool := (.node gPool3p0_pool0Part0002
    gPool3p0_pool0Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0007 : BasePool := (.leaf ⟨((-5355, 4080, -3060), (4080,
    765,
    -6120),
    (-3060, -6120, -2805)), 0, 0, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0008 : BasePool := (.leaf ⟨((145, 3190, 6670), (-5510,
    4495,
    -2030),
    (-4930, -4930, 2465)), 1, 0, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0009 : BasePool := (.node gPool3p0_pool0Part0007
    gPool3p0_pool0Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0010 : BasePool := (.leaf ⟨((7105, -2030, -290), (2030,
    6815,
    2030),
    (-290, -2030, 7105)), 1, 0, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0011 : BasePool := (.leaf ⟨((7105, 2030, -290), (-2030,
    6815,
    -2030), (-290,
    2030, 7105)), 3, 0, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0012 : BasePool := (.node gPool3p0_pool0Part0010
    gPool3p0_pool0Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0013 : BasePool := (.node gPool3p0_pool0Part0009
    gPool3p0_pool0Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0014 : BasePool := (.node gPool3p0_pool0Part0006
    gPool3p0_pool0Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0015 : BasePool := (.leaf ⟨((7105, 290, -2030), (290, 7105,
    2030), (2030, -2030, 6815)), 3, 0, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0016 : BasePool := (.leaf ⟨((-5133, -5220, -1044), (-1044,
    -435,
    7308), (-5220, 5220, -435)), 0, 2, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0017 : BasePool := (.node gPool3p0_pool0Part0015
    gPool3p0_pool0Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0018 : BasePool := (.leaf ⟨((-6525, 3480, 0), (2088, 3915,
    5916), (2784, 5220, -4437)), 0, 3, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0019 : BasePool := (.leaf ⟨((3915, 3480, -5220), (-2088,
    6525,
    2784),
    (5916, 0, 4437)), 0, 3, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0020 : BasePool := (.node gPool3p0_pool0Part0018
    gPool3p0_pool0Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0021 : BasePool := (.node gPool3p0_pool0Part0017
    gPool3p0_pool0Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0022 : BasePool := (.leaf ⟨((4437, 5220, 2784), (-5916,
    3915,
    2088), (0, -3480, 6525)), 0, 3, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0023 : BasePool := (.leaf ⟨((435, 5220, 5220), (1044, 5133,
    -5220),
    (-7308, 1044, -435)), 0, 4, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0024 : BasePool := (.node gPool3p0_pool0Part0022
    gPool3p0_pool0Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0025 : BasePool := (.leaf ⟨((4437, 2784, -5220), (0, 6525,
    3480),
    (5916, -2088, 3915)), 0, 4, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0026 : BasePool := (.leaf ⟨((6545, -2890, 1870), (3230,
    6545,
    -1190), (-1190,
    1870, 7055)), 2, 0, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0027 : BasePool := (.node gPool3p0_pool0Part0025
    gPool3p0_pool0Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0028 : BasePool := (.node gPool3p0_pool0Part0024
    gPool3p0_pool0Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0029 : BasePool := (.node gPool3p0_pool0Part0021
    gPool3p0_pool0Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0030 : BasePool := (.node gPool3p0_pool0Part0014
    gPool3p0_pool0Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0031 : BasePool := (.leaf ⟨((-1105, -6970, -2210),
    (-7310, 1105, 170), (170, 2210, -7055)), 2, 0, 0, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0032 : BasePool := (.leaf ⟨((1615, 6970, 1870), (-4930,
    2465, -4930), (-5270, -170, 5185)), 1, 0, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0033 : BasePool := (.node gPool3p0_pool0Part0031
    gPool3p0_pool0Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0034 : BasePool := (.leaf ⟨((-2975, -5270, -4250),
    (3230, 2975, -5950), (5950, -4250, 1105)), 1, 0, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0035 : BasePool := (.leaf ⟨((-7055, 2210, -170), (170,
    1105, 7310), (2210, 6970, -1105)), 3, 0, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0036 : BasePool := (.node gPool3p0_pool0Part0034
    gPool3p0_pool0Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0037 : BasePool := (.node gPool3p0_pool0Part0033
    gPool3p0_pool0Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0038 : BasePool := (.leaf ⟨((-3915, -5220,
    3480), (348, 3915, 6264), (-6264, 3480, -1827)), 0, 2, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0039 : BasePool := (.leaf ⟨((-3915, -3480, -5220),
    (6264, -1827, -3480), (348, -6264, 3915)), 0, 4, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0040 : BasePool := (.node gPool3p0_pool0Part0038
    gPool3p0_pool0Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0041 : BasePool := (.leaf ⟨((-6525, 2088,
    -2784), (-3480, -3915, 5220), (0, 5916, 4437)), 0, 6, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0042 : BasePool := (.leaf ⟨((-765, -2448, -6936),
    (-4080, -5661, 2448), (-6120, 4080, -765)), 0, 6, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0043 : BasePool := (.node gPool3p0_pool0Part0041
    gPool3p0_pool0Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0044 : BasePool := (.node gPool3p0_pool0Part0040
    gPool3p0_pool0Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0045 : BasePool := (.node gPool3p0_pool0Part0037
    gPool3p0_pool0Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0046 : BasePool := (.leaf ⟨((-5355, -4080, -3060), (0,
    -4437,
    5916), (-5100, 4284, 3213)), 0, 6, 0, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0047 : BasePool := (.leaf ⟨((-4437, 0, -5916), (-4080,
    -5355,
    3060), (-4284, 5100, 3213)), 0, 2, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0048 : BasePool := (.node gPool3p0_pool0Part0046
    gPool3p0_pool0Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0049 : BasePool := (.leaf ⟨((3213, 5916, -3060), (-4284,
    4437,
    4080), (5100, 0, 5355)), 0, 4, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0050 : BasePool := (.leaf ⟨((3723,
    1836, 6120), (1836, 6477, -3060), (-6120, 3060, 2805)), 0, 4, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0051 : BasePool := (.node gPool3p0_pool0Part0049
    gPool3p0_pool0Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0052 : BasePool := (.node gPool3p0_pool0Part0048
    gPool3p0_pool0Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0053 : BasePool := (.leaf ⟨((-4131, 408, -6120), (6120,
    765,
    -4080), (408, -7344, -765)), 0, 4, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0054 : BasePool := (.leaf ⟨((5355,
    3060, 4080), (-1428, 6579, -3060), (-4896, 1428, 5355)), 0, 4, 0, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0055 : BasePool := (.node gPool3p0_pool0Part0053
    gPool3p0_pool0Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0056 : BasePool := (.leaf ⟨((7293,
    0, -1224), (0, 7395, 0), (1224, 0, 7293)), 0, 3, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0057 : BasePool := (.leaf ⟨((-6579, 3060, -1428), (1428,
    5355, 4896), (3060, 4080, -5355)), 0, 3, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0058 : BasePool := (.node gPool3p0_pool0Part0056
    gPool3p0_pool0Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0059 : BasePool := (.node gPool3p0_pool0Part0055
    gPool3p0_pool0Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0060 : BasePool := (.node gPool3p0_pool0Part0052
    gPool3p0_pool0Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0061 : BasePool := (.node gPool3p0_pool0Part0045
    gPool3p0_pool0Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0062 : BasePool := (.node gPool3p0_pool0Part0030
    gPool3p0_pool0Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0063 : BasePool := (.leaf ⟨((-5355, -3060, 4080), (5100,
    -3213, 4284), (0, 5916, 4437)), 0, 6, 0, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0064 : BasePool := (.leaf ⟨((2639, -290, 6902), (1798,
    -7105,
    -986), (6670, 2030, -2465)), 3, 2, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0065 : BasePool := (.node gPool3p0_pool0Part0063
    gPool3p0_pool0Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0066 : BasePool := (.leaf ⟨((5887, -290, 4466), (1450,
    7105,
    -1450), (-4234, 2030, 5713)), 2, 2, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0067 : BasePool := (.leaf ⟨((4495,
    2030, -5510), (406, 6815, 2842), (5858, -2030, 4031)), 3, 3, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0068 : BasePool := (.node gPool3p0_pool0Part0066
    gPool3p0_pool0Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0069 : BasePool := (.node gPool3p0_pool0Part0065
    gPool3p0_pool0Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0070 : BasePool := (.leaf ⟨((-2465, -6670, -2030), (-986,
    2465, -6902), (6902, -2030, -1711)), 3, 3, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0071 : BasePool := (.leaf ⟨((-145, -6670, -3190), (-7366,
    -145, 638), (-638, 3190, -6641)), 1, 3, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0072 : BasePool := (.node gPool3p0_pool0Part0070
    gPool3p0_pool0Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0073 : BasePool := (.leaf ⟨((-5249, 3190, -4118), (-1682,
    4495, 5626), (4930, 4930, -2465)), 1, 3, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0074 : BasePool := (.leaf ⟨((7105, -2030, 290), (-1450,
    -5713,
    -4466), (1450, 4234, -5887)), 2, 6, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0075 : BasePool := (.node gPool3p0_pool0Part0073
    gPool3p0_pool0Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0076 : BasePool := (.node gPool3p0_pool0Part0072
    gPool3p0_pool0Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0077 : BasePool := (.node gPool3p0_pool0Part0069
    gPool3p0_pool0Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0078 : BasePool := (.leaf ⟨((-2465, -4118, -5626), (4930,
    -5249, 1682), (-4930, -3190, 4495)), 2,
    6, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0079 : BasePool := (.leaf ⟨((4495, -4930, 3190), (-3190,
    -5423, -3886), (4930, 986, -5423)), 3, 6, 3,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0080 : BasePool := (.node gPool3p0_pool0Part0078
    gPool3p0_pool0Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0081 : BasePool := (.leaf ⟨((-2465, -986, -6902), (-6670,
    2465, 2030), (2030, 6902, -1711)), 1, 6, 2,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0082 : BasePool := (.leaf ⟨((-5713, -4466, -1450), (-4234,
    5887, -1450), (2030, -290, -7105)), 3, 4, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0083 : BasePool := (.node gPool3p0_pool0Part0081
    gPool3p0_pool0Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0084 : BasePool := (.node gPool3p0_pool0Part0080
    gPool3p0_pool0Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0085 : BasePool := (.leaf ⟨((5887, -4466, 290), (4234,
    5713,
    2030), (-1450, -1450, 7105)), 2, 4,
    12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0086 : BasePool := (.leaf ⟨((5887, 4234, -1450), (4466,
    -5713,
    1450), (-290, -2030, -7105)), 2, 4, 16,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0087 : BasePool := (.node gPool3p0_pool0Part0085
    gPool3p0_pool0Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0088 : BasePool := (.leaf ⟨((5355, 4896, -1428), (-4080,
    5355,
    3060), (3060, -1428, 6579)), 0, 6, 0,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0089 : BasePool := (.leaf ⟨((1615, 1870, 6970), (-782,
    -7055,
    2074), (7174, -1190, -1343)), 1, 2, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0090 : BasePool := (.node gPool3p0_pool0Part0088
    gPool3p0_pool0Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0091 : BasePool := (.node gPool3p0_pool0Part0087
    gPool3p0_pool0Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0092 : BasePool := (.node gPool3p0_pool0Part0084
    gPool3p0_pool0Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0093 : BasePool := (.node gPool3p0_pool0Part0077
    gPool3p0_pool0Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0094 : BasePool := (.leaf ⟨((-7055, 1870, -1190), (-782,
    1615,
    7174), (2074, 6970,
    -1343)), 1, 2, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0095 : BasePool := (.leaf ⟨((-4913, -5270, 1666), (-5066,
    5185, 1462), (-2210, -170,
    -7055)), 1, 2, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0096 : BasePool := (.node gPool3p0_pool0Part0094
    gPool3p0_pool0Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0097 : BasePool := (.leaf ⟨((-4369, 2210, -5542), (-5950,
    -1105, 4250), (442,
    6970, 2431)), 1, 2, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0098 : BasePool := (.leaf ⟨((-6239, -2210, 3298), (-1870,
    7055, 1190), (-3502, 170,
    -6511)), 1, 2, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0099 : BasePool := (.node gPool3p0_pool0Part0097
    gPool3p0_pool0Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0100 : BasePool := (.node gPool3p0_pool0Part0096
    gPool3p0_pool0Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0101 : BasePool := (.leaf ⟨((1105, 6970, -2210), (-4522,
    -1105, -5746),
    (-5746, 2210, 4097)), 1, 2, 0, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0102 : BasePool := (.leaf ⟨((6511, -1190, 3298), (-170,
    -7055,
    -2210), (3502,
    1870, -6239)), 1, 2, 0, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0103 : BasePool := (.node gPool3p0_pool0Part0101
    gPool3p0_pool0Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0104 : BasePool := (.leaf ⟨((-2975, -3230, -5950), (-6562,
    2975, 1666),
    (1666, 5950, -4063)), 2, 3, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0105 : BasePool := (.leaf ⟨((-7055, 782, 2074), (-1870,
    1615,
    -6970), (-1190,
    -7174, -1343)), 3, 6, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0106 : BasePool := (.node gPool3p0_pool0Part0104
    gPool3p0_pool0Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0107 : BasePool := (.node gPool3p0_pool0Part0103
    gPool3p0_pool0Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0108 : BasePool := (.node gPool3p0_pool0Part0100
    gPool3p0_pool0Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0109 : BasePool := (.leaf ⟨((-2975, -6698, -986), (5270,
    -1615, -4930), (4250, -2686, 5423)), 1, 6, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0110 : BasePool := (.leaf ⟨((7055, 1190, -1870), (170,
    -6511,
    -3502), (-2210, 3298, -6239)), 1, 6, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0111 : BasePool := (.node gPool3p0_pool0Part0109
    gPool3p0_pool0Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0112 : BasePool := (.leaf ⟨((2431, 5542, 4250), (442, 4369,
    -5950), (-6970, 2210, 1105)), 2, 4, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0113 : BasePool := (.leaf ⟨((2737, 1190, 6766), (3434,
    -6545,
    -238),
    (5950, 3230, -2975)), 3, 2, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0114 : BasePool := (.node gPool3p0_pool0Part0112
    gPool3p0_pool0Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0115 : BasePool := (.node gPool3p0_pool0Part0111
    gPool3p0_pool0Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0116 : BasePool := (.leaf ⟨((3247, 4454, 4930), (-5270,
    -1615,
    4930), (4046, -5678, 2465)), 3, 4, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0117 : BasePool := (.leaf ⟨((6915, -2520, -720), (2520,
    5835,
    3780),
    (-720, -3780, 6315)), 0, 0, 11, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0118 : BasePool := (.node gPool3p0_pool0Part0116
    gPool3p0_pool0Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0119 : BasePool := (.leaf ⟨((-3285, -4080, -5220), (6480,
    -765,
    -3480), (1380, -6120, 3915)), 0, 0, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0120 : BasePool := (.leaf ⟨((4725, 5100, 2520), (-4500,
    5355,
    -2400),
    (-3480, 0, 6525)), 0, 0, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0121 : BasePool := (.node gPool3p0_pool0Part0119
    gPool3p0_pool0Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0122 : BasePool := (.node gPool3p0_pool0Part0118
    gPool3p0_pool0Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0123 : BasePool := (.node gPool3p0_pool0Part0115
    gPool3p0_pool0Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0124 : BasePool := (.node gPool3p0_pool0Part0108
    gPool3p0_pool0Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0125 : BasePool := (.node gPool3p0_pool0Part0093
    gPool3p0_pool0Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0126 : BasePool := (.node gPool3p0_pool0Part0062
    gPool3p0_pool0Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0127 : BasePool := (.leaf ⟨((-1035, -6120, -4020), (7320,
    -765, -720), (180, -4080, 6165)), 0, 0, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0128 : BasePool := (.leaf ⟨((4725, -5100, 2520), (4500,
    5355,
    2400), (-3480, 0, 6525)), 0, 0, 2, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0129 : BasePool := (.node gPool3p0_pool0Part0127
    gPool3p0_pool0Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0130 : BasePool := (.leaf ⟨((-1485, -3780, -6180), (4620,
    4365, -3780), (5580, -4620, 1485)), 0, 0, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0131 : BasePool := (.leaf ⟨((6239, -1870, -3502), (2210,
    7055,
    170), (3298, -1190, 6511)), 1, 3, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0132 : BasePool := (.node gPool3p0_pool0Part0130
    gPool3p0_pool0Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0133 : BasePool := (.node gPool3p0_pool0Part0129
    gPool3p0_pool0Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0134 : BasePool := (.leaf ⟨((2431, 4250, 5542), (-6970,
    1105,
    2210), (442, -5950, 4369)), 3, 3, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0135 : BasePool := (.leaf ⟨((-6645, 3060, 1080), (180,
    2805,
    -6840), (-3240, -6120, -2595)), 0, 0, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0136 : BasePool := (.node gPool3p0_pool0Part0134
    gPool3p0_pool0Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0137 : BasePool := (.leaf ⟨((-7155, 1860, 180), (-180,
    -1395,
    7260), (1860, 7020, 1395)), 0, 0, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0138 : BasePool := (.leaf ⟨((1485, 5580, 4620), (-6180,
    -1485,
    3780), (3780, -4620, 4365)), 0, 0, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0139 : BasePool := (.node gPool3p0_pool0Part0137
    gPool3p0_pool0Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0140 : BasePool := (.node gPool3p0_pool0Part0136
    gPool3p0_pool0Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0141 : BasePool := (.node gPool3p0_pool0Part0133
    gPool3p0_pool0Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0142 : BasePool := (.leaf ⟨((5355, 5100, 0), (-4500, 4725,
    3480), (2400, -2520, 6525)), 0, 0, 10,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0143 : BasePool := (.leaf ⟨((-1245, -2520, -6840), (6840,
    1995, -1980), (2520, -6660, 1995)), 0, 0, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0144 : BasePool := (.node gPool3p0_pool0Part0142
    gPool3p0_pool0Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0145 : BasePool := (.leaf ⟨((-2805, -6120, -3060), (-6840,
    2595, 1080), (180, 3240, -6645)), 0, 0, 12,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0146 : BasePool := (.leaf ⟨((-7327, 170, 986), (986, 2465,
    6902), (-170, 6970, -2465)), 1, 3, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0147 : BasePool := (.node gPool3p0_pool0Part0145
    gPool3p0_pool0Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0148 : BasePool := (.node gPool3p0_pool0Part0144
    gPool3p0_pool0Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0149 : BasePool := (.leaf ⟨((1615, 5270, 4930), (-6698,
    2975,
    -986), (-2686, -4250, 5423)), 3, 3,
    0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0150 : BasePool := (.leaf ⟨((6511, 170, 3502), (1190,
    -7055,
    -1870), (3298, 2210, -6239)), 3, 3, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0151 : BasePool := (.node gPool3p0_pool0Part0149
    gPool3p0_pool0Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0152 : BasePool := (.leaf ⟨((3915, 6180, 1080), (-5220,
    3915,
    -3480), (-3480, 1080, 6435)), 0, 0, 5, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0153 : BasePool := (.leaf ⟨((-1035, -7320, 180), (-6120,
    765,
    -4080), (4020, -720, -6165)), 0, 0, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0154 : BasePool := (.node gPool3p0_pool0Part0152
    gPool3p0_pool0Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0155 : BasePool := (.node gPool3p0_pool0Part0151
    gPool3p0_pool0Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0156 : BasePool := (.node gPool3p0_pool0Part0148
    gPool3p0_pool0Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0157 : BasePool := (.node gPool3p0_pool0Part0141
    gPool3p0_pool0Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0158 : BasePool := (.leaf ⟨((-7155, -1860, 180), (180,
    -1395,
    -7260), (1860, -7020,
    1395)), 0, 0, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0159 : BasePool := (.leaf ⟨((5355, 0, 5100), (-2400, 6525,
    2520), (-4500, -3480, 4725)), 0,
    0, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0160 : BasePool := (.node gPool3p0_pool0Part0158
    gPool3p0_pool0Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0161 : BasePool := (.leaf ⟨((-5235, 5220, 180), (180, 435,
    -7380), (-5220, -5220, -435)), 0,
    0, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0162 : BasePool := (.leaf ⟨((3915, -3480, 5220), (-1080,
    -6435, -3480), (6180, 1080, -3915)), 0, 0,
    12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0163 : BasePool := (.node gPool3p0_pool0Part0161
    gPool3p0_pool0Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0164 : BasePool := (.node gPool3p0_pool0Part0160
    gPool3p0_pool0Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0165 : BasePool := (.leaf ⟨((4275, 1980, 5700), (-4020,
    -4275,
    4500), (4500, -5700,
    -1395)), 0, 0, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0166 : BasePool := (.leaf ⟨((2805, 180, 6840), (3060,
    -6645,
    -1080), (6120, 3240,
    -2595)), 0, 0, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0167 : BasePool := (.node gPool3p0_pool0Part0165
    gPool3p0_pool0Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0168 : BasePool := (.leaf ⟨((405, 6720, 3060), (-5760,
    2205,
    -4080), (-4620,
    -2160, 5355)), 0, 0, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0169 : BasePool := (.leaf ⟨((405, -240, -7380), (-6480,
    -3555,
    -240), (-3540, 6480,
    -405)), 0, 0, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0170 : BasePool := (.node gPool3p0_pool0Part0168
    gPool3p0_pool0Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0171 : BasePool := (.node gPool3p0_pool0Part0167
    gPool3p0_pool0Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0172 : BasePool := (.node gPool3p0_pool0Part0164
    gPool3p0_pool0Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0173 : BasePool := (.leaf ⟨((4725, -3480, 4500), (2520,
    6525,
    2400),
    (-5100, 0, 5355)), 0, 0, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0174 : BasePool := (.leaf ⟨((-6645, -180, 3240), (3060,
    -2805,
    6120), (1080,
    6840, 2595)), 0, 0, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0175 : BasePool := (.node gPool3p0_pool0Part0173
    gPool3p0_pool0Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0176 : BasePool := (.leaf ⟨((7155, -1260, -1380), (1380,
    7245,
    540), (1260,
    -780, 7245)), 0, 0, 11, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0177 : BasePool := (.leaf ⟨((-6435, -1080, -3480), (-3480,
    3915, 5220), (1080, 6180,
    -3915)), 0, 0, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0178 : BasePool := (.node gPool3p0_pool0Part0176
    gPool3p0_pool0Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0179 : BasePool := (.node gPool3p0_pool0Part0175
    gPool3p0_pool0Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0180 : BasePool := (.leaf ⟨((5835, 2520, -3780), (-2520,
    6915,
    720),
    (3780, 720, 6315)), 0, 0, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0181 : BasePool := (.leaf ⟨((-765, -6480, -3480), (4080,
    -3285, 5220), (-6120,
    -1380, 3915)), 0, 0, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0182 : BasePool := (.node gPool3p0_pool0Part0180
    gPool3p0_pool0Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0183 : BasePool := (.leaf ⟨((7125, 1980, 0), (-1980, 7125,
    0),
    (0, 0,
    7395)), 0, 0, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0184 : BasePool := (.leaf ⟨((6315, 3780, 720), (-3780,
    5835,
    2520), (720, -2520, 6915)), 0,
    0, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0185 : BasePool := (.node gPool3p0_pool0Part0183
    gPool3p0_pool0Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0186 : BasePool := (.node gPool3p0_pool0Part0182
    gPool3p0_pool0Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0187 : BasePool := (.node gPool3p0_pool0Part0179
    gPool3p0_pool0Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0188 : BasePool := (.node gPool3p0_pool0Part0172
    gPool3p0_pool0Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0189 : BasePool := (.node gPool3p0_pool0Part0157
    gPool3p0_pool0Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0190 : BasePool := (.leaf ⟨((765, -6120, -4080), (-7320,
    -1035, 180), (-720, 4020, -6165)), 0, 0, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0191 : BasePool := (.leaf ⟨((-5355, -2400, -4500), (0,
    -6525,
    3480), (-5100, 2520, 4725)), 0, 0, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0192 : BasePool := (.node gPool3p0_pool0Part0190
    gPool3p0_pool0Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0193 : BasePool := (.leaf ⟨((765, 6120, 4080), (7320,
    -1035,
    180), (720, 4020, -6165)), 0, 0, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0194 : BasePool := (.leaf ⟨((4275, 5700, -1980), (4500,
    -1395,
    5700),
    (4020, -4500, -4275)), 0, 0, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0195 : BasePool := (.node gPool3p0_pool0Part0193
    gPool3p0_pool0Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0196 : BasePool := (.node gPool3p0_pool0Part0192
    gPool3p0_pool0Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0197 : BasePool := (.leaf ⟨((3075, 6480, -1800), (6480,
    -2325, 2700), (1800, -2700, -6645)), 0, 0, 16, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0198 : BasePool := (.leaf ⟨((5355, -4620, 2160), (3060,
    405,
    -6720), (4080, 5760, 2205)), 0, 0, 17, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0199 : BasePool := (.node gPool3p0_pool0Part0197
    gPool3p0_pool0Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0200 : BasePool := (.leaf ⟨((-5235, -180, 5220), (5220,
    -435,
    5220), (180, 7380, 435)), 0, 0, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0201 : BasePool := (.leaf ⟨((5355, -2160, 4620), (4080,
    -2205,
    -5760),
    (3060, 6720, -405)), 0, 0, 18, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0202 : BasePool := (.node gPool3p0_pool0Part0200
    gPool3p0_pool0Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0203 : BasePool := (.node gPool3p0_pool0Part0199
    gPool3p0_pool0Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0204 : BasePool := (.node gPool3p0_pool0Part0196
    gPool3p0_pool0Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0205 : BasePool := (.leaf ⟨((6915, 720, -2520), (720,
    6315, 3780), (2520, -3780, 5835)), 0, 0, 15, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0206 : BasePool := (.leaf ⟨((-1395, 180, -7260), (-1860,
    -7155,
    180), (-7020, 1860, 1395)), 0, 0, 15, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0207 : BasePool := (.node gPool3p0_pool0Part0205
    gPool3p0_pool0Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0208 : BasePool := (.leaf ⟨((6335, 1670, -3430), (2030,
    -7105,
    290), (-3230, -1190, -6545)), 1, 0, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0209 : BasePool := (.leaf ⟨((-6895, 2330, 1310), (1870,
    1615,
    6970),
    (1910, 6830, -2095)), 1, 0, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0210 : BasePool := (.node gPool3p0_pool0Part0208
    gPool3p0_pool0Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0211 : BasePool := (.node gPool3p0_pool0Part0207
    gPool3p0_pool0Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0212 : BasePool := (.leaf ⟨((6815, -70, 2870), (2030, 5345,
    -4690), (-2030, 5110, 4945)), 1, 0, 11, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0213 : BasePool := (.leaf ⟨((-4495, 1370, -5710), (2030,
    -6385,
    -3130), (-5510, -3470, 3505)), 1, 0, 12, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0214 : BasePool := (.node gPool3p0_pool0Part0212
    gPool3p0_pool0Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0215 : BasePool := (.leaf ⟨((-7055, 1930, 1090), (1870,
    7135, -530), (-1190, -230, -7295)), 1, 0, 18, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0216 : BasePool := (.leaf ⟨((-6895, 2330, -1310), (1870,
    1615,
    -6970), (-1910, -6830, -2095)), 2, 0, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0217 : BasePool := (.node gPool3p0_pool0Part0215
    gPool3p0_pool0Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0218 : BasePool := (.node gPool3p0_pool0Part0214
    gPool3p0_pool0Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0219 : BasePool := (.node gPool3p0_pool0Part0211
    gPool3p0_pool0Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0220 : BasePool := (.node gPool3p0_pool0Part0204
    gPool3p0_pool0Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0221 : BasePool := (.leaf ⟨((5425,
    4270, -2650), (3850, -1025, 6230), (3230, -5950, -2975)), 2, 0, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0222 : BasePool := (.leaf ⟨((-7105, 290,
    -2030), (1190, 6545, -3230), (1670, -3430, -6335)), 2, 0, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0223 : BasePool := (.node gPool3p0_pool0Part0221
    gPool3p0_pool0Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0224 : BasePool := (.leaf ⟨((-3295,
    -6530, -1090), (-3670, 2815, -5770), (5510, -2030, -4495)), 3, 0, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0225 : BasePool := (.leaf ⟨((4495,
    5510, -2030), (-1090, 3295, 6530), (5770, -3670, 2815)), 3, 0, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0226 : BasePool := (.node gPool3p0_pool0Part0224
    gPool3p0_pool0Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0227 : BasePool := (.node gPool3p0_pool0Part0223
    gPool3p0_pool0Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0228 : BasePool := (.leaf ⟨((-4625, -5770, -50), (2350,
    -1825,
    -6770), (5270, -4250, 2975)), 3, 0, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0229 : BasePool := (.leaf ⟨((6385, 3470, -1370), (3130,
    -3505,
    5710), (2030, -5510, -4495)), 3, 0, 16, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0230 : BasePool := (.node gPool3p0_pool0Part0228
    gPool3p0_pool0Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0231 : BasePool := (.leaf ⟨((3075, -1800, 6480), (1800,
    -6645,
    -2700), (6480, 2700, -2325)), 0, 0, 14, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0232 : BasePool := (.leaf ⟨((-145, 6050, 4250), (1450,
    -4145,
    5950), (7250, 950, -1105)), 1, 0, 4, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0233 : BasePool := (.node gPool3p0_pool0Part0231
    gPool3p0_pool0Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0234 : BasePool := (.node gPool3p0_pool0Part0230
    gPool3p0_pool0Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0235 : BasePool := (.node gPool3p0_pool0Part0227
    gPool3p0_pool0Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0236 : BasePool := (.leaf ⟨((6545, -1870, -2890), (-2570,
    -6785, -1430), (-2290, 2270, -6655)), 1,
    0, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0237 : BasePool := (.leaf ⟨((2095, -2570, 6610), (5230,
    5215,
    370), (-4790, 4570, 3295)), 1, 0, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0238 : BasePool := (.node gPool3p0_pool0Part0236
    gPool3p0_pool0Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0239 : BasePool := (.leaf ⟨((-145, -6670, -3190), (-7370,
    385,
    -470), (590, 3170, -6655)), 1, 0, 6, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0240 : BasePool := (.leaf ⟨((-7105, 1610, -1270), (-290,
    3745,
    6370), (2030, 6170, -3535)), 1, 0, 6, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0241 : BasePool := (.node gPool3p0_pool0Part0239
    gPool3p0_pool0Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0242 : BasePool := (.node gPool3p0_pool0Part0238
    gPool3p0_pool0Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0243 : BasePool := (.leaf ⟨((-2975, -4250, -5270), (-3730,
    -3775, 5150), (-5650, 4730, -625)), 1,
    0, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0244 : BasePool := (.leaf ⟨((5615, 4130, -2470), (-2630,
    -545,
    -6890), (-4030, 6110, 1055)), 1, 0, 10,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0245 : BasePool := (.node gPool3p0_pool0Part0243
    gPool3p0_pool0Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0246 : BasePool := (.leaf ⟨((-3775, 4730, -4250), (5150,
    -625,
    -5270), (-3730, -5650, -2975)), 2, 0,
    1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0247 : BasePool := (.leaf ⟨((2975, 3230, 5950), (-6650,
    175,
    3230), (1270, -6650, 2975)), 2, 0, 4,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0248 : BasePool := (.node gPool3p0_pool0Part0246
    gPool3p0_pool0Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0249 : BasePool := (.node gPool3p0_pool0Part0245
    gPool3p0_pool0Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0250 : BasePool := (.node gPool3p0_pool0Part0242
    gPool3p0_pool0Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0251 : BasePool := (.node gPool3p0_pool0Part0235
    gPool3p0_pool0Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0252 : BasePool := (.node gPool3p0_pool0Part0220
    gPool3p0_pool0Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0253 : BasePool := (.node gPool3p0_pool0Part0189
    gPool3p0_pool0Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0254 : BasePool := (.node gPool3p0_pool0Part0126
    gPool3p0_pool0Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0255 : BasePool := (.leaf ⟨((335, -7030, -2270),
    (3970, -1745, 5990), (-6230, -1490, 3695)), 2, 0, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0256 : BasePool := (.leaf ⟨((-5105, -4310, 3170),
    (-4990, 2255, -4970), (1930, -5570, -4465)), 2, 0, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0257 : BasePool := (.node gPool3p0_pool0Part0255
    gPool3p0_pool0Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0258 : BasePool := (.leaf ⟨((-4655, -5510,
    -1630), (-2290, -145, 7030), (-5270, 4930, -1615)), 2, 0, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0259 : BasePool := (.leaf ⟨((-6895, 1310,
    -2330), (1910, -2095, -6830), (-1870, -6970, 1615)), 2, 0, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0260 : BasePool := (.node gPool3p0_pool0Part0258
    gPool3p0_pool0Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0261 : BasePool := (.node gPool3p0_pool0Part0257
    gPool3p0_pool0Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0262 : BasePool := (.leaf ⟨((6545, 1190, -3230), (-3010,
    5345,
    -4130), (1670, 4970, 5215)), 2, 0, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0263 : BasePool := (.leaf ⟨((-6655, 2270, 2290), (-1430,
    -6785, 2570), (2890, 1870, 6545)), 2, 0, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0264 : BasePool := (.node gPool3p0_pool0Part0262
    gPool3p0_pool0Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0265 : BasePool := (.leaf ⟨((-1105, 950, -7250), (5950,
    -4145,
    -1450), (-4250, -6050, -145)), 2, 0, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0266 : BasePool := (.leaf ⟨((-3695, -4090, 4930), (-5410,
    -1055, -4930), (3430, -6070, -2465)), 3, 0, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0267 : BasePool := (.node gPool3p0_pool0Part0265
    gPool3p0_pool0Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0268 : BasePool := (.node gPool3p0_pool0Part0264
    gPool3p0_pool0Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0269 : BasePool := (.node gPool3p0_pool0Part0261
    gPool3p0_pool0Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0270 : BasePool := (.leaf ⟨((1105, 4250, 5950), (3250,
    5105,
    -4250), (-6550, 3250, -1105)),
    3, 0, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0271 : BasePool := (.leaf ⟨((2975, 5950, 3230), (1270,
    2975,
    -6650), (-6650, 3230, 175)), 3, 0, 3,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0272 : BasePool := (.node gPool3p0_pool0Part0270
    gPool3p0_pool0Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0273 : BasePool := (.leaf ⟨((5665, -1870, -4370), (470,
    -6545,
    3410), (-4730, -2890, -4895)), 3, 0,
    3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0274 : BasePool := (.leaf ⟨((-6145, -2210, 3470), (-3290,
    -1105, -6530), (2470, -6970, -65)), 3, 0, 3,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0275 : BasePool := (.node gPool3p0_pool0Part0273
    gPool3p0_pool0Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0276 : BasePool := (.node gPool3p0_pool0Part0272
    gPool3p0_pool0Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0277 : BasePool := (.leaf ⟨((-2575, -4550, -5230), (-2270,
    5825, -3950), (6550, 230,
    -3425)), 3, 0, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0278 : BasePool := (.leaf ⟨((-6415, 3430, -1330), (-1330,
    -4655, -5590), (-3430, -4610,
    4655)), 3, 0, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0279 : BasePool := (.node gPool3p0_pool0Part0277
    gPool3p0_pool0Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0280 : BasePool := (.leaf ⟨((7295, 670, 1010), (70, -6385,
    3730), (1210, -3670,
    -6305)), 3, 0, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0281 : BasePool := (.leaf ⟨((2465, 6970, 170), (-2030, 545,
    7090), (6670, -2410, 2095)),
    3, 0, 5, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0282 : BasePool := (.node gPool3p0_pool0Part0280
    gPool3p0_pool0Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0283 : BasePool := (.node gPool3p0_pool0Part0279
    gPool3p0_pool0Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0284 : BasePool := (.node gPool3p0_pool0Part0276
    gPool3p0_pool0Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0285 : BasePool := (.node gPool3p0_pool0Part0269
    gPool3p0_pool0Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0286 : BasePool := (.leaf ⟨((-5185, 4930, -1870), (2630,
    145,
    -6910), (-4570, -5510, -1855)), 3, 0, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0287 : BasePool := (.leaf ⟨((-545, 2030, 7090), (-6970,
    -2465,
    170),
    (2410, -6670, 2095)), 3, 0, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0288 : BasePool := (.node gPool3p0_pool0Part0286
    gPool3p0_pool0Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0289 : BasePool := (.leaf ⟨((6385, -70, 3730), (-670,
    -7295,
    1010),
    (3670, -1210, -6305)), 3, 0, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0290 : BasePool := (.leaf ⟨((7295, 1210, -70), (1010,
    -6305,
    -3730), (-670,
    3670, -6385)), 3, 0, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0291 : BasePool := (.node gPool3p0_pool0Part0289
    gPool3p0_pool0Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0292 : BasePool := (.node gPool3p0_pool0Part0288
    gPool3p0_pool0Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0293 : BasePool := (.leaf ⟨((-6305, -3670, 1210), (-3730,
    6385,
    -70), (-1010, -670, -7295)), 3, 0, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0294 : BasePool := (.leaf ⟨((-5455, 3130, 3890), (-4930,
    -2465,
    -4930), (-790, -6230, 3905)), 3, 0, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0295 : BasePool := (.node gPool3p0_pool0Part0293
    gPool3p0_pool0Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0296 : BasePool := (.leaf ⟨((7055, -1190, -1870), (-1090,
    -7295, 530), (-1930, -230, -7135)), 3, 0, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0297 : BasePool := (.leaf ⟨((-6785, 2570, -1430), (1870,
    6545,
    2890), (2270, 2290, -6655)), 3, 0, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0298 : BasePool := (.node gPool3p0_pool0Part0296
    gPool3p0_pool0Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0299 : BasePool := (.node gPool3p0_pool0Part0295
    gPool3p0_pool0Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0300 : BasePool := (.node gPool3p0_pool0Part0292
    gPool3p0_pool0Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0301 : BasePool := (.leaf ⟨((3295, 4790,
    4570), (-6610, 2095, 2570), (370, -5230, 5215)), 3, 0, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0302 : BasePool := (.leaf ⟨((6895, -2650, -350),
    (-350, -1855, 7150), (-2650, -6650, -1855)), 3, 0, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0303 : BasePool := (.node gPool3p0_pool0Part0301
    gPool3p0_pool0Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0304 : BasePool := (.leaf ⟨((-3285, -5220,
    -4080), (6012, -435, -4284), (2784, -5220, 4437)), 0, 2, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0305 : BasePool := (.leaf ⟨((5397, 1260, 4896),
    (396, -7245, 1428), (5040, -780, -5355)), 0, 2, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0306 : BasePool := (.node gPool3p0_pool0Part0304
    gPool3p0_pool0Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0307 : BasePool := (.node gPool3p0_pool0Part0303
    gPool3p0_pool0Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0308 : BasePool := (.leaf ⟨((6165, 4080,
    -180), (3648, -5355, 3564), (1836, -3060, -6477)), 0, 2, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0309 : BasePool := (.leaf ⟨((-5931, -4080, 1692),
    (2400, -5355, -4500), (3708, -3060, 5619)), 0, 2, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0310 : BasePool := (.node gPool3p0_pool0Part0308
    gPool3p0_pool0Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0311 : BasePool := (.leaf ⟨((-5133, 3060,
    4356), (1044, -5355, 4992), (5220, 4080, 3285)), 0, 2, 3, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0312 : BasePool := (.leaf ⟨((-2763, -6840, 516),
    (3816, -1995, -6012), (5700, -1980, 4275)), 0, 2, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0313 : BasePool := (.node gPool3p0_pool0Part0311
    gPool3p0_pool0Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0314 : BasePool := (.node gPool3p0_pool0Part0310
    gPool3p0_pool0Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0315 : BasePool := (.node gPool3p0_pool0Part0307
    gPool3p0_pool0Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0316 : BasePool := (.node gPool3p0_pool0Part0300
    gPool3p0_pool0Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0317 : BasePool := (.node gPool3p0_pool0Part0285
    gPool3p0_pool0Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0318 : BasePool := (.leaf ⟨((-6579, 3060, 1428), (2700,
    6645,
    -1800), (-2028, -1080, -7029)), 0, 2, 6,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0319 : BasePool := (.leaf ⟨((-3915, -6180, 1080), (348,
    -1485,
    -7236), (6264, -3780, 1077)), 0, 2, 6, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0320 : BasePool := (.node gPool3p0_pool0Part0318
    gPool3p0_pool0Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0321 : BasePool := (.leaf ⟨((-4725, -3480, -4500), (-5592,
    3915, 2844), (1044, 5220, -5133)), 0, 2, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0322 : BasePool := (.leaf ⟨((2133, 720, 7044), (-3456,
    -6315,
    1692), (6180, -3780, -1485)), 0, 2, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0323 : BasePool := (.node gPool3p0_pool0Part0321
    gPool3p0_pool0Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0324 : BasePool := (.node gPool3p0_pool0Part0320
    gPool3p0_pool0Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0325 : BasePool := (.leaf ⟨((4971, -180, -5472), (-1260,
    7155,
    -1380), (5328, 1860, 4779)), 0, 2,
    11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0326 : BasePool := (.leaf ⟨((-3915, 3480, -5220), (-2568,
    4725, 5076), (5724, 4500, -1293)), 0, 2, 12,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0327 : BasePool := (.node gPool3p0_pool0Part0325
    gPool3p0_pool0Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0328 : BasePool := (.leaf ⟨((-2805, 180, -6840), (-6732,
    -1395, 2724), (-1224, 7260, 693)), 0, 2,
    17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0329 : BasePool := (.leaf ⟨((-6477, 180, 3564), (-1836,
    6165,
    -3648), (-3060, -4080, -5355)), 0, 2, 17,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0330 : BasePool := (.node gPool3p0_pool0Part0328
    gPool3p0_pool0Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0331 : BasePool := (.node gPool3p0_pool0Part0327
    gPool3p0_pool0Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0332 : BasePool := (.node gPool3p0_pool0Part0324
    gPool3p0_pool0Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0333 : BasePool := (.leaf ⟨((7029, -1800, 1428), (1080,
    6645,
    3060), (-2028, -2700,
    6579)), 0, 3, 1, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0334 : BasePool := (.leaf ⟨((-6699, 0, 3132), (-2160, 5355,
    -4620), (-2268, -5100, -4851)),
    0, 3, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0335 : BasePool := (.node gPool3p0_pool0Part0333
    gPool3p0_pool0Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0336 : BasePool := (.leaf ⟨((-4221, 0, -6072), (0, -7395,
    0),
    (-6072, 0, 4221)), 0, 3, 3,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0337 : BasePool := (.leaf ⟨((7155, -180, 1860), (972, 6645,
    -3096), (-1596, 3240, 6453)), 0, 3, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0338 : BasePool := (.node gPool3p0_pool0Part0336
    gPool3p0_pool0Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0339 : BasePool := (.node gPool3p0_pool0Part0335
    gPool3p0_pool0Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0340 : BasePool := (.leaf ⟨((-6315, -720, -3780), (-2592,
    6165, 3156), (2844, 4020, -5517)), 0, 3,
    8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0341 : BasePool := (.leaf ⟨((-5781, -180, 4608), (-4500,
    -1395, -5700), (1008, -7260, 981)), 0, 3, 10,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0342 : BasePool := (.node gPool3p0_pool0Part0340
    gPool3p0_pool0Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0343 : BasePool := (.leaf ⟨((-7245, -1380, -540), (132,
    -3285,
    6624), (-1476, 6480, 3243)), 0, 3,
    11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0344 : BasePool := (.leaf ⟨((4275, 4020, 4500), (3372,
    -6165,
    2304), (5004, 720, -5397)), 0, 3, 11,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0345 : BasePool := (.node gPool3p0_pool0Part0343
    gPool3p0_pool0Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0346 : BasePool := (.node gPool3p0_pool0Part0342
    gPool3p0_pool0Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0347 : BasePool := (.node gPool3p0_pool0Part0339
    gPool3p0_pool0Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0348 : BasePool := (.node gPool3p0_pool0Part0332
    gPool3p0_pool0Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0349 : BasePool := (.leaf ⟨((3213, 5916, 3060), (1380,
    -3915,
    6120), (6516,
    -2088, -2805)), 0, 4, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0350 : BasePool := (.leaf ⟨((6165, 180, -4080), (-1836,
    -6477,
    -3060), (-3648, 3564,
    -5355)), 0, 4, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0351 : BasePool := (.node gPool3p0_pool0Part0349
    gPool3p0_pool0Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0352 : BasePool := (.leaf ⟨((-1827, -6264, -3480), (-6840,
    2595, -1080), (2136,
    2952, -6435)), 0, 4, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0353 : BasePool := (.leaf ⟨((6525, -2400, 2520), (-2784,
    -6813, 720), (2088, -1584,
    -6915)), 0, 4, 11, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0354 : BasePool := (.node gPool3p0_pool0Part0352
    gPool3p0_pool0Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0355 : BasePool := (.node gPool3p0_pool0Part0351
    gPool3p0_pool0Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0356 : BasePool := (.leaf ⟨((-3555, 240, -6480), (3696,
    6147,
    -1800),
    (5328, -4104, -3075)), 0, 4, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0357 : BasePool := (.leaf ⟨((51, -5868, -4500), (-6732,
    -1899,
    2400),
    (-3060, 4080, -5355)), 0, 4, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0358 : BasePool := (.node gPool3p0_pool0Part0356
    gPool3p0_pool0Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0359 : BasePool := (.leaf ⟨((6165, -3648, -1836), (4080,
    5355,
    3060), (-180, -3564, 6477)), 0, 6, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0360 : BasePool := (.leaf ⟨((-6915, -936, 2448), (-2520,
    477,
    -6936),
    (720, -7320, -765)), 0, 6, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0361 : BasePool := (.node gPool3p0_pool0Part0359
    gPool3p0_pool0Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0362 : BasePool := (.node gPool3p0_pool0Part0358
    gPool3p0_pool0Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0363 : BasePool := (.node gPool3p0_pool0Part0355
    gPool3p0_pool0Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0364 : BasePool := (.leaf ⟨((3915, 4776, -4068), (3480,
    -5643, -3276), (-5220, -180, -5235)), 0, 6, 10, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0365 : BasePool := (.leaf ⟨((-2595, -2952, -6264), (1080,
    6435, -3480), (6840, -2136, -1827)), 0, 6, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0366 : BasePool := (.node gPool3p0_pool0Part0364
    gPool3p0_pool0Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0367 : BasePool := (.leaf ⟨((-405, 1584, -7212),
    (5760, 4587, 684), (4620, -5580, -1485)), 0, 6, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0368 : BasePool := (.leaf ⟨((-7245, -1380, 540), (-1380,
    5301, -4968), (540, -4968, -5451)), 0, 6, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0369 : BasePool := (.node gPool3p0_pool0Part0367
    gPool3p0_pool0Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0370 : BasePool := (.node gPool3p0_pool0Part0366
    gPool3p0_pool0Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0371 : BasePool := (.leaf ⟨((1395, 7260,
    -180), (-5700, 981, -4608), (-4500, 1008, 5781)), 0, 6, 12, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0372 : BasePool := (.leaf ⟨((5355, 0, 5100),
    (-2160, 6699, 2268), (-4620, -3132, 4851)), 0, 6, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0373 : BasePool := (.node gPool3p0_pool0Part0371
    gPool3p0_pool0Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0374 : BasePool := (.leaf ⟨((2325, 6804, 1728),
    (2700, -2547, 6396), (6480, -1380, -3285)), 0, 6, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0375 : BasePool := (.leaf ⟨((-7245, -1476, -132),
    (-540, 3243, -6624), (1380, -6480, -3285)), 0, 6, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0376 : BasePool := (.node gPool3p0_pool0Part0374
    gPool3p0_pool0Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0377 : BasePool := (.node gPool3p0_pool0Part0373
    gPool3p0_pool0Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0378 : BasePool := (.node gPool3p0_pool0Part0370
    gPool3p0_pool0Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0379 : BasePool := (.node gPool3p0_pool0Part0363
    gPool3p0_pool0Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0380 : BasePool := (.node gPool3p0_pool0Part0348
    gPool3p0_pool0Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0381 : BasePool := (.node gPool3p0_pool0Part0317
    gPool3p0_pool0Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0382 : BasePool := (.leaf ⟨((-7395, 0, 0), (0, 7011, 2352),
    (0, 2352, -7011)), 0, 6, 17, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0383 : BasePool := (.leaf ⟨((1995, 2520, 6660), (-6840,
    -1245,
    2520), (1980, -6840, 1995)), 0, 0, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0384 : BasePool := (.node gPool3p0_pool0Part0382
    gPool3p0_pool0Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0385 : BasePool := (.leaf ⟨((3075, 6480, 1800), (6480,
    -2325,
    -2700), (-1800, 2700, -6645)), 0, 0, 15, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0386 : BasePool := (.leaf ⟨((4495, 3190, 4930), (2590,
    4495,
    -5270), (-5270, 4930, 1615)), 1, 0, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0387 : BasePool := (.node gPool3p0_pool0Part0385
    gPool3p0_pool0Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0388 : BasePool := (.node gPool3p0_pool0Part0384
    gPool3p0_pool0Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0389 : BasePool := (.leaf ⟨((-5185, -4930, -1870), (-2630,
    145, 6910), (-4570, 5510, -1855)), 1, 0, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0390 : BasePool := (.leaf ⟨((6305, -3730, 1010), (-3670,
    -6385, -670), (1210, 70, -7295)), 1, 0, 6, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0391 : BasePool := (.node gPool3p0_pool0Part0389
    gPool3p0_pool0Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0392 : BasePool := (.leaf ⟨((5215, 5230, 370), (-2570,
    2095,
    6610), (4570, -4790, 3295)), 1, 0, 9, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0393 : BasePool := (.leaf ⟨((3695, 5990, 2270), (1490,
    1745,
    -7030), (-6230, 3970, -335)), 1, 0, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0394 : BasePool := (.node gPool3p0_pool0Part0392
    gPool3p0_pool0Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0395 : BasePool := (.node gPool3p0_pool0Part0391
    gPool3p0_pool0Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0396 : BasePool := (.node gPool3p0_pool0Part0388
    gPool3p0_pool0Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0397 : BasePool := (.leaf ⟨((2575, -2270, 6550), (-4550,
    -5825, -230), (5230, -3950, -3425)), 1, 0,
    12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0398 : BasePool := (.leaf ⟨((6385, 70, 3730), (670, -7295,
    -1010), (3670, 1210, -6305)), 1, 0, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0399 : BasePool := (.node gPool3p0_pool0Part0397
    gPool3p0_pool0Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0400 : BasePool := (.leaf ⟨((5185, 3970, -3470), (-5270,
    3745,
    -3590), (-170, 4990, 5455)), 1, 0, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0401 : BasePool := (.leaf ⟨((2975, 6650, -1270), (-3230,
    175,
    -6650), (-5950, 3230, 2975)), 1, 0, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0402 : BasePool := (.node gPool3p0_pool0Part0400
    gPool3p0_pool0Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0403 : BasePool := (.node gPool3p0_pool0Part0399
    gPool3p0_pool0Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0404 : BasePool := (.leaf ⟨((-1615, -7030, -1630), (4930,
    145,
    -5510), (5270, -2290, 4655)), 1, 0,
    17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0405 : BasePool := (.leaf ⟨((4255, -1190, 5930), (-2210,
    -7055, 170), (5630, -1870, -4415)), 2, 0, 2,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0406 : BasePool := (.node gPool3p0_pool0Part0404
    gPool3p0_pool0Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0407 : BasePool := (.leaf ⟨((-7265, 370, -1330), (1370,
    1055,
    -7190), (-170, -7310, -1105)), 2, 0,
    5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0408 : BasePool := (.leaf ⟨((4655, -5590, 1330), (4610,
    4655,
    3430), (-3430, -1330, 6415)), 2, 0, 13,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0409 : BasePool := (.node gPool3p0_pool0Part0407
    gPool3p0_pool0Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0410 : BasePool := (.node gPool3p0_pool0Part0406
    gPool3p0_pool0Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0411 : BasePool := (.node gPool3p0_pool0Part0403
    gPool3p0_pool0Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0412 : BasePool := (.node gPool3p0_pool0Part0396
    gPool3p0_pool0Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0413 : BasePool := (.leaf ⟨((-5375, 4270, 2750), (1850,
    5375,
    -4730),
    (-4730, -2750, -4975)), 2, 0, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0414 : BasePool := (.leaf ⟨((5425, 2650, -4270), (3230,
    2975,
    5950), (3850,
    -6230, 1025)), 2, 0, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0415 : BasePool := (.node gPool3p0_pool0Part0413
    gPool3p0_pool0Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0416 : BasePool := (.leaf ⟨((-4145, 4390, -4270), (3890,
    -2095, -5930),
    (-4730, -5570, -1135)), 2, 0, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0417 : BasePool := (.leaf ⟨((7055, -1870, -1190), (170,
    4415,
    -5930),
    (2210, 5630, 4255)), 2, 0, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0418 : BasePool := (.node gPool3p0_pool0Part0416
    gPool3p0_pool0Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0419 : BasePool := (.node gPool3p0_pool0Part0415
    gPool3p0_pool0Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0420 : BasePool := (.leaf ⟨((-7055, -170, 2210), (1870,
    -4415, 5630), (1190, 5930, 4255)), 2, 0, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0421 : BasePool := (.leaf ⟨((-1855, 1870, -6910), (4570,
    -5185,
    -2630), (-5510, -4930, 145)), 3, 0, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0422 : BasePool := (.node gPool3p0_pool0Part0420
    gPool3p0_pool0Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0423 : BasePool := (.leaf ⟨((4895, 1450, -5350), (2050,
    -7105, -50), (-5150, -1450, -5105)), 3, 0, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0424 : BasePool := (.leaf ⟨((-6655, -470, -3190), (3170,
    385,
    -6670), (590, -7370, -145)), 3, 0, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0425 : BasePool := (.node gPool3p0_pool0Part0423
    gPool3p0_pool0Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0426 : BasePool := (.node gPool3p0_pool0Part0422
    gPool3p0_pool0Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0427 : BasePool := (.node gPool3p0_pool0Part0419
    gPool3p0_pool0Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0428 : BasePool := (.leaf ⟨((7135, -1930,
    -230), (-1870, -7055, 1190), (-530, -1090, -7295)), 3, 0, 5, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0429 : BasePool := (.leaf ⟨((-3505, -5930,
    2690), (-530, -2785, -6830), (6490, -3430, 895)), 3, 0, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0430 : BasePool := (.node gPool3p0_pool0Part0428
    gPool3p0_pool0Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0431 : BasePool := (.leaf ⟨((5215, -370,
    5230), (-4570, 3295, 4790), (-2570, -6610, 2095)), 3, 0, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0432 : BasePool := (.leaf ⟨((6545, -3230,
    1190), (1670, 5215, 4970), (-3010, -4130, 5345)), 3, 0, 13, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0433 : BasePool := (.node gPool3p0_pool0Part0431
    gPool3p0_pool0Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0434 : BasePool := (.node gPool3p0_pool0Part0430
    gPool3p0_pool0Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0435 : BasePool := (.leaf ⟨((6815, 70, 2870), (-2030, 5345,
    4690), (-2030, -5110, 4945)), 3, 0, 13, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0436 : BasePool := (.leaf ⟨((-6545, 1670, 3010), (3230,
    5215,
    4130), (-1190, 4970, -5345)), 3, 0, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0437 : BasePool := (.node gPool3p0_pool0Part0435
    gPool3p0_pool0Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0438 : BasePool := (.leaf ⟨((7055, -2030, 890), (-170,
    2465,
    6970), (-2210, -6670, 2305)), 3, 0, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0439 : BasePool := (.leaf ⟨((-2975, 50, -6770), (-5270,
    4625,
    2350), (4250, 5770, -1825)), 3, 0, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0440 : BasePool := (.node gPool3p0_pool0Part0438
    gPool3p0_pool0Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0441 : BasePool := (.node gPool3p0_pool0Part0437
    gPool3p0_pool0Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0442 : BasePool := (.node gPool3p0_pool0Part0434
    gPool3p0_pool0Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0443 : BasePool := (.node gPool3p0_pool0Part0427
    gPool3p0_pool0Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0444 : BasePool := (.node gPool3p0_pool0Part0412
    gPool3p0_pool0Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0445 : BasePool := (.leaf ⟨((7029, -1800, -1428), (1080,
    6645,
    -3060), (2028, 2700,
    6579)), 0, 2, 1, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0446 : BasePool := (.leaf ⟨((819, 5100, 5292), (780, -5355,
    5040), (7308, 0, -1131)), 0, 2,
    2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0447 : BasePool := (.node gPool3p0_pool0Part0445
    gPool3p0_pool0Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0448 : BasePool := (.leaf ⟨((6909, -2160, 1512), (2160,
    2205,
    -6720), (1512, 6720, 2691)), 0, 2,
    5, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0449 : BasePool := (.leaf ⟨((4149, -5700, 2232), (-1860,
    1395,
    7020), (-5832, -4500, -651)), 0, 2, 6,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0450 : BasePool := (.node gPool3p0_pool0Part0448
    gPool3p0_pool0Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0451 : BasePool := (.node gPool3p0_pool0Part0447
    gPool3p0_pool0Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0452 : BasePool := (.leaf ⟨((3213, 5100, 4284), (5484,
    -4725,
    1512), (3780, 2520, -5835)),
    0, 2, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0453 : BasePool := (.leaf ⟨((-2325, -6480, -2700), (6048,
    -405, -4236), (3564, -3540, 5427)), 0, 2,
    6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0454 : BasePool := (.node gPool3p0_pool0Part0452
    gPool3p0_pool0Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0455 : BasePool := (.leaf ⟨((117, -7320, -1044), (-456,
    1035,
    -7308), (7380, 180, -435)), 0, 2,
    7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0456 : BasePool := (.leaf ⟨((1827, 6840, 2136), (6264,
    -2595,
    2952), (3480, 1080, -6435)), 0, 2, 7,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0457 : BasePool := (.node gPool3p0_pool0Part0455
    gPool3p0_pool0Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0458 : BasePool := (.node gPool3p0_pool0Part0454
    gPool3p0_pool0Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0459 : BasePool := (.node gPool3p0_pool0Part0451
    gPool3p0_pool0Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0460 : BasePool := (.leaf ⟨((6669, 1980, -2508), (-1980,
    -1995, -6840), (-2508,
    6840, -1269)), 0, 2, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0461 : BasePool := (.leaf ⟨((3285, 6480, 1380), (-1728,
    2325,
    -6804), (-6396, 2700,
    2547)), 0, 2, 8, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0462 : BasePool := (.node gPool3p0_pool0Part0460
    gPool3p0_pool0Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0463 : BasePool := (.leaf ⟨((3339, -780, 6552), (780,
    -7245,
    -1260), (6552, 1260,
    -3189)), 0, 2, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0464 : BasePool := (.leaf ⟨((-477, -7320, -936), (6936,
    -765,
    2448), (-2520, -720, 6915)),
    0, 2, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0465 : BasePool := (.node gPool3p0_pool0Part0463
    gPool3p0_pool0Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0466 : BasePool := (.node gPool3p0_pool0Part0462
    gPool3p0_pool0Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0467 : BasePool := (.leaf ⟨((6453, -1860, -3096), (1596,
    7155,
    -972), (3240, 180,
    6645)), 0, 2, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0468 : BasePool := (.leaf ⟨((3213, 5100, 4284), (-84,
    -4725,
    5688), (6660, -2520, -1995)),
    0, 2, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0469 : BasePool := (.node gPool3p0_pool0Part0467
    gPool3p0_pool0Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0470 : BasePool := (.leaf ⟨((-7317, 180, -1056), (-1044,
    435,
    7308), (240, 7380, -405)),
    0, 2, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0471 : BasePool := (.leaf ⟨((6915, -2520, 720), (-2088,
    -6525,
    -2784), (1584, 2400, -6813)), 0, 2,
    12, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0472 : BasePool := (.node gPool3p0_pool0Part0470
    gPool3p0_pool0Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0473 : BasePool := (.node gPool3p0_pool0Part0469
    gPool3p0_pool0Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0474 : BasePool := (.node gPool3p0_pool0Part0466
    gPool3p0_pool0Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0475 : BasePool := (.node gPool3p0_pool0Part0459
    gPool3p0_pool0Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0476 : BasePool := (.leaf ⟨((6453, -3240, -1596), (-3096,
    -6645, 972),
    (-1860, -180, -7155)), 0, 2, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0477 : BasePool := (.leaf ⟨((3189, 1260, 6552), (1260,
    -7245,
    780), (6552,
    780, -3339)), 0, 2, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0478 : BasePool := (.node gPool3p0_pool0Part0476
    gPool3p0_pool0Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0479 : BasePool := (.leaf ⟨((-6477, 3060, -1836), (-1836,
    405,
    7152), (3060,
    6720, 405)), 0, 2, 17, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0480 : BasePool := (.leaf ⟨((-3843, -4080, 4824), (5424,
    765,
    4968), (-3240, 6120,
    2595)), 0, 3, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0481 : BasePool := (.node gPool3p0_pool0Part0479
    gPool3p0_pool0Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0482 : BasePool := (.node gPool3p0_pool0Part0478
    gPool3p0_pool0Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0483 : BasePool := (.leaf ⟨((-4851, -3060, 4668), (5580,
    -2805, 3960),
    (132, 6120, 4149)), 0, 3, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0484 : BasePool := (.leaf ⟨((-6477, -3060, 1836), (3564,
    -5355, 3648), (-180,
    4080, 6165)), 0, 3, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0485 : BasePool := (.node gPool3p0_pool0Part0483
    gPool3p0_pool0Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0486 : BasePool := (.leaf ⟨((3213, 5100, -4284), (5484,
    -4725,
    -1512),
    (-3780, -2520, -5835)), 0, 3, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0487 : BasePool := (.leaf ⟨((-6813, -2400, 1584), (-2784,
    6525, -2088),
    (-720, -2520, -6915)), 0, 3, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0488 : BasePool := (.node gPool3p0_pool0Part0486
    gPool3p0_pool0Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0489 : BasePool := (.node gPool3p0_pool0Part0485
    gPool3p0_pool0Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0490 : BasePool := (.node gPool3p0_pool0Part0482
    gPool3p0_pool0Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0491 : BasePool := (.leaf ⟨((7245, 780, -1260),
    (-1428, 5355, -4896), (396, 5040, 5397)), 0, 3, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0492 : BasePool := (.leaf ⟨((-981, -7260, 1008), (5700,
    -1395, -4500), (4608, 180, 5781)), 0, 3, 9, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0493 : BasePool := (.node gPool3p0_pool0Part0491
    gPool3p0_pool0Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0494 : BasePool := (.leaf ⟨((-7155, 1380, -1260), (348,
    -3915, -6264), (-1836, -6120, 3723)), 0, 3, 10, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0495 : BasePool := (.leaf ⟨((6165, -720, -4020), (-2592,
    -6315, -2844), (-3156, 3780, -5517)), 0, 3, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0496 : BasePool := (.node gPool3p0_pool0Part0494
    gPool3p0_pool0Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0497 : BasePool := (.node gPool3p0_pool0Part0493
    gPool3p0_pool0Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0498 : BasePool := (.leaf ⟨((-4437, 4080,
    -4284), (2784, -3285, -6012), (-5220, -5220, 435)), 0, 3, 12, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0499 : BasePool := (.leaf ⟨((-4275, 1980,
    -5700), (-6012, -1995, 3816), (-516, 6840, 2763)), 0, 3, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0500 : BasePool := (.node gPool3p0_pool0Part0498
    gPool3p0_pool0Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0501 : BasePool := (.leaf ⟨((5931,
    2400, -3708), (4080, -5355, 3060), (-1692, -4500, -5619)), 0, 3, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0502 : BasePool := (.leaf ⟨((5235, 180,
    5220), (-2988, 6165, 2784), (-4284, -4080, 4437)), 0, 3, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0503 : BasePool := (.node gPool3p0_pool0Part0501
    gPool3p0_pool0Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0504 : BasePool := (.node gPool3p0_pool0Part0500
    gPool3p0_pool0Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0505 : BasePool := (.node gPool3p0_pool0Part0497
    gPool3p0_pool0Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0506 : BasePool := (.node gPool3p0_pool0Part0490
    gPool3p0_pool0Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0507 : BasePool := (.node gPool3p0_pool0Part0475
    gPool3p0_pool0Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0508 : BasePool := (.node gPool3p0_pool0Part0444
    gPool3p0_pool0Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0509 : BasePool := (.node gPool3p0_pool0Part0381
    gPool3p0_pool0Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p0_pool0Part0510 : BasePool := (.node gPool3p0_pool0Part0254
    gPool3p0_pool0Part0509)

/-- Generated certificate root. -/
noncomputable def pool0 : BasePool := gPool3p0_pool0Part0510

theorem pool0_ok : poolValid 17 29 dirs17 dirs29 pool0 = true := by
  decide +kernel

end Sun273568.Quad.Geo3
