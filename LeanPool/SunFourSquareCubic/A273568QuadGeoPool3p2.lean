/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable3

/-! # Quad Geo Pool3p2 -/

@[expose] public section

namespace Sun273568.Quad.Geo3
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool2` for the quad geo pool3p2 case. -/
noncomputable abbrev gPool3p2_pool2Part0000 : BasePool := (.leaf ⟨((-4495, 4930, -3190), (-2030,
    2465, 6670), (5510, 4930, -145)), 3, 0, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0001 : BasePool := (.leaf ⟨((6815, -2030, 2030), (2030,
    7105,
    290), (-2030, 290, 7105)), 3, 0, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0002 : BasePool := (.node gPool3p2_pool2Part0000
    gPool3p2_pool2Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0003 : BasePool := (.leaf ⟨((-4437, 0, 5916), (-2784,
    -6525,
    -2088), (5220, -3480, 3915)), 0, 3, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0004 : BasePool := (.leaf ⟨((-6525, 0, -3480), (2784,
    -4437,
    -5220),
    (-2088, -5916, 3915)), 0, 4, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0005 : BasePool := (.node gPool3p2_pool2Part0003
    gPool3p2_pool2Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0006 : BasePool := (.node gPool3p2_pool2Part0002
    gPool3p2_pool2Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0007 : BasePool := (.leaf ⟨((7395, 0, 0), (0, 6699, 3132),
    (0, -3132, 6699)), 0, 5, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0008 : BasePool := (.leaf ⟨((6545, 3230, 1190), (-2890,
    6545,
    -1870), (-1870,
    1190, 7055)), 1, 0, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0009 : BasePool := (.node gPool3p2_pool2Part0007
    gPool3p2_pool2Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0010 : BasePool := (.leaf ⟨((2465, -4930, -4930), (170,
    -5185,
    5270), (-6970,
    -1870, -1615)), 1, 0, 0, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0011 : BasePool := (.leaf ⟨((7055, -1870, -1190), (1190,
    6545,
    -3230), (1870, 2890,
    6545)), 2, 0, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0012 : BasePool := (.node gPool3p2_pool2Part0010
    gPool3p2_pool2Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0013 : BasePool := (.node gPool3p2_pool2Part0009
    gPool3p2_pool2Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0014 : BasePool := (.node gPool3p2_pool2Part0006
    gPool3p2_pool2Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0015 : BasePool := (.leaf ⟨((6545, 3230, -1190), (-2890,
    6545,
    1870), (1870, -1190, 7055)), 2, 0, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0016 : BasePool := (.leaf ⟨((2975, -5950, -3230), (-4250,
    1105,
    -5950), (5270, 4250, -2975)), 2, 0, 0, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0017 : BasePool := (.node gPool3p2_pool2Part0015
    gPool3p2_pool2Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0018 : BasePool := (.leaf ⟨((1105, -5950, -4250), (4250,
    -2975, 5270), (-5950, -3230, 2975)), 3, 0, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0019 : BasePool := (.leaf ⟨((6545, 2890, -1870), (-3230,
    6545,
    -1190), (1190, 1870, 7055)), 3, 0, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0020 : BasePool := (.node gPool3p2_pool2Part0018
    gPool3p2_pool2Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0021 : BasePool := (.node gPool3p2_pool2Part0017
    gPool3p2_pool2Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0022 : BasePool := (.leaf ⟨((6545, 1870, -2890),
    (-1190, 7055, 1870), (3230, -1190, 6545)), 3, 0, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0023 : BasePool := (.leaf ⟨((3213, 4284, -5100), (-5916,
    4437, 0), (3060, 4080, 5355)), 0, 1, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0024 : BasePool := (.node gPool3p2_pool2Part0022
    gPool3p2_pool2Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0025 : BasePool := (.leaf ⟨((-4437, 4284, 4080), (-5916,
    -3213, -3060), (0, -5100, 5355)), 0, 1, 0, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0026 : BasePool := (.leaf ⟨((-765, -408, 7344), (6120,
    -4131,
    408), (4080, 6120, 765)), 0, 6, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0027 : BasePool := (.node gPool3p2_pool2Part0025
    gPool3p2_pool2Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0028 : BasePool := (.node gPool3p2_pool2Part0024
    gPool3p2_pool2Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0029 : BasePool := (.node gPool3p2_pool2Part0021
    gPool3p2_pool2Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0030 : BasePool := (.node gPool3p2_pool2Part0014
    gPool3p2_pool2Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0031 : BasePool := (.leaf ⟨((-2805,
    -3060, 6120), (6732, -51, 3060), (-1224, 6732, 2805)), 0, 4, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0032 : BasePool := (.leaf ⟨((2805, -1224,
    -6732), (6120, -2805, 3060), (-3060, -6732, -51)), 0, 5, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0033 : BasePool := (.node gPool3p2_pool2Part0031
    gPool3p2_pool2Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0034 : BasePool := (.leaf ⟨((-5355,
    -3060, -4080), (5100, -3213, -4284), (0, -5916, 4437)), 0, 5, 0, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0035 : BasePool := (.leaf ⟨((6699, 0,
    3132), (0, 7395, 0), (-3132, 0, 6699)), 0, 2, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0036 : BasePool := (.node gPool3p2_pool2Part0034
    gPool3p2_pool2Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0037 : BasePool := (.node gPool3p2_pool2Part0033
    gPool3p2_pool2Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0038 : BasePool := (.leaf ⟨((-4437, 4080,
    -4284), (0, 5355, 5100), (5916, 3060, -3213)), 0, 3, 0, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0039 : BasePool := (.leaf ⟨((5355, 1428, -4896),
    (3060, -6579, 1428), (-4080, -3060, -5355)), 0, 5, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0040 : BasePool := (.node gPool3p2_pool2Part0038
    gPool3p2_pool2Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0041 : BasePool := (.leaf ⟨((-6477, 1836,
    -3060), (1836, -3723, -6120), (-3060, -6120, 2805)), 0, 4, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0042 : BasePool := (.leaf ⟨((-765, 408, 7344),
    (-6120, -4131, -408), (4080, -6120, 765)), 0, 5, 0, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0043 : BasePool := (.node gPool3p2_pool2Part0041
    gPool3p2_pool2Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0044 : BasePool := (.node gPool3p2_pool2Part0040
    gPool3p2_pool2Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0045 : BasePool := (.node gPool3p2_pool2Part0037
    gPool3p2_pool2Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0046 : BasePool := (.leaf ⟨((5423, 4930, -986), (-1450,
    145,
    -7250), (-4814, 5510, 1073)), 4, 2, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0047 : BasePool := (.leaf ⟨((-5249,
    -4930, 1682), (4118, -2465, 5626), (-3190, 4930, 4495)), 4, 3, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0048 : BasePool := (.node gPool3p2_pool2Part0046
    gPool3p2_pool2Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0049 : BasePool := (.leaf ⟨((5713,
    2030, -4234), (1450, -7105, -1450), (-4466, 290, -5887)), 4, 3, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0050 : BasePool := (.leaf ⟨((-2465, 986,
    6902), (2030, 7105, -290), (-6670, 1798, -2639)), 4, 6, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0051 : BasePool := (.node gPool3p2_pool2Part0049
    gPool3p2_pool2Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0052 : BasePool := (.node gPool3p2_pool2Part0048
    gPool3p2_pool2Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0053 : BasePool := (.leaf ⟨((1711,
    -2030, -6902), (-6902, -2465, -986), (-2030, 6670, -2465)), 1, 2, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0054 : BasePool := (.leaf ⟨((-1073,
    4814, 5510), (-986, 5423, -4930), (-7250, -1450, -145)), 4, 4, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0055 : BasePool := (.node gPool3p2_pool2Part0053
    gPool3p2_pool2Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0056 : BasePool := (.leaf ⟨((-145,
    -3190, -6670), (-638, -6641, 3190), (-7366, 638, -145)), 1, 4, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0057 : BasePool := (.leaf ⟨((5887, -4466,
    -290), (4234, 5713, -2030), (1450, 1450, 7105)), 1, 4, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0058 : BasePool := (.node gPool3p2_pool2Part0056
    gPool3p2_pool2Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0059 : BasePool := (.node gPool3p2_pool2Part0055
    gPool3p2_pool2Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0060 : BasePool := (.node gPool3p2_pool2Part0052
    gPool3p2_pool2Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0061 : BasePool := (.node gPool3p2_pool2Part0045
    gPool3p2_pool2Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0062 : BasePool := (.node gPool3p2_pool2Part0030
    gPool3p2_pool2Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0063 : BasePool := (.leaf ⟨((5887, 4234, 1450), (4466,
    -5713,
    -1450), (290, 2030, -7105)), 1, 4,
    15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0064 : BasePool := (.leaf ⟨((-5423, -1450, -4814), (4930,
    -145, -5510), (986, -7250, 1073)), 3, 2, 18,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0065 : BasePool := (.node gPool3p2_pool2Part0063
    gPool3p2_pool2Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0066 : BasePool := (.leaf ⟨((-3857, 5974, -2030), (3074,
    3857,
    5510), (5510, 2030, -4495)), 1, 1, 6,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0067 : BasePool := (.leaf ⟨((-4031, 2842, -5510), (2030,
    6815,
    2030), (5858, -406, -4495)), 1, 1, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0068 : BasePool := (.node gPool3p2_pool2Part0066
    gPool3p2_pool2Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0069 : BasePool := (.node gPool3p2_pool2Part0065
    gPool3p2_pool2Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0070 : BasePool := (.leaf ⟨((-6641, -638, 3190), (-3190,
    -145,
    -6670), (638, -7366, -145)), 1, 1,
    16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0071 : BasePool := (.leaf ⟨((5423, -3190, 3886), (-4930,
    -4495, 3190), (986, -4930, -5423)), 2, 3, 17,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0072 : BasePool := (.node gPool3p2_pool2Part0070
    gPool3p2_pool2Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0073 : BasePool := (.leaf ⟨((-145, -4930, -5510), (1450,
    -5423, 4814), (-7250, -986, 1073)), 2, 6, 3,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0074 : BasePool := (.leaf ⟨((4495, -5510, 2030), (-2030,
    -3857, -5974), (5510, 3074, -3857)), 2, 6, 15,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0075 : BasePool := (.node gPool3p2_pool2Part0073
    gPool3p2_pool2Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0076 : BasePool := (.node gPool3p2_pool2Part0072
    gPool3p2_pool2Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0077 : BasePool := (.node gPool3p2_pool2Part0069
    gPool3p2_pool2Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0078 : BasePool := (.leaf ⟨((-7105, 1450, -1450), (2030,
    5713,
    -4234), (290, -4466,
    -5887)), 3, 6, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0079 : BasePool := (.leaf ⟨((145, -1450, -7250), (-6670,
    3103,
    -754), (3190, 6554, -1247)),
    3, 6, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0080 : BasePool := (.node gPool3p2_pool2Part0078
    gPool3p2_pool2Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0081 : BasePool := (.leaf ⟨((4495, -4930, -3190), (-3190,
    -5423, 3886), (-4930, -986,
    -5423)), 4, 5, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0082 : BasePool := (.leaf ⟨((-6815, -2842, -406), (-2030,
    4031, 5858), (-2030, 5510,
    -4495)), 4, 5, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0083 : BasePool := (.node gPool3p2_pool2Part0081
    gPool3p2_pool2Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0084 : BasePool := (.node gPool3p2_pool2Part0080
    gPool3p2_pool2Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0085 : BasePool := (.leaf ⟨((-4495, -3190, 4930), (-1682,
    -5249, -4930),
    (5626, -4118, 2465)), 2, 4, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0086 : BasePool := (.leaf ⟨((2465, -6670, -2030), (6902,
    2639,
    -290), (986,
    -1798, 7105)), 2, 4, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0087 : BasePool := (.node gPool3p2_pool2Part0085
    gPool3p2_pool2Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0088 : BasePool := (.leaf ⟨((3915, -5220, 3480), (6180,
    3915,
    -1080),
    (-1080, 3480, 6435)), 0, 0, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0089 : BasePool := (.leaf ⟨((4365, -4620, 3780), (3780,
    -1485,
    -6180), (4620,
    5580, 1485)), 0, 0, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0090 : BasePool := (.node gPool3p2_pool2Part0088
    gPool3p2_pool2Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0091 : BasePool := (.node gPool3p2_pool2Part0087
    gPool3p2_pool2Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0092 : BasePool := (.node gPool3p2_pool2Part0084
    gPool3p2_pool2Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0093 : BasePool := (.node gPool3p2_pool2Part0077
    gPool3p2_pool2Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0094 : BasePool := (.leaf ⟨((-1395, 7260, 180),
    (7020, 1395, -1860), (-1860, -180, -7155)), 0, 0, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0095 : BasePool := (.leaf ⟨((-6645, -1800, -2700),
    (1800, 3075, -6480), (2700, -6480, -2325)), 0, 0, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0096 : BasePool := (.node gPool3p2_pool2Part0094
    gPool3p2_pool2Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0097 : BasePool := (.leaf ⟨((2595, -6840,
    -1080), (-6120, -2805, 3060), (-3240, -180, -6645)), 0, 0, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0098 : BasePool := (.leaf ⟨((7395, 0, 0), (0,
    7125, -1980), (0, 1980, 7125)), 0, 0, 17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0099 : BasePool := (.node gPool3p2_pool2Part0097
    gPool3p2_pool2Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0100 : BasePool := (.node gPool3p2_pool2Part0096
    gPool3p2_pool2Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0101 : BasePool := (.leaf ⟨((-145, 5510, 4930),
    (7250, 1073, -986), (-1450, 4814, -5423)), 2, 5, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0102 : BasePool := (.leaf ⟨((4495, 3190, -4930), (4930,
    -5423, 986), (-3190, -3886, -5423)), 2, 5, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0103 : BasePool := (.node gPool3p2_pool2Part0101
    gPool3p2_pool2Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0104 : BasePool := (.leaf ⟨((7245, -1260, -780), (1380,
    7155, 1260), (540, -1380, 7245)), 0, 0, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0105 : BasePool := (.leaf ⟨((7105, 290, -2030), (1450,
    -5887,
    4234), (-1450, -4466, -5713)), 3, 5, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0106 : BasePool := (.node gPool3p2_pool2Part0104
    gPool3p2_pool2Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0107 : BasePool := (.node gPool3p2_pool2Part0103
    gPool3p2_pool2Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0108 : BasePool := (.node gPool3p2_pool2Part0100
    gPool3p2_pool2Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0109 : BasePool := (.leaf ⟨((-1395, 180,
    7260), (-1860, -7155, -180), (7020, -1860, 1395)), 0, 0, 16, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0110 : BasePool := (.leaf ⟨((6525, -2520,
    2400), (3480, 4725, -4500), (0, 5100, 5355)), 0, 0, 16, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0111 : BasePool := (.node gPool3p2_pool2Part0109
    gPool3p2_pool2Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0112 : BasePool := (.leaf ⟨((6915, -2520,
    720), (2520, 5835, -3780), (720, 3780, 6315)), 0, 0, 12, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0113 : BasePool := (.leaf ⟨((-405, -4620, -5760),
    (3060, -5355, 4080), (-6720, -2160, 2205)), 0, 0, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0114 : BasePool := (.node gPool3p2_pool2Part0112
    gPool3p2_pool2Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0115 : BasePool := (.node gPool3p2_pool2Part0111
    gPool3p2_pool2Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0116 : BasePool := (.leaf ⟨((7155,
    1380, -1260), (-1260, 7245, 780), (1380, -540, 7245)), 0, 0, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0117 : BasePool := (.leaf ⟨((2595, -6840,
    1080), (-6120, -2805, -3060), (3240, 180, -6645)), 0, 0, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0118 : BasePool := (.node gPool3p2_pool2Part0116
    gPool3p2_pool2Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0119 : BasePool := (.leaf ⟨((-765,
    7320, 720), (-6120, -1035, 4020), (4080, -180, 6165)), 0, 0, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0120 : BasePool := (.leaf ⟨((3555, -5040,
    4080), (4080, 5355, 3060), (-5040, 780, 5355)), 0, 0, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0121 : BasePool := (.node gPool3p2_pool2Part0119
    gPool3p2_pool2Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0122 : BasePool := (.node gPool3p2_pool2Part0118
    gPool3p2_pool2Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0123 : BasePool := (.node gPool3p2_pool2Part0115
    gPool3p2_pool2Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0124 : BasePool := (.node gPool3p2_pool2Part0108
    gPool3p2_pool2Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0125 : BasePool := (.node gPool3p2_pool2Part0093
    gPool3p2_pool2Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0126 : BasePool := (.node gPool3p2_pool2Part0062
    gPool3p2_pool2Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0127 : BasePool := (.leaf ⟨((-2805, 6120, 3060), (-3960,
    1245,
    -6120), (-5580, -3960, 2805)), 0, 0,
    4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0128 : BasePool := (.leaf ⟨((4725, -4500, 3480), (5100,
    5355,
    0), (-2520, 2400, 6525)), 0, 0, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0129 : BasePool := (.node gPool3p2_pool2Part0127
    gPool3p2_pool2Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0130 : BasePool := (.leaf ⟨((-7055, 2074, -782), (-1190,
    -1343, 7174), (1870, 6970, 1615)), 1, 6, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0131 : BasePool := (.leaf ⟨((-2465, 986, 6902), (6970, 527,
    2414), (-170, 7310, -1105)), 4, 6, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0132 : BasePool := (.node gPool3p2_pool2Part0130
    gPool3p2_pool2Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0133 : BasePool := (.node gPool3p2_pool2Part0129
    gPool3p2_pool2Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0134 : BasePool := (.leaf ⟨((5185, 2822, 4454), (5270,
    -2975,
    -4250), (170, 6154, -4097)), 4, 6, 0, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0135 : BasePool := (.leaf ⟨((-6525, 0, -3480), (2400,
    -5355,
    -4500), (-2520, -5100, 4725)), 0, 0, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0136 : BasePool := (.node gPool3p2_pool2Part0134
    gPool3p2_pool2Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0137 : BasePool := (.leaf ⟨((-6525, 3480, 0), (-2520,
    -4725,
    5100), (2400, 4500, 5355)), 0, 0, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0138 : BasePool := (.leaf ⟨((-2465, 4930, 4930), (4318,
    5185,
    -3026), (-5474, 1870, -4607)), 1, 2, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0139 : BasePool := (.node gPool3p2_pool2Part0137
    gPool3p2_pool2Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0140 : BasePool := (.node gPool3p2_pool2Part0136
    gPool3p2_pool2Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0141 : BasePool := (.node gPool3p2_pool2Part0133
    gPool3p2_pool2Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0142 : BasePool := (.leaf ⟨((5185, -2822, -4454), (-5270,
    -2975, -4250), (-170, 6154, -4097)), 1,
    6, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0143 : BasePool := (.leaf ⟨((-5185, 5270, 170), (5066,
    4913,
    2210), (1462, 1666, -7055)), 1, 1, 0,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0144 : BasePool := (.node gPool3p2_pool2Part0142
    gPool3p2_pool2Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0145 : BasePool := (.leaf ⟨((-2465, 4930, 4930), (4046,
    -3247,
    5270), (5678, 4454, -1615)), 1, 1, 0,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0146 : BasePool := (.leaf ⟨((4879, -3230, 4522), (-3230,
    -6545, -1190), (4522, -1190, -5729)), 1, 2, 0,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0147 : BasePool := (.node gPool3p2_pool2Part0145
    gPool3p2_pool2Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0148 : BasePool := (.node gPool3p2_pool2Part0144
    gPool3p2_pool2Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0149 : BasePool := (.leaf ⟨((7055, 2210, -170), (1666,
    -4913,
    5270), (1462, -5066, -5185)),
    2, 4, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0150 : BasePool := (.leaf ⟨((4913, -5066, 2210), (-5270,
    -5185, -170), (1666, -1462, -7055)), 3, 1,
    0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0151 : BasePool := (.node gPool3p2_pool2Part0149
    gPool3p2_pool2Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0152 : BasePool := (.leaf ⟨((6545, -1190, 3230), (-3434,
    -2737, 5950), (238, -6766, -2975)), 3, 1,
    0, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0153 : BasePool := (.leaf ⟨((-7055, 170, 2210), (1190,
    6511,
    3298), (-1870, 3502, -6239)), 4, 5, 0,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0154 : BasePool := (.node gPool3p2_pool2Part0152
    gPool3p2_pool2Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0155 : BasePool := (.node gPool3p2_pool2Part0151
    gPool3p2_pool2Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0156 : BasePool := (.node gPool3p2_pool2Part0148
    gPool3p2_pool2Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0157 : BasePool := (.node gPool3p2_pool2Part0141
    gPool3p2_pool2Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0158 : BasePool := (.leaf ⟨((-1105, -2210, 6970), (-5950,
    4369, 442), (-4250,
    -5542, -2431)), 4, 5, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0159 : BasePool := (.leaf ⟨((7055, 1666, 1462), (2210,
    -4913,
    -5066), (-170, 5270,
    -5185)), 4, 6, 0, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0160 : BasePool := (.node gPool3p2_pool2Part0158
    gPool3p2_pool2Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0161 : BasePool := (.leaf ⟨((-6525, 0, 3480), (2400, -5355,
    4500), (2520, 5100,
    4725)), 0, 0, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0162 : BasePool := (.leaf ⟨((-5355, 3060, -4080), (-780,
    5355,
    5040), (5040, 4080, -3555)),
    0, 0, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0163 : BasePool := (.node gPool3p2_pool2Part0161
    gPool3p2_pool2Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0164 : BasePool := (.node gPool3p2_pool2Part0160
    gPool3p2_pool2Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0165 : BasePool := (.leaf ⟨((-2805, 6120, -3060), (-3960,
    1245, 6120), (5580, 3960,
    2805)), 0, 0, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0166 : BasePool := (.leaf ⟨((7055, 2210, 170), (1666,
    -4913,
    -5270), (-1462, 5066, -5185)),
    1, 4, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0167 : BasePool := (.node gPool3p2_pool2Part0165
    gPool3p2_pool2Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0168 : BasePool := (.leaf ⟨((-5185, 1870, -4930), (3026,
    -4607, -4930), (-4318, -5474,
    2465)), 3, 1, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0169 : BasePool := (.leaf ⟨((-2737, 5950, 3434), (6766,
    2975,
    238), (-1190, 3230, -6545)),
    3, 2, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0170 : BasePool := (.node gPool3p2_pool2Part0168
    gPool3p2_pool2Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0171 : BasePool := (.node gPool3p2_pool2Part0167
    gPool3p2_pool2Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0172 : BasePool := (.node gPool3p2_pool2Part0164
    gPool3p2_pool2Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0173 : BasePool := (.leaf ⟨((1105, 170, -7310), (6902,
    -2465,
    986), (-2414,
    -6970, -527)), 3, 2, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0174 : BasePool := (.leaf ⟨((6511, 1190, 3298), (170,
    -7055,
    2210), (3502, -1870,
    -6239)), 3, 2, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0175 : BasePool := (.node gPool3p2_pool2Part0173
    gPool3p2_pool2Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0176 : BasePool := (.leaf ⟨((4369, -5950, -442), (-2210,
    -1105, -6970), (5542,
    4250, -2431)), 4, 3, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0177 : BasePool := (.leaf ⟨((6511, 1190, -3298), (170,
    -7055,
    -2210), (-3502, 1870,
    -6239)), 4, 3, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0178 : BasePool := (.node gPool3p2_pool2Part0176
    gPool3p2_pool2Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0179 : BasePool := (.node gPool3p2_pool2Part0175
    gPool3p2_pool2Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0180 : BasePool := (.leaf ⟨((-6165, -180, -4080), (4020,
    1035,
    -6120),
    (720, -7320, -765)), 0, 0, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0181 : BasePool := (.leaf ⟨((3915, 1080, -6180), (-3480,
    6435,
    -1080), (5220,
    3480, 3915)), 0, 0, 6, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0182 : BasePool := (.node gPool3p2_pool2Part0180
    gPool3p2_pool2Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0183 : BasePool := (.leaf ⟨((-6001, -4318, 170), (-782,
    799,
    -7310), (4250,
    -5950, -1105)), 1, 1, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0184 : BasePool := (.leaf ⟨((7055, 170, 2210), (-1462,
    -5185,
    5066), (1666, -5270,
    -4913)), 1, 3, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0185 : BasePool := (.node gPool3p2_pool2Part0183
    gPool3p2_pool2Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0186 : BasePool := (.node gPool3p2_pool2Part0182
    gPool3p2_pool2Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0187 : BasePool := (.node gPool3p2_pool2Part0179
    gPool3p2_pool2Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0188 : BasePool := (.node gPool3p2_pool2Part0172
    gPool3p2_pool2Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0189 : BasePool := (.node gPool3p2_pool2Part0157
    gPool3p2_pool2Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0190 : BasePool := (.leaf ⟨((2975, -5950, 3230),
    (6766, 2737, -1190), (-238, 3434, 6545)), 1, 4, 0, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0191 : BasePool := (.leaf ⟨((-799, -4318, -5950), (782,
    -6001, 4250), (-7310, -170, 1105)), 1, 4, 0, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0192 : BasePool := (.node gPool3p2_pool2Part0190
    gPool3p2_pool2Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0193 : BasePool := (.leaf ⟨((-2465, 6970, 170), (986,
    527, -7310), (-6902, -2414, -1105)), 2, 4, 0, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0194 : BasePool := (.leaf ⟨((-6545, -986, -3298), (2890,
    -5423, -4114), (-1870, -4930, 5185)), 2, 5, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0195 : BasePool := (.node gPool3p2_pool2Part0193
    gPool3p2_pool2Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0196 : BasePool := (.node gPool3p2_pool2Part0192
    gPool3p2_pool2Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0197 : BasePool := (.leaf ⟨((5185, 1462,
    5066), (-170, -7055, 2210), (5270, -1666, -4913)), 2, 5, 0, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0198 : BasePool := (.leaf ⟨((-6001, -4250, 782),
    (-170, -1105, -7310), (4318, -5950, 799)), 3, 2, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0199 : BasePool := (.node gPool3p2_pool2Part0197
    gPool3p2_pool2Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0200 : BasePool := (.leaf ⟨((-5185, -170, 5270),
    (1462, 7055, 1666), (-5066, 2210, -4913)), 3, 2, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0201 : BasePool := (.leaf ⟨((3281, 1870, -6358), (1870,
    6545, 2890), (6358, -2890, 2431)), 3, 3, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0202 : BasePool := (.node gPool3p2_pool2Part0200
    gPool3p2_pool2Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0203 : BasePool := (.node gPool3p2_pool2Part0199
    gPool3p2_pool2Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0204 : BasePool := (.node gPool3p2_pool2Part0196
    gPool3p2_pool2Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0205 : BasePool := (.leaf ⟨((1343,
    -1190, -7174), (2074, 7055, -782), (6970, -1870, 1615)), 3, 3, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0206 : BasePool := (.leaf ⟨((7055, 1870,
    1190), (2210, -6239, -3298), (170, 3502, -6511)), 3, 6, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0207 : BasePool := (.node gPool3p2_pool2Part0205
    gPool3p2_pool2Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0208 : BasePool := (.leaf ⟨((5185, -1870,
    -4930), (-3298, -6545, -986), (-4114, 2890, -5423)), 4, 3, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0209 : BasePool := (.leaf ⟨((-2465, 6902, 986),
    (6970, 2465, 170), (-170, 986, -7327)), 4, 5, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0210 : BasePool := (.node gPool3p2_pool2Part0208
    gPool3p2_pool2Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0211 : BasePool := (.node gPool3p2_pool2Part0207
    gPool3p2_pool2Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0212 : BasePool := (.leaf ⟨((-6545, 3434,
    -238), (1190, 2737, 6766), (3230, 5950, -2975)), 4, 5, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0213 : BasePool := (.leaf ⟨((-5355, 4080, -3060),
    (-5040, -3555, 4080), (780, 5040, 5355)), 0, 0, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0214 : BasePool := (.node gPool3p2_pool2Part0212
    gPool3p2_pool2Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0215 : BasePool := (.leaf ⟨((-3285, 6480, -1380),
    (-4080, -765, 6120), (5220, 3480, 3915)), 0, 0, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0216 : BasePool := (.leaf ⟨((-4097, 2210, 5746), (-5746,
    1105, -4522), (-2210, -6970, 1105)), 3, 3, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0217 : BasePool := (.node gPool3p2_pool2Part0215
    gPool3p2_pool2Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0218 : BasePool := (.node gPool3p2_pool2Part0214
    gPool3p2_pool2Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0219 : BasePool := (.node gPool3p2_pool2Part0211
    gPool3p2_pool2Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0220 : BasePool := (.node gPool3p2_pool2Part0204
    gPool3p2_pool2Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0221 : BasePool := (.leaf ⟨((5185, -4930, 1870), (4114,
    5423,
    2890), (-3298, -986, 6545)), 3, 4, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0222 : BasePool := (.leaf ⟨((-2975,
    6698, -986), (-5270, -1615, 4930), (4250, 2686, 5423)), 3, 5, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0223 : BasePool := (.node gPool3p2_pool2Part0221
    gPool3p2_pool2Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0224 : BasePool := (.leaf ⟨((-7055,
    170, -2210), (1190, 6511, -3298), (1870, -3502, -6239)), 3, 6, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0225 : BasePool := (.leaf ⟨((-2465, 5474,
    4318), (-4930, -4607, 3026), (4930, -1870, 5185)), 3, 6, 0, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0226 : BasePool := (.node gPool3p2_pool2Part0224
    gPool3p2_pool2Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0227 : BasePool := (.node gPool3p2_pool2Part0223
    gPool3p2_pool2Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0228 : BasePool := (.leaf ⟨((-3915, 6120, -1380), (-3480,
    -765, 6480), (5220, 4080, 3285)), 0, 0, 3, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0229 : BasePool := (.leaf ⟨((1265, -4030, -6070), (-5830,
    -4255, 1610), (-4370, 4510, -3905)), 1, 0, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0230 : BasePool := (.node gPool3p2_pool2Part0228
    gPool3p2_pool2Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0231 : BasePool := (.leaf ⟨((7105, -50, 2050), (1450,
    -5105,
    -5150), (1450, 5350, -4895)), 1, 0, 14, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0232 : BasePool := (.leaf ⟨((-6545, 3430, -290), (-3230,
    -6335, -2030), (-1190, -1670, 7105)), 1, 0, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0233 : BasePool := (.node gPool3p2_pool2Part0231
    gPool3p2_pool2Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0234 : BasePool := (.node gPool3p2_pool2Part0230
    gPool3p2_pool2Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0235 : BasePool := (.node gPool3p2_pool2Part0227
    gPool3p2_pool2Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0236 : BasePool := (.leaf ⟨((6305, -1010, -3730), (-1210,
    -7295, -70), (-3670, 670, -6385)), 3, 0,
    5, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0237 : BasePool := (.leaf ⟨((-3695, 6230, -1490), (2270,
    -335,
    -7030), (-5990, -3970, -1745)), 3, 0, 10,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0238 : BasePool := (.node gPool3p2_pool2Part0236
    gPool3p2_pool2Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0239 : BasePool := (.leaf ⟨((-7265, -1330, -370), (-170,
    -1105, 7310), (-1370, 7190, 1055)), 4, 0,
    6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0240 : BasePool := (.leaf ⟨((-5105, 3170, 4310), (1930,
    -4465,
    5570), (4990, 4970, 2255)), 4, 0, 6,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0241 : BasePool := (.node gPool3p2_pool2Part0239
    gPool3p2_pool2Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0242 : BasePool := (.node gPool3p2_pool2Part0238
    gPool3p2_pool2Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0243 : BasePool := (.leaf ⟨((-545, 6890, 2630), (-6110,
    1055,
    -4030), (-4130, -2470, 5615)),
    4, 0, 6, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0244 : BasePool := (.leaf ⟨((6545, 1870, 2890), (-470,
    -5665,
    4730), (3410, -4370, -4895)), 4, 0,
    7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0245 : BasePool := (.node gPool3p2_pool2Part0243
    gPool3p2_pool2Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0246 : BasePool := (.leaf ⟨((-5105, 4310, 3170), (4990,
    2255,
    4970), (1930, 5570, -4465)), 4, 0,
    7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0247 : BasePool := (.leaf ⟨((-7105, -2030, -290), (-1270,
    3535, 6370), (-1610, 6170, -3745)), 4, 0, 10,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0248 : BasePool := (.node gPool3p2_pool2Part0246
    gPool3p2_pool2Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0249 : BasePool := (.node gPool3p2_pool2Part0245
    gPool3p2_pool2Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0250 : BasePool := (.node gPool3p2_pool2Part0242
    gPool3p2_pool2Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0251 : BasePool := (.node gPool3p2_pool2Part0235
    gPool3p2_pool2Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0252 : BasePool := (.node gPool3p2_pool2Part0220
    gPool3p2_pool2Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0253 : BasePool := (.node gPool3p2_pool2Part0189
    gPool3p2_pool2Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0254 : BasePool := (.node gPool3p2_pool2Part0126
    gPool3p2_pool2Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0255 : BasePool := (.leaf ⟨((5615, 2470, -4130),
    (-4030, -1055, -6110), (-2630, 6890, 545)), 4, 0, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0256 : BasePool := (.leaf ⟨((-4145, 5630, -2410),
    (2870, -785, -6770), (-5410, -4730, -1745)), 4, 0, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0257 : BasePool := (.node gPool3p2_pool2Part0255
    gPool3p2_pool2Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0258 : BasePool := (.leaf ⟨((7105, 1450,
    1450), (2050, -4895, -5150), (-50, 5350, -5105)), 1, 0, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0259 : BasePool := (.leaf ⟨((-3295, -1090, 6530),
    (5510, -4495, 2030), (3670, 5770, 2815)), 1, 0, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0260 : BasePool := (.node gPool3p2_pool2Part0258
    gPool3p2_pool2Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0261 : BasePool := (.node gPool3p2_pool2Part0257
    gPool3p2_pool2Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0262 : BasePool := (.leaf ⟨((7055, 890,
    2030), (-2210, 2305, 6670), (170, -6970, 2465)), 1, 0, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0263 : BasePool := (.leaf ⟨((3745, 3970, -4990),
    (5270, -5185, -170), (-3590, -3470, -5455)), 2, 0, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0264 : BasePool := (.node gPool3p2_pool2Part0262
    gPool3p2_pool2Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0265 : BasePool := (.leaf ⟨((-6815, -2030,
    2030), (-2870, 4945, -4690), (-70, -5110, -5345)), 2, 0, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0266 : BasePool := (.leaf ⟨((-5215, 2570, 4570),
    (5230, 2095, 4790), (370, 6610, -3295)), 2, 0, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0267 : BasePool := (.node gPool3p2_pool2Part0265
    gPool3p2_pool2Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0268 : BasePool := (.node gPool3p2_pool2Part0264
    gPool3p2_pool2Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0269 : BasePool := (.node gPool3p2_pool2Part0261
    gPool3p2_pool2Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0270 : BasePool := (.leaf ⟨((-2785, 6830, -530), (3430,
    895,
    -6490), (-5930, -2690, -3505)), 2, 0, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0271 : BasePool := (.leaf ⟨((-6385, -670, 3670), (-70,
    7295,
    1210), (-3730, 1010, -6305)), 2, 0, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0272 : BasePool := (.node gPool3p2_pool2Part0270
    gPool3p2_pool2Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0273 : BasePool := (.leaf ⟨((-5825, -230, 4550), (-3950,
    -3425, -5230), (2270, -6550, 2575)), 2, 0, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0274 : BasePool := (.leaf ⟨((-2305, 6970, 890), (-6670,
    -2465,
    2030), (2210, -170, 7055)), 3, 0, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0275 : BasePool := (.node gPool3p2_pool2Part0273
    gPool3p2_pool2Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0276 : BasePool := (.node gPool3p2_pool2Part0272
    gPool3p2_pool2Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0277 : BasePool := (.leaf ⟨((-1825, 2350, 6770), (-5770,
    -4625, 50), (4250, -5270, 2975)), 3, 0, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0278 : BasePool := (.leaf ⟨((7135, 230, 1930), (530, -7295,
    -1090), (1870, 1190, -7055)), 3, 0, 8, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0279 : BasePool := (.node gPool3p2_pool2Part0277
    gPool3p2_pool2Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0280 : BasePool := (.leaf ⟨((-6385, 670, -3670), (70, 7295,
    1210), (3730, 1010, -6305)), 3, 0, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0281 : BasePool := (.leaf ⟨((-4625,
    50, 5770), (5270, -2975, 4250), (2350, 6770, 1825)), 3, 0, 11, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0282 : BasePool := (.node gPool3p2_pool2Part0280
    gPool3p2_pool2Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0283 : BasePool := (.node gPool3p2_pool2Part0279
    gPool3p2_pool2Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0284 : BasePool := (.node gPool3p2_pool2Part0276
    gPool3p2_pool2Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0285 : BasePool := (.node gPool3p2_pool2Part0269
    gPool3p2_pool2Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0286 : BasePool := (.leaf ⟨((-5455, -3590, 3470), (-4990,
    3745, -3970), (170, -5270, -5185)), 3, 0, 15,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0287 : BasePool := (.leaf ⟨((-6545, -2290, -2570), (-2890,
    6655, 1430), (1870, 2270, -6785)), 3, 0, 17,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0288 : BasePool := (.node gPool3p2_pool2Part0286
    gPool3p2_pool2Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0289 : BasePool := (.leaf ⟨((-6145, -3470, -2210), (-2470,
    -65, 6970), (-3290, 6530, -1105)), 4, 0,
    1, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0290 : BasePool := (.leaf ⟨((-2305, -890, 6970), (-2210,
    7055,
    170), (-6670, -2030, -2465)), 4, 0, 4,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0291 : BasePool := (.node gPool3p2_pool2Part0289
    gPool3p2_pool2Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0292 : BasePool := (.node gPool3p2_pool2Part0288
    gPool3p2_pool2Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0293 : BasePool := (.leaf ⟨((5105, 3250, -4250), (4250,
    1105,
    5950), (3250, -6550, -1105)),
    4, 0, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0294 : BasePool := (.leaf ⟨((4625, 2350, -5270), (5770,
    -1825,
    4250), (50, -6770, -2975)), 4, 0, 4,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0295 : BasePool := (.node gPool3p2_pool2Part0293
    gPool3p2_pool2Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0296 : BasePool := (.leaf ⟨((-1745, -2410, 6770), (-5410,
    -4145, -2870), (4730, -5630, -785)), 4, 0,
    5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0297 : BasePool := (.leaf ⟨((3535, -6370, -1270), (-6170,
    -3745, 1610), (-2030, 290, -7105)), 4, 0, 5,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0298 : BasePool := (.node gPool3p2_pool2Part0296
    gPool3p2_pool2Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0299 : BasePool := (.node gPool3p2_pool2Part0295
    gPool3p2_pool2Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0300 : BasePool := (.node gPool3p2_pool2Part0292
    gPool3p2_pool2Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0301 : BasePool := (.leaf ⟨((3905, 790, -6230), (-3890,
    -5455,
    -3130), (-4930, 4930,
    -2465)), 4, 0, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0302 : BasePool := (.leaf ⟨((-145, 6670, 3190), (-230,
    3185,
    -6670), (-7390, -230, 145)),
    4, 0, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0303 : BasePool := (.node gPool3p2_pool2Part0301
    gPool3p2_pool2Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0304 : BasePool := (.leaf ⟨((-1855, -350, 7150), (-2650,
    6895,
    -350), (-6650, -2650,
    -1855)), 4, 0, 7, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0305 : BasePool := (.leaf ⟨((-785, 4730, 5630), (6770,
    -1745,
    2410), (2870, 5410, -4145)),
    4, 0, 10, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0306 : BasePool := (.node gPool3p2_pool2Part0304
    gPool3p2_pool2Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0307 : BasePool := (.node gPool3p2_pool2Part0303
    gPool3p2_pool2Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0308 : BasePool := (.leaf ⟨((6385, -3730, -70), (-3670,
    -6305,
    1210), (-670,
    -1010, -7295)), 4, 0, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0309 : BasePool := (.leaf ⟨((385, 470, 7370), (3170, 6655,
    -590), (-6670, 3190,
    145)), 4, 0, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0310 : BasePool := (.node gPool3p2_pool2Part0308
    gPool3p2_pool2Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0311 : BasePool := (.leaf ⟨((1055, -7190, -1370), (7310,
    1105,
    -170), (370, -1330,
    7265)), 4, 0, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0312 : BasePool := (.leaf ⟨((-4255, -1610, 5830), (-4510,
    -3905, -4370), (4030, -6070,
    1265)), 4, 0, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0313 : BasePool := (.node gPool3p2_pool2Part0311
    gPool3p2_pool2Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0314 : BasePool := (.node gPool3p2_pool2Part0310
    gPool3p2_pool2Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0315 : BasePool := (.node gPool3p2_pool2Part0307
    gPool3p2_pool2Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0316 : BasePool := (.node gPool3p2_pool2Part0300
    gPool3p2_pool2Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0317 : BasePool := (.node gPool3p2_pool2Part0285
    gPool3p2_pool2Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0318 : BasePool := (.leaf ⟨((5215, -370, -5230),
    (-4570, 3295, -4790), (2570, 6610, 2095)), 4, 0, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0319 : BasePool := (.leaf ⟨((6895, -2650, 350), (-350,
    -1855, -7150), (2650, 6650, -1855)), 4, 0, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0320 : BasePool := (.node gPool3p2_pool2Part0318
    gPool3p2_pool2Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0321 : BasePool := (.leaf ⟨((3505, -6490, 530), (2690,
    895, -6830), (5930, 3430, 2785)), 4, 0, 15, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0322 : BasePool := (.leaf ⟨((-7055, -170, -2210), (-2030,
    -2465,
    6670), (-890, 6970, 2305)), 1, 0, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0323 : BasePool := (.node gPool3p2_pool2Part0321
    gPool3p2_pool2Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0324 : BasePool := (.node gPool3p2_pool2Part0320
    gPool3p2_pool2Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0325 : BasePool := (.leaf ⟨((-5185, 170, 5270), (5230,
    1105, 5110), (-670, 7310, -895)), 1, 0, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0326 : BasePool := (.leaf ⟨((-6655, 2270, -2290), (-1430,
    -6785,
    -2570), (-2890, -1870, 6545)), 1, 0, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0327 : BasePool := (.node gPool3p2_pool2Part0325
    gPool3p2_pool2Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0328 : BasePool := (.leaf ⟨((-6305, -1430, -3590), (-3170,
    -2015, 6370), (-2210, 6970, 1105)), 1, 0, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0329 : BasePool := (.leaf ⟨((7105, 2050, -50), (1450,
    -4895,
    5350), (1450, -5150, -5105)), 1, 0, 16, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0330 : BasePool := (.node gPool3p2_pool2Part0328
    gPool3p2_pool2Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0331 : BasePool := (.node gPool3p2_pool2Part0327
    gPool3p2_pool2Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0332 : BasePool := (.node gPool3p2_pool2Part0324
    gPool3p2_pool2Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0333 : BasePool := (.leaf ⟨((-7055, -2210,
    -170), (-1190, 4255, -5930), (1870, -5630, -4415)), 1, 0, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0334 : BasePool := (.leaf ⟨((6305, 3170,
    -2210), (-1430, -2015, -6970), (-3590, 6370, -1105)), 2, 0, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0335 : BasePool := (.node gPool3p2_pool2Part0333
    gPool3p2_pool2Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0336 : BasePool := (.leaf ⟨((-2305,
    890, 6970), (2210, 7055, -170), (-6670, 2030, -2465)), 2, 0, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0337 : BasePool := (.leaf ⟨((1105, -7310,
    170), (5110, 895, 5270), (-5230, -670, 5185)), 2, 0, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0338 : BasePool := (.node gPool3p2_pool2Part0336
    gPool3p2_pool2Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0339 : BasePool := (.node gPool3p2_pool2Part0335
    gPool3p2_pool2Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0340 : BasePool := (.leaf ⟨((2305,
    -2210, -6670), (890, 7055, -2030), (6970, -170, 2465)), 2, 0, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0341 : BasePool := (.leaf ⟨((7135, 1870,
    530), (1930, -7055, -1090), (230, 1190, -7295)), 2, 0, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0342 : BasePool := (.node gPool3p2_pool2Part0340
    gPool3p2_pool2Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0343 : BasePool := (.leaf ⟨((-895, 7310,
    670), (5110, 1105, -5230), (-5270, -170, -5185)), 2, 0, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0344 : BasePool := (.leaf ⟨((-7295, -1190, 230),
    (1090, -7055, -1930), (530, -1870, 7135)), 2, 0, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0345 : BasePool := (.node gPool3p2_pool2Part0343
    gPool3p2_pool2Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0346 : BasePool := (.node gPool3p2_pool2Part0342
    gPool3p2_pool2Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0347 : BasePool := (.node gPool3p2_pool2Part0339
    gPool3p2_pool2Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0348 : BasePool := (.node gPool3p2_pool2Part0332
    gPool3p2_pool2Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0349 : BasePool := (.leaf ⟨((4975, -4730, 2750), (-2750,
    -5375, -4270), (4730, 1850, -5375)), 2, 0, 5, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0350 : BasePool := (.leaf ⟨((4495, -5390, 2330), (-3190,
    -4705, -4730), (4930, 1870, -5185)), 2, 0, 6, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0351 : BasePool := (.node gPool3p2_pool2Part0349
    gPool3p2_pool2Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0352 : BasePool := (.leaf ⟨((3535, 1270, -6370), (2030,
    -7105,
    -290), (-6170, -1610, -3745)), 2, 0, 7,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0353 : BasePool := (.leaf ⟨((-1105, 2210, 6970), (3290,
    -6145,
    2470), (6530, 3470, -65)), 2, 0, 11, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0354 : BasePool := (.node gPool3p2_pool2Part0352
    gPool3p2_pool2Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0355 : BasePool := (.node gPool3p2_pool2Part0351
    gPool3p2_pool2Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0356 : BasePool := (.leaf ⟨((4145, 3890, -4730), (4390,
    2095,
    5570), (4270, -5930, -1135)), 2, 0,
    12, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0357 : BasePool := (.leaf ⟨((3745, -6170, 1610), (-6370,
    -3535, 1270), (-290, -2030, -7105)), 2, 0, 16,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0358 : BasePool := (.node gPool3p2_pool2Part0356
    gPool3p2_pool2Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0359 : BasePool := (.leaf ⟨((7055, 890, -2030), (-2210,
    2305,
    -6670), (-170, 6970, 2465)), 2, 0, 17,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0360 : BasePool := (.leaf ⟨((-1105, -6370, -3590), (6970,
    -2015, 1430), (-2210, -3170, 6305)), 2, 0, 17,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0361 : BasePool := (.node gPool3p2_pool2Part0359
    gPool3p2_pool2Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0362 : BasePool := (.node gPool3p2_pool2Part0358
    gPool3p2_pool2Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0363 : BasePool := (.node gPool3p2_pool2Part0355
    gPool3p2_pool2Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0364 : BasePool := (.leaf ⟨((-5185, 1870, -4930), (4570,
    -1855, -5510), (-2630,
    -6910, 145)), 3, 0, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0365 : BasePool := (.leaf ⟨((-2735, -3730, 5770), (-5930,
    -1855, -4010), (3470, -6110,
    -2305)), 3, 0, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0366 : BasePool := (.node gPool3p2_pool2Part0364
    gPool3p2_pool2Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0367 : BasePool := (.leaf ⟨((-6145, -3290, -2470), (-2210,
    -1105, 6970), (-3470,
    6530, -65)), 3, 0, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0368 : BasePool := (.leaf ⟨((3505, -6490, -530), (2690,
    895,
    6830), (-5930, -3430,
    2785)), 3, 0, 16, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0369 : BasePool := (.node gPool3p2_pool2Part0367
    gPool3p2_pool2Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0370 : BasePool := (.node gPool3p2_pool2Part0366
    gPool3p2_pool2Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0371 : BasePool := (.leaf ⟨((-7055, -1090, 1930), (1190,
    -7295, 230),
    (1870, 530, 7135)), 3, 0, 18, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0372 : BasePool := (.leaf ⟨((7105, 1670, 1190), (2030,
    -6335,
    -3230), (290,
    3430, -6545)), 4, 0, 1, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0373 : BasePool := (.node gPool3p2_pool2Part0371
    gPool3p2_pool2Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0374 : BasePool := (.leaf ⟨((2095, -7090, 170), (-2410,
    -545,
    6970), (-6670,
    -2030, -2465)), 4, 0, 4, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0375 : BasePool := (.leaf ⟨((5345, 3010, -4130), (-1190,
    6545,
    3230), (4970, -1670,
    5215)), 4, 0, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0376 : BasePool := (.node gPool3p2_pool2Part0374
    gPool3p2_pool2Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0377 : BasePool := (.node gPool3p2_pool2Part0373
    gPool3p2_pool2Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0378 : BasePool := (.node gPool3p2_pool2Part0370
    gPool3p2_pool2Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0379 : BasePool := (.node gPool3p2_pool2Part0363
    gPool3p2_pool2Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0380 : BasePool := (.node gPool3p2_pool2Part0348
    gPool3p2_pool2Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0381 : BasePool := (.node gPool3p2_pool2Part0317
    gPool3p2_pool2Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0382 : BasePool := (.leaf ⟨((-6145, 1150,
    -3950), (-3850, 895, 6250), (1450, 7250, -145)), 4, 0, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0383 : BasePool := (.leaf ⟨((-6305, -3670, -1210),
    (-3730, 6385, 70), (1010, 670, -7295)), 4, 0, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0384 : BasePool := (.node gPool3p2_pool2Part0382
    gPool3p2_pool2Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0385 : BasePool := (.leaf ⟨((4655, 3430, -4610),
    (1330, -6415, -3430), (-5590, 1330, -4655)), 4, 0, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0386 : BasePool := (.leaf ⟨((-6645, -3060, 1080),
    (-2484, 3213, -6180), (2088, -5916, -3915)), 0, 1, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0387 : BasePool := (.node gPool3p2_pool2Part0385
    gPool3p2_pool2Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0388 : BasePool := (.node gPool3p2_pool2Part0384
    gPool3p2_pool2Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0389 : BasePool := (.leaf ⟨((51,
    -6732, -3060), (-5868, -1899, 4080), (-4500, 2400, -5355)), 0, 1, 4, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0390 : BasePool := (.leaf ⟨((4725,
    -4500, -3480), (-5076, -1293, -5220), (2568, 5724, -3915)), 0, 1, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0391 : BasePool := (.node gPool3p2_pool2Part0389
    gPool3p2_pool2Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0392 : BasePool := (.leaf ⟨((-4053, 5796, 2160), (-3780,
    -4365, 4620), (4896, 1428, 5355)), 0, 1, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0393 : BasePool := (.leaf ⟨((-435, 5220, 5220), (-5796,
    2997,
    -3480), (-4572, -4296, 3915)), 0, 1, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0394 : BasePool := (.node gPool3p2_pool2Part0392
    gPool3p2_pool2Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0395 : BasePool := (.node gPool3p2_pool2Part0391
    gPool3p2_pool2Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0396 : BasePool := (.node gPool3p2_pool2Part0388
    gPool3p2_pool2Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0397 : BasePool := (.leaf ⟨((5355, -3060, -4080), (1044,
    -5133, 5220), (-4992, -4356, -3285)), 0,
    1, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0398 : BasePool := (.leaf ⟨((6147, -4104, 240), (1800,
    3075,
    6480), (-3696, -5328, 3555)), 0, 1, 12,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0399 : BasePool := (.node gPool3p2_pool2Part0397
    gPool3p2_pool2Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0400 : BasePool := (.leaf ⟨((-4437, 2784, -5220), (4080,
    6165,
    -180), (4284, -2988, -5235)), 0, 1,
    17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0401 : BasePool := (.leaf ⟨((7293, -576, -1080), (0, -6525,
    3480), (-1224, -3432, -6435)), 0, 1, 18,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0402 : BasePool := (.node gPool3p2_pool2Part0400
    gPool3p2_pool2Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0403 : BasePool := (.node gPool3p2_pool2Part0399
    gPool3p2_pool2Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0404 : BasePool := (.leaf ⟨((-6147, -4080, -504), (-1104,
    765,
    7272), (-3960, 6120, -1245)),
    0, 3, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0405 : BasePool := (.leaf ⟨((-1035, 180, 7320), (2484,
    6963,
    180), (-6888, 2484, -1035)), 0, 4, 8,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0406 : BasePool := (.node gPool3p2_pool2Part0404
    gPool3p2_pool2Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0407 : BasePool := (.leaf ⟨((-6915, -1584, 2088), (-720,
    6813,
    2784), (-2520, 2400, -6525)), 0, 5,
    5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0408 : BasePool := (.leaf ⟨((-7245, -780, 1260), (780,
    3339,
    6552), (-1260, 6552, -3189)), 0, 5, 8,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0409 : BasePool := (.node gPool3p2_pool2Part0407
    gPool3p2_pool2Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0410 : BasePool := (.node gPool3p2_pool2Part0406
    gPool3p2_pool2Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0411 : BasePool := (.node gPool3p2_pool2Part0403
    gPool3p2_pool2Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0412 : BasePool := (.node gPool3p2_pool2Part0396
    gPool3p2_pool2Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0413 : BasePool := (.leaf ⟨((2325, 3564, -6048), (-2700,
    -5427, -4236),
    (-6480, 3540, -405)), 0, 5, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0414 : BasePool := (.leaf ⟨((-7245, 1476, -132), (540,
    3243,
    6624), (1380,
    6480, -3285)), 0, 5, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0415 : BasePool := (.node gPool3p2_pool2Part0413
    gPool3p2_pool2Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0416 : BasePool := (.leaf ⟨((-7395, 0, 0), (0, -4221,
    6072),
    (0, 6072,
    4221)), 0, 5, 17, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0417 : BasePool := (.leaf ⟨((-3075, 6264, 2448), (1800,
    -1827,
    6936), (6480, 3480, -765)),
    0, 6, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0418 : BasePool := (.node gPool3p2_pool2Part0416
    gPool3p2_pool2Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0419 : BasePool := (.node gPool3p2_pool2Part0415
    gPool3p2_pool2Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0420 : BasePool := (.leaf ⟨((435, -6012, -4284), (5220,
    3285,
    -4080), (5220, -2784,
    4437)), 0, 6, 4, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0421 : BasePool := (.leaf ⟨((-6315, 1692, -3456), (3780,
    1485,
    -6180), (-720, -7044,
    -2133)), 0, 6, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0422 : BasePool := (.node gPool3p2_pool2Part0420
    gPool3p2_pool2Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0423 : BasePool := (.leaf ⟨((-2595, 2952, 6264), (-1080,
    6435,
    -3480), (-6840,
    -2136, -1827)), 0, 6, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0424 : BasePool := (.leaf ⟨((5355, 5040, 780), (0, -1131,
    7308), (5100, -5292,
    -819)), 0, 6, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0425 : BasePool := (.node gPool3p2_pool2Part0423
    gPool3p2_pool2Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0426 : BasePool := (.node gPool3p2_pool2Part0422
    gPool3p2_pool2Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0427 : BasePool := (.node gPool3p2_pool2Part0419
    gPool3p2_pool2Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0428 : BasePool := (.leaf ⟨((4495, -5510, -2030), (-5710,
    -3505,
    -3130), (1370, 3470, -6385)), 1, 0, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0429 : BasePool := (.leaf ⟨((2465, -6970, -170), (6670,
    2305,
    2210),
    (-2030, -890, 7055)), 2, 0, 1, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0430 : BasePool := (.node gPool3p2_pool2Part0428
    gPool3p2_pool2Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0431 : BasePool := (.leaf ⟨((-1825, 4250, 5770), (-6770,
    -2975, 50),
    (2350, -5270, 4625)), 2, 0, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0432 : BasePool := (.leaf ⟨((2095, -170, -7090), (6670,
    -2465,
    2030), (-2410,
    -6970, -545)), 2, 0, 3, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0433 : BasePool := (.node gPool3p2_pool2Part0431
    gPool3p2_pool2Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0434 : BasePool := (.node gPool3p2_pool2Part0430
    gPool3p2_pool2Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0435 : BasePool := (.leaf ⟨((1855, -6650, -2650), (7150,
    1855,
    350),
    (350, -2650, 6895)), 2, 0, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0436 : BasePool := (.leaf ⟨((-1615, -1630, 7030), (5270,
    4655,
    2290), (-4930,
    5510, 145)), 2, 0, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0437 : BasePool := (.node gPool3p2_pool2Part0435
    gPool3p2_pool2Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0438 : BasePool := (.leaf ⟨((5185, 3970, 3470), (-5270,
    3745,
    3590), (170,
    -4990, 5455)), 2, 0, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0439 : BasePool := (.leaf ⟨((-2465, 6670, 2030), (-6970,
    -2305, -890), (-170, -2210,
    7055)), 2, 0, 18, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0440 : BasePool := (.node gPool3p2_pool2Part0438
    gPool3p2_pool2Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0441 : BasePool := (.node gPool3p2_pool2Part0437
    gPool3p2_pool2Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0442 : BasePool := (.node gPool3p2_pool2Part0434
    gPool3p2_pool2Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0443 : BasePool := (.node gPool3p2_pool2Part0427
    gPool3p2_pool2Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0444 : BasePool := (.node gPool3p2_pool2Part0412
    gPool3p2_pool2Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0445 : BasePool := (.leaf ⟨((-335, 6230, 3970),
    (-2270, 3695, -5990), (-7030, -1490, 1745)), 3, 0, 7, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0446 : BasePool := (.leaf ⟨((4495, 2330, -5390),
    (4930, -5185, 1870), (-3190, -4730, -4705)), 3, 0, 7, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0447 : BasePool := (.node gPool3p2_pool2Part0445
    gPool3p2_pool2Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0448 : BasePool := (.leaf ⟨((5455, -4930,
    -790), (-3130, -2465, -6230), (3890, 4930, -3905)), 4, 0, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0449 : BasePool := (.leaf ⟨((-7265, -370,
    -1330), (-1370, 1055, 7190), (-170, 7310, -1105)), 4, 0, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0450 : BasePool := (.node gPool3p2_pool2Part0448
    gPool3p2_pool2Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0451 : BasePool := (.node gPool3p2_pool2Part0447
    gPool3p2_pool2Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0452 : BasePool := (.leaf ⟨((3745, -3970, -4990), (-5270,
    -5185, 170), (-3590, 3470, -5455)), 4, 0, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0453 : BasePool := (.leaf ⟨((6165, -180, -4080), (1836,
    -6477,
    3060), (-3648, -3564, -5355)), 0, 1, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0454 : BasePool := (.node gPool3p2_pool2Part0452
    gPool3p2_pool2Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0455 : BasePool := (.leaf ⟨((-6477, -1836, -3060), (180,
    6165,
    -4080), (3564, -3648, -5355)), 0, 1, 1, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0456 : BasePool := (.leaf ⟨((6525, 0, 3480), (-3456, 867,
    6480), (-408, -7344, 765)), 0, 1, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0457 : BasePool := (.node gPool3p2_pool2Part0455
    gPool3p2_pool2Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0458 : BasePool := (.node gPool3p2_pool2Part0454
    gPool3p2_pool2Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0459 : BasePool := (.node gPool3p2_pool2Part0451
    gPool3p2_pool2Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0460 : BasePool := (.leaf ⟨((5397, 4896, -1260), (5040,
    -5355,
    780), (-396, -1428, -7245)), 0, 1,
    3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0461 : BasePool := (.leaf ⟨((6525, 0, -3480), (-3456, 867,
    -6480), (408, 7344, 765)), 0, 1, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0462 : BasePool := (.node gPool3p2_pool2Part0460
    gPool3p2_pool2Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0463 : BasePool := (.leaf ⟨((-6699, -3132, 0), (-2268,
    4851,
    -5100), (2160, -4620, -5355)), 0, 1, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0464 : BasePool := (.leaf ⟨((-435, 5220, 5220), (4284,
    4437,
    -4080), (-6012, 2784, -3285)), 0, 1, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0465 : BasePool := (.node gPool3p2_pool2Part0463
    gPool3p2_pool2Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0466 : BasePool := (.node gPool3p2_pool2Part0462
    gPool3p2_pool2Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0467 : BasePool := (.leaf ⟨((-5427, -4236, 2700), (3540,
    -405,
    6480), (-3564, 6048, 2325)), 0, 1, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0468 : BasePool := (.leaf ⟨((-6579, 1428, -3060), (-2028,
    -7029, 1080), (-2700, 1800, 6645)), 0, 1, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0469 : BasePool := (.node gPool3p2_pool2Part0467
    gPool3p2_pool2Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0470 : BasePool := (.leaf ⟨((-5781, -4608, -180), (-1008,
    981,
    7260), (-4500, 5700, -1395)), 0, 1, 11,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0471 : BasePool := (.leaf ⟨((2763, -3816, -5700), (6840,
    1995,
    1980), (516, -6012, 4275)), 0, 1, 12,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0472 : BasePool := (.node gPool3p2_pool2Part0470
    gPool3p2_pool2Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0473 : BasePool := (.node gPool3p2_pool2Part0469
    gPool3p2_pool2Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0474 : BasePool := (.node gPool3p2_pool2Part0466
    gPool3p2_pool2Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0475 : BasePool := (.node gPool3p2_pool2Part0459
    gPool3p2_pool2Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0476 : BasePool := (.leaf ⟨((5931, 3708, 2400), (1692,
    -5619,
    4500), (4080,
    -3060, -5355)), 0, 1, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0477 : BasePool := (.leaf ⟨((-6963, -2484, 180), (-180,
    1035,
    7320), (-2484, 6888,
    -1035)), 0, 1, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0478 : BasePool := (.node gPool3p2_pool2Part0476
    gPool3p2_pool2Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0479 : BasePool := (.leaf ⟨((-765, 6480, 3480), (7344, 867,
    0), (-408, 3456,
    -6525)), 0, 1, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0480 : BasePool := (.leaf ⟨((-819, 780, 7308), (5100, 5355,
    0), (-5292, 5040, -1131)), 0,
    2, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0481 : BasePool := (.node gPool3p2_pool2Part0479
    gPool3p2_pool2Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0482 : BasePool := (.node gPool3p2_pool2Part0478
    gPool3p2_pool2Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0483 : BasePool := (.leaf ⟨((-5133, 4500, -2844), (1044,
    4725,
    5592), (5220, 3480,
    -3915)), 0, 2, 5, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0484 : BasePool := (.leaf ⟨((-6915, 720, -2520), (2448,
    -765,
    -6936), (-936, -7320, 477)),
    0, 2, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0485 : BasePool := (.node gPool3p2_pool2Part0483
    gPool3p2_pool2Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0486 : BasePool := (.leaf ⟨((-6147, -1800, -3696), (4104,
    -3075, -5328), (-240, -6480,
    3555)), 0, 2, 10, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0487 : BasePool := (.leaf ⟨((6525, 2520, 2400), (2088,
    -6915,
    1584), (2784, -720, -6813)),
    0, 2, 10, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0488 : BasePool := (.node gPool3p2_pool2Part0486
    gPool3p2_pool2Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0489 : BasePool := (.node gPool3p2_pool2Part0485
    gPool3p2_pool2Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0490 : BasePool := (.node gPool3p2_pool2Part0482
    gPool3p2_pool2Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0491 : BasePool := (.leaf ⟨((2133, -6180, -3456), (-7044,
    -1485, -1692),
    (720, 3780, -6315)), 0, 2, 11, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0492 : BasePool := (.leaf ⟨((-6435, 1080, -3480), (-2952,
    2595, 6264), (2136,
    6840, -1827)), 0, 2, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0493 : BasePool := (.node gPool3p2_pool2Part0491
    gPool3p2_pool2Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0494 : BasePool := (.leaf ⟨((4149, 3960, -4668), (6120,
    -2805,
    3060), (-132,
    -5580, -4851)), 0, 2, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0495 : BasePool := (.leaf ⟨((-3339, -3240, 5748), (1800,
    -6645, -2700), (6348, 180,
    3789)), 0, 2, 14, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0496 : BasePool := (.node gPool3p2_pool2Part0494
    gPool3p2_pool2Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0497 : BasePool := (.node gPool3p2_pool2Part0493
    gPool3p2_pool2Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0498 : BasePool := (.leaf ⟨((-5661, 4080, -2448), (-4080,
    -2205, 5760),
    (2448, 5760, 3939)), 0, 2, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0499 : BasePool := (.leaf ⟨((-6579, -3060, -1428), (-180,
    -2805, 6840),
    (-3372, 6120, 2421)), 0, 3, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0500 : BasePool := (.node gPool3p2_pool2Part0498
    gPool3p2_pool2Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0501 : BasePool := (.leaf ⟨((4437, 0, -5916), (5616, -2325,
    4212),
    (-1860, -7020, -1395)), 0, 3, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0502 : BasePool := (.leaf ⟨((6315, 3780, -720), (1692,
    -1485,
    7044), (3456,
    -6180, -2133)), 0, 3, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0503 : BasePool := (.node gPool3p2_pool2Part0501
    gPool3p2_pool2Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0504 : BasePool := (.node gPool3p2_pool2Part0500
    gPool3p2_pool2Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0505 : BasePool := (.node gPool3p2_pool2Part0497
    gPool3p2_pool2Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0506 : BasePool := (.node gPool3p2_pool2Part0490
    gPool3p2_pool2Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0507 : BasePool := (.node gPool3p2_pool2Part0475
    gPool3p2_pool2Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0508 : BasePool := (.node gPool3p2_pool2Part0444
    gPool3p2_pool2Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0509 : BasePool := (.node gPool3p2_pool2Part0381
    gPool3p2_pool2Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2Part0510 : BasePool := (.node gPool3p2_pool2Part0254
    gPool3p2_pool2Part0509)

/-- Generated certificate root. -/
noncomputable def pool2 : BasePool := gPool3p2_pool2Part0510

theorem pool2_ok : poolValid 17 29 dirs17 dirs29 pool2 = true := by
  decide +kernel

end Sun273568.Quad.Geo3
