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
noncomputable abbrev gPool3p2_pool2_part_0000 : BasePool := (.leaf ⟨((-4495, 4930, -3190), (-2030,
    2465, 6670), (5510, 4930, -145)), 3, 0, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0001 : BasePool := (.leaf ⟨((6815, -2030, 2030), (2030,
    7105,
    290), (-2030, 290, 7105)), 3, 0, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0002 : BasePool := (.node gPool3p2_pool2_part_0000
    gPool3p2_pool2_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0003 : BasePool := (.leaf ⟨((-4437, 0, 5916), (-2784,
    -6525,
    -2088), (5220, -3480, 3915)), 0, 3, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0004 : BasePool := (.leaf ⟨((-6525, 0, -3480), (2784,
    -4437,
    -5220),
    (-2088, -5916, 3915)), 0, 4, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0005 : BasePool := (.node gPool3p2_pool2_part_0003
    gPool3p2_pool2_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0006 : BasePool := (.node gPool3p2_pool2_part_0002
    gPool3p2_pool2_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0007 : BasePool := (.leaf ⟨((7395, 0, 0), (0, 6699, 3132),
    (0, -3132, 6699)), 0, 5, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0008 : BasePool := (.leaf ⟨((6545, 3230, 1190), (-2890,
    6545,
    -1870), (-1870,
    1190, 7055)), 1, 0, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0009 : BasePool := (.node gPool3p2_pool2_part_0007
    gPool3p2_pool2_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0010 : BasePool := (.leaf ⟨((2465, -4930, -4930), (170,
    -5185,
    5270), (-6970,
    -1870, -1615)), 1, 0, 0, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0011 : BasePool := (.leaf ⟨((7055, -1870, -1190), (1190,
    6545,
    -3230), (1870, 2890,
    6545)), 2, 0, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0012 : BasePool := (.node gPool3p2_pool2_part_0010
    gPool3p2_pool2_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0013 : BasePool := (.node gPool3p2_pool2_part_0009
    gPool3p2_pool2_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0014 : BasePool := (.node gPool3p2_pool2_part_0006
    gPool3p2_pool2_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0015 : BasePool := (.leaf ⟨((6545, 3230, -1190), (-2890,
    6545,
    1870), (1870, -1190, 7055)), 2, 0, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0016 : BasePool := (.leaf ⟨((2975, -5950, -3230), (-4250,
    1105,
    -5950), (5270, 4250, -2975)), 2, 0, 0, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0017 : BasePool := (.node gPool3p2_pool2_part_0015
    gPool3p2_pool2_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0018 : BasePool := (.leaf ⟨((1105, -5950, -4250), (4250,
    -2975, 5270), (-5950, -3230, 2975)), 3, 0, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0019 : BasePool := (.leaf ⟨((6545, 2890, -1870), (-3230,
    6545,
    -1190), (1190, 1870, 7055)), 3, 0, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0020 : BasePool := (.node gPool3p2_pool2_part_0018
    gPool3p2_pool2_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0021 : BasePool := (.node gPool3p2_pool2_part_0017
    gPool3p2_pool2_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0022 : BasePool := (.leaf ⟨((6545, 1870, -2890),
    (-1190, 7055, 1870), (3230, -1190, 6545)), 3, 0, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0023 : BasePool := (.leaf ⟨((3213, 4284, -5100), (-5916,
    4437, 0), (3060, 4080, 5355)), 0, 1, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0024 : BasePool := (.node gPool3p2_pool2_part_0022
    gPool3p2_pool2_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0025 : BasePool := (.leaf ⟨((-4437, 4284, 4080), (-5916,
    -3213, -3060), (0, -5100, 5355)), 0, 1, 0, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0026 : BasePool := (.leaf ⟨((-765, -408, 7344), (6120,
    -4131,
    408), (4080, 6120, 765)), 0, 6, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0027 : BasePool := (.node gPool3p2_pool2_part_0025
    gPool3p2_pool2_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0028 : BasePool := (.node gPool3p2_pool2_part_0024
    gPool3p2_pool2_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0029 : BasePool := (.node gPool3p2_pool2_part_0021
    gPool3p2_pool2_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0030 : BasePool := (.node gPool3p2_pool2_part_0014
    gPool3p2_pool2_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0031 : BasePool := (.leaf ⟨((-2805,
    -3060, 6120), (6732, -51, 3060), (-1224, 6732, 2805)), 0, 4, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0032 : BasePool := (.leaf ⟨((2805, -1224,
    -6732), (6120, -2805, 3060), (-3060, -6732, -51)), 0, 5, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0033 : BasePool := (.node gPool3p2_pool2_part_0031
    gPool3p2_pool2_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0034 : BasePool := (.leaf ⟨((-5355,
    -3060, -4080), (5100, -3213, -4284), (0, -5916, 4437)), 0, 5, 0, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0035 : BasePool := (.leaf ⟨((6699, 0,
    3132), (0, 7395, 0), (-3132, 0, 6699)), 0, 2, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0036 : BasePool := (.node gPool3p2_pool2_part_0034
    gPool3p2_pool2_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0037 : BasePool := (.node gPool3p2_pool2_part_0033
    gPool3p2_pool2_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0038 : BasePool := (.leaf ⟨((-4437, 4080,
    -4284), (0, 5355, 5100), (5916, 3060, -3213)), 0, 3, 0, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0039 : BasePool := (.leaf ⟨((5355, 1428, -4896),
    (3060, -6579, 1428), (-4080, -3060, -5355)), 0, 5, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0040 : BasePool := (.node gPool3p2_pool2_part_0038
    gPool3p2_pool2_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0041 : BasePool := (.leaf ⟨((-6477, 1836,
    -3060), (1836, -3723, -6120), (-3060, -6120, 2805)), 0, 4, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0042 : BasePool := (.leaf ⟨((-765, 408, 7344),
    (-6120, -4131, -408), (4080, -6120, 765)), 0, 5, 0, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0043 : BasePool := (.node gPool3p2_pool2_part_0041
    gPool3p2_pool2_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0044 : BasePool := (.node gPool3p2_pool2_part_0040
    gPool3p2_pool2_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0045 : BasePool := (.node gPool3p2_pool2_part_0037
    gPool3p2_pool2_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0046 : BasePool := (.leaf ⟨((5423, 4930, -986), (-1450,
    145,
    -7250), (-4814, 5510, 1073)), 4, 2, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0047 : BasePool := (.leaf ⟨((-5249,
    -4930, 1682), (4118, -2465, 5626), (-3190, 4930, 4495)), 4, 3, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0048 : BasePool := (.node gPool3p2_pool2_part_0046
    gPool3p2_pool2_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0049 : BasePool := (.leaf ⟨((5713,
    2030, -4234), (1450, -7105, -1450), (-4466, 290, -5887)), 4, 3, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0050 : BasePool := (.leaf ⟨((-2465, 986,
    6902), (2030, 7105, -290), (-6670, 1798, -2639)), 4, 6, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0051 : BasePool := (.node gPool3p2_pool2_part_0049
    gPool3p2_pool2_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0052 : BasePool := (.node gPool3p2_pool2_part_0048
    gPool3p2_pool2_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0053 : BasePool := (.leaf ⟨((1711,
    -2030, -6902), (-6902, -2465, -986), (-2030, 6670, -2465)), 1, 2, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0054 : BasePool := (.leaf ⟨((-1073,
    4814, 5510), (-986, 5423, -4930), (-7250, -1450, -145)), 4, 4, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0055 : BasePool := (.node gPool3p2_pool2_part_0053
    gPool3p2_pool2_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0056 : BasePool := (.leaf ⟨((-145,
    -3190, -6670), (-638, -6641, 3190), (-7366, 638, -145)), 1, 4, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0057 : BasePool := (.leaf ⟨((5887, -4466,
    -290), (4234, 5713, -2030), (1450, 1450, 7105)), 1, 4, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0058 : BasePool := (.node gPool3p2_pool2_part_0056
    gPool3p2_pool2_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0059 : BasePool := (.node gPool3p2_pool2_part_0055
    gPool3p2_pool2_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0060 : BasePool := (.node gPool3p2_pool2_part_0052
    gPool3p2_pool2_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0061 : BasePool := (.node gPool3p2_pool2_part_0045
    gPool3p2_pool2_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0062 : BasePool := (.node gPool3p2_pool2_part_0030
    gPool3p2_pool2_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0063 : BasePool := (.leaf ⟨((5887, 4234, 1450), (4466,
    -5713,
    -1450), (290, 2030, -7105)), 1, 4,
    15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0064 : BasePool := (.leaf ⟨((-5423, -1450, -4814), (4930,
    -145, -5510), (986, -7250, 1073)), 3, 2, 18,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0065 : BasePool := (.node gPool3p2_pool2_part_0063
    gPool3p2_pool2_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0066 : BasePool := (.leaf ⟨((-3857, 5974, -2030), (3074,
    3857,
    5510), (5510, 2030, -4495)), 1, 1, 6,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0067 : BasePool := (.leaf ⟨((-4031, 2842, -5510), (2030,
    6815,
    2030), (5858, -406, -4495)), 1, 1, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0068 : BasePool := (.node gPool3p2_pool2_part_0066
    gPool3p2_pool2_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0069 : BasePool := (.node gPool3p2_pool2_part_0065
    gPool3p2_pool2_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0070 : BasePool := (.leaf ⟨((-6641, -638, 3190), (-3190,
    -145,
    -6670), (638, -7366, -145)), 1, 1,
    16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0071 : BasePool := (.leaf ⟨((5423, -3190, 3886), (-4930,
    -4495, 3190), (986, -4930, -5423)), 2, 3, 17,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0072 : BasePool := (.node gPool3p2_pool2_part_0070
    gPool3p2_pool2_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0073 : BasePool := (.leaf ⟨((-145, -4930, -5510), (1450,
    -5423, 4814), (-7250, -986, 1073)), 2, 6, 3,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0074 : BasePool := (.leaf ⟨((4495, -5510, 2030), (-2030,
    -3857, -5974), (5510, 3074, -3857)), 2, 6, 15,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0075 : BasePool := (.node gPool3p2_pool2_part_0073
    gPool3p2_pool2_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0076 : BasePool := (.node gPool3p2_pool2_part_0072
    gPool3p2_pool2_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0077 : BasePool := (.node gPool3p2_pool2_part_0069
    gPool3p2_pool2_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0078 : BasePool := (.leaf ⟨((-7105, 1450, -1450), (2030,
    5713,
    -4234), (290, -4466,
    -5887)), 3, 6, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0079 : BasePool := (.leaf ⟨((145, -1450, -7250), (-6670,
    3103,
    -754), (3190, 6554, -1247)),
    3, 6, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0080 : BasePool := (.node gPool3p2_pool2_part_0078
    gPool3p2_pool2_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0081 : BasePool := (.leaf ⟨((4495, -4930, -3190), (-3190,
    -5423, 3886), (-4930, -986,
    -5423)), 4, 5, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0082 : BasePool := (.leaf ⟨((-6815, -2842, -406), (-2030,
    4031, 5858), (-2030, 5510,
    -4495)), 4, 5, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0083 : BasePool := (.node gPool3p2_pool2_part_0081
    gPool3p2_pool2_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0084 : BasePool := (.node gPool3p2_pool2_part_0080
    gPool3p2_pool2_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0085 : BasePool := (.leaf ⟨((-4495, -3190, 4930), (-1682,
    -5249, -4930),
    (5626, -4118, 2465)), 2, 4, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0086 : BasePool := (.leaf ⟨((2465, -6670, -2030), (6902,
    2639,
    -290), (986,
    -1798, 7105)), 2, 4, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0087 : BasePool := (.node gPool3p2_pool2_part_0085
    gPool3p2_pool2_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0088 : BasePool := (.leaf ⟨((3915, -5220, 3480), (6180,
    3915,
    -1080),
    (-1080, 3480, 6435)), 0, 0, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0089 : BasePool := (.leaf ⟨((4365, -4620, 3780), (3780,
    -1485,
    -6180), (4620,
    5580, 1485)), 0, 0, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0090 : BasePool := (.node gPool3p2_pool2_part_0088
    gPool3p2_pool2_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0091 : BasePool := (.node gPool3p2_pool2_part_0087
    gPool3p2_pool2_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0092 : BasePool := (.node gPool3p2_pool2_part_0084
    gPool3p2_pool2_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0093 : BasePool := (.node gPool3p2_pool2_part_0077
    gPool3p2_pool2_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0094 : BasePool := (.leaf ⟨((-1395, 7260, 180),
    (7020, 1395, -1860), (-1860, -180, -7155)), 0, 0, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0095 : BasePool := (.leaf ⟨((-6645, -1800, -2700),
    (1800, 3075, -6480), (2700, -6480, -2325)), 0, 0, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0096 : BasePool := (.node gPool3p2_pool2_part_0094
    gPool3p2_pool2_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0097 : BasePool := (.leaf ⟨((2595, -6840,
    -1080), (-6120, -2805, 3060), (-3240, -180, -6645)), 0, 0, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0098 : BasePool := (.leaf ⟨((7395, 0, 0), (0,
    7125, -1980), (0, 1980, 7125)), 0, 0, 17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0099 : BasePool := (.node gPool3p2_pool2_part_0097
    gPool3p2_pool2_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0100 : BasePool := (.node gPool3p2_pool2_part_0096
    gPool3p2_pool2_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0101 : BasePool := (.leaf ⟨((-145, 5510, 4930),
    (7250, 1073, -986), (-1450, 4814, -5423)), 2, 5, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0102 : BasePool := (.leaf ⟨((4495, 3190, -4930), (4930,
    -5423, 986), (-3190, -3886, -5423)), 2, 5, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0103 : BasePool := (.node gPool3p2_pool2_part_0101
    gPool3p2_pool2_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0104 : BasePool := (.leaf ⟨((7245, -1260, -780), (1380,
    7155, 1260), (540, -1380, 7245)), 0, 0, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0105 : BasePool := (.leaf ⟨((7105, 290, -2030), (1450,
    -5887,
    4234), (-1450, -4466, -5713)), 3, 5, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0106 : BasePool := (.node gPool3p2_pool2_part_0104
    gPool3p2_pool2_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0107 : BasePool := (.node gPool3p2_pool2_part_0103
    gPool3p2_pool2_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0108 : BasePool := (.node gPool3p2_pool2_part_0100
    gPool3p2_pool2_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0109 : BasePool := (.leaf ⟨((-1395, 180,
    7260), (-1860, -7155, -180), (7020, -1860, 1395)), 0, 0, 16, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0110 : BasePool := (.leaf ⟨((6525, -2520,
    2400), (3480, 4725, -4500), (0, 5100, 5355)), 0, 0, 16, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0111 : BasePool := (.node gPool3p2_pool2_part_0109
    gPool3p2_pool2_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0112 : BasePool := (.leaf ⟨((6915, -2520,
    720), (2520, 5835, -3780), (720, 3780, 6315)), 0, 0, 12, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0113 : BasePool := (.leaf ⟨((-405, -4620, -5760),
    (3060, -5355, 4080), (-6720, -2160, 2205)), 0, 0, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0114 : BasePool := (.node gPool3p2_pool2_part_0112
    gPool3p2_pool2_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0115 : BasePool := (.node gPool3p2_pool2_part_0111
    gPool3p2_pool2_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0116 : BasePool := (.leaf ⟨((7155,
    1380, -1260), (-1260, 7245, 780), (1380, -540, 7245)), 0, 0, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0117 : BasePool := (.leaf ⟨((2595, -6840,
    1080), (-6120, -2805, -3060), (3240, 180, -6645)), 0, 0, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0118 : BasePool := (.node gPool3p2_pool2_part_0116
    gPool3p2_pool2_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0119 : BasePool := (.leaf ⟨((-765,
    7320, 720), (-6120, -1035, 4020), (4080, -180, 6165)), 0, 0, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0120 : BasePool := (.leaf ⟨((3555, -5040,
    4080), (4080, 5355, 3060), (-5040, 780, 5355)), 0, 0, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0121 : BasePool := (.node gPool3p2_pool2_part_0119
    gPool3p2_pool2_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0122 : BasePool := (.node gPool3p2_pool2_part_0118
    gPool3p2_pool2_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0123 : BasePool := (.node gPool3p2_pool2_part_0115
    gPool3p2_pool2_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0124 : BasePool := (.node gPool3p2_pool2_part_0108
    gPool3p2_pool2_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0125 : BasePool := (.node gPool3p2_pool2_part_0093
    gPool3p2_pool2_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0126 : BasePool := (.node gPool3p2_pool2_part_0062
    gPool3p2_pool2_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0127 : BasePool := (.leaf ⟨((-2805, 6120, 3060), (-3960,
    1245,
    -6120), (-5580, -3960, 2805)), 0, 0,
    4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0128 : BasePool := (.leaf ⟨((4725, -4500, 3480), (5100,
    5355,
    0), (-2520, 2400, 6525)), 0, 0, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0129 : BasePool := (.node gPool3p2_pool2_part_0127
    gPool3p2_pool2_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0130 : BasePool := (.leaf ⟨((-7055, 2074, -782), (-1190,
    -1343, 7174), (1870, 6970, 1615)), 1, 6, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0131 : BasePool := (.leaf ⟨((-2465, 986, 6902), (6970, 527,
    2414), (-170, 7310, -1105)), 4, 6, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0132 : BasePool := (.node gPool3p2_pool2_part_0130
    gPool3p2_pool2_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0133 : BasePool := (.node gPool3p2_pool2_part_0129
    gPool3p2_pool2_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0134 : BasePool := (.leaf ⟨((5185, 2822, 4454), (5270,
    -2975,
    -4250), (170, 6154, -4097)), 4, 6, 0, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0135 : BasePool := (.leaf ⟨((-6525, 0, -3480), (2400,
    -5355,
    -4500), (-2520, -5100, 4725)), 0, 0, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0136 : BasePool := (.node gPool3p2_pool2_part_0134
    gPool3p2_pool2_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0137 : BasePool := (.leaf ⟨((-6525, 3480, 0), (-2520,
    -4725,
    5100), (2400, 4500, 5355)), 0, 0, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0138 : BasePool := (.leaf ⟨((-2465, 4930, 4930), (4318,
    5185,
    -3026), (-5474, 1870, -4607)), 1, 2, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0139 : BasePool := (.node gPool3p2_pool2_part_0137
    gPool3p2_pool2_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0140 : BasePool := (.node gPool3p2_pool2_part_0136
    gPool3p2_pool2_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0141 : BasePool := (.node gPool3p2_pool2_part_0133
    gPool3p2_pool2_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0142 : BasePool := (.leaf ⟨((5185, -2822, -4454), (-5270,
    -2975, -4250), (-170, 6154, -4097)), 1,
    6, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0143 : BasePool := (.leaf ⟨((-5185, 5270, 170), (5066,
    4913,
    2210), (1462, 1666, -7055)), 1, 1, 0,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0144 : BasePool := (.node gPool3p2_pool2_part_0142
    gPool3p2_pool2_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0145 : BasePool := (.leaf ⟨((-2465, 4930, 4930), (4046,
    -3247,
    5270), (5678, 4454, -1615)), 1, 1, 0,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0146 : BasePool := (.leaf ⟨((4879, -3230, 4522), (-3230,
    -6545, -1190), (4522, -1190, -5729)), 1, 2, 0,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0147 : BasePool := (.node gPool3p2_pool2_part_0145
    gPool3p2_pool2_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0148 : BasePool := (.node gPool3p2_pool2_part_0144
    gPool3p2_pool2_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0149 : BasePool := (.leaf ⟨((7055, 2210, -170), (1666,
    -4913,
    5270), (1462, -5066, -5185)),
    2, 4, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0150 : BasePool := (.leaf ⟨((4913, -5066, 2210), (-5270,
    -5185, -170), (1666, -1462, -7055)), 3, 1,
    0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0151 : BasePool := (.node gPool3p2_pool2_part_0149
    gPool3p2_pool2_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0152 : BasePool := (.leaf ⟨((6545, -1190, 3230), (-3434,
    -2737, 5950), (238, -6766, -2975)), 3, 1,
    0, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0153 : BasePool := (.leaf ⟨((-7055, 170, 2210), (1190,
    6511,
    3298), (-1870, 3502, -6239)), 4, 5, 0,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0154 : BasePool := (.node gPool3p2_pool2_part_0152
    gPool3p2_pool2_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0155 : BasePool := (.node gPool3p2_pool2_part_0151
    gPool3p2_pool2_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0156 : BasePool := (.node gPool3p2_pool2_part_0148
    gPool3p2_pool2_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0157 : BasePool := (.node gPool3p2_pool2_part_0141
    gPool3p2_pool2_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0158 : BasePool := (.leaf ⟨((-1105, -2210, 6970), (-5950,
    4369, 442), (-4250,
    -5542, -2431)), 4, 5, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0159 : BasePool := (.leaf ⟨((7055, 1666, 1462), (2210,
    -4913,
    -5066), (-170, 5270,
    -5185)), 4, 6, 0, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0160 : BasePool := (.node gPool3p2_pool2_part_0158
    gPool3p2_pool2_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0161 : BasePool := (.leaf ⟨((-6525, 0, 3480), (2400, -5355,
    4500), (2520, 5100,
    4725)), 0, 0, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0162 : BasePool := (.leaf ⟨((-5355, 3060, -4080), (-780,
    5355,
    5040), (5040, 4080, -3555)),
    0, 0, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0163 : BasePool := (.node gPool3p2_pool2_part_0161
    gPool3p2_pool2_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0164 : BasePool := (.node gPool3p2_pool2_part_0160
    gPool3p2_pool2_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0165 : BasePool := (.leaf ⟨((-2805, 6120, -3060), (-3960,
    1245, 6120), (5580, 3960,
    2805)), 0, 0, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0166 : BasePool := (.leaf ⟨((7055, 2210, 170), (1666,
    -4913,
    -5270), (-1462, 5066, -5185)),
    1, 4, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0167 : BasePool := (.node gPool3p2_pool2_part_0165
    gPool3p2_pool2_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0168 : BasePool := (.leaf ⟨((-5185, 1870, -4930), (3026,
    -4607, -4930), (-4318, -5474,
    2465)), 3, 1, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0169 : BasePool := (.leaf ⟨((-2737, 5950, 3434), (6766,
    2975,
    238), (-1190, 3230, -6545)),
    3, 2, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0170 : BasePool := (.node gPool3p2_pool2_part_0168
    gPool3p2_pool2_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0171 : BasePool := (.node gPool3p2_pool2_part_0167
    gPool3p2_pool2_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0172 : BasePool := (.node gPool3p2_pool2_part_0164
    gPool3p2_pool2_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0173 : BasePool := (.leaf ⟨((1105, 170, -7310), (6902,
    -2465,
    986), (-2414,
    -6970, -527)), 3, 2, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0174 : BasePool := (.leaf ⟨((6511, 1190, 3298), (170,
    -7055,
    2210), (3502, -1870,
    -6239)), 3, 2, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0175 : BasePool := (.node gPool3p2_pool2_part_0173
    gPool3p2_pool2_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0176 : BasePool := (.leaf ⟨((4369, -5950, -442), (-2210,
    -1105, -6970), (5542,
    4250, -2431)), 4, 3, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0177 : BasePool := (.leaf ⟨((6511, 1190, -3298), (170,
    -7055,
    -2210), (-3502, 1870,
    -6239)), 4, 3, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0178 : BasePool := (.node gPool3p2_pool2_part_0176
    gPool3p2_pool2_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0179 : BasePool := (.node gPool3p2_pool2_part_0175
    gPool3p2_pool2_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0180 : BasePool := (.leaf ⟨((-6165, -180, -4080), (4020,
    1035,
    -6120),
    (720, -7320, -765)), 0, 0, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0181 : BasePool := (.leaf ⟨((3915, 1080, -6180), (-3480,
    6435,
    -1080), (5220,
    3480, 3915)), 0, 0, 6, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0182 : BasePool := (.node gPool3p2_pool2_part_0180
    gPool3p2_pool2_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0183 : BasePool := (.leaf ⟨((-6001, -4318, 170), (-782,
    799,
    -7310), (4250,
    -5950, -1105)), 1, 1, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0184 : BasePool := (.leaf ⟨((7055, 170, 2210), (-1462,
    -5185,
    5066), (1666, -5270,
    -4913)), 1, 3, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0185 : BasePool := (.node gPool3p2_pool2_part_0183
    gPool3p2_pool2_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0186 : BasePool := (.node gPool3p2_pool2_part_0182
    gPool3p2_pool2_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0187 : BasePool := (.node gPool3p2_pool2_part_0179
    gPool3p2_pool2_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0188 : BasePool := (.node gPool3p2_pool2_part_0172
    gPool3p2_pool2_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0189 : BasePool := (.node gPool3p2_pool2_part_0157
    gPool3p2_pool2_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0190 : BasePool := (.leaf ⟨((2975, -5950, 3230),
    (6766, 2737, -1190), (-238, 3434, 6545)), 1, 4, 0, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0191 : BasePool := (.leaf ⟨((-799, -4318, -5950), (782,
    -6001, 4250), (-7310, -170, 1105)), 1, 4, 0, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0192 : BasePool := (.node gPool3p2_pool2_part_0190
    gPool3p2_pool2_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0193 : BasePool := (.leaf ⟨((-2465, 6970, 170), (986,
    527, -7310), (-6902, -2414, -1105)), 2, 4, 0, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0194 : BasePool := (.leaf ⟨((-6545, -986, -3298), (2890,
    -5423, -4114), (-1870, -4930, 5185)), 2, 5, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0195 : BasePool := (.node gPool3p2_pool2_part_0193
    gPool3p2_pool2_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0196 : BasePool := (.node gPool3p2_pool2_part_0192
    gPool3p2_pool2_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0197 : BasePool := (.leaf ⟨((5185, 1462,
    5066), (-170, -7055, 2210), (5270, -1666, -4913)), 2, 5, 0, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0198 : BasePool := (.leaf ⟨((-6001, -4250, 782),
    (-170, -1105, -7310), (4318, -5950, 799)), 3, 2, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0199 : BasePool := (.node gPool3p2_pool2_part_0197
    gPool3p2_pool2_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0200 : BasePool := (.leaf ⟨((-5185, -170, 5270),
    (1462, 7055, 1666), (-5066, 2210, -4913)), 3, 2, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0201 : BasePool := (.leaf ⟨((3281, 1870, -6358), (1870,
    6545, 2890), (6358, -2890, 2431)), 3, 3, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0202 : BasePool := (.node gPool3p2_pool2_part_0200
    gPool3p2_pool2_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0203 : BasePool := (.node gPool3p2_pool2_part_0199
    gPool3p2_pool2_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0204 : BasePool := (.node gPool3p2_pool2_part_0196
    gPool3p2_pool2_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0205 : BasePool := (.leaf ⟨((1343,
    -1190, -7174), (2074, 7055, -782), (6970, -1870, 1615)), 3, 3, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0206 : BasePool := (.leaf ⟨((7055, 1870,
    1190), (2210, -6239, -3298), (170, 3502, -6511)), 3, 6, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0207 : BasePool := (.node gPool3p2_pool2_part_0205
    gPool3p2_pool2_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0208 : BasePool := (.leaf ⟨((5185, -1870,
    -4930), (-3298, -6545, -986), (-4114, 2890, -5423)), 4, 3, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0209 : BasePool := (.leaf ⟨((-2465, 6902, 986),
    (6970, 2465, 170), (-170, 986, -7327)), 4, 5, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0210 : BasePool := (.node gPool3p2_pool2_part_0208
    gPool3p2_pool2_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0211 : BasePool := (.node gPool3p2_pool2_part_0207
    gPool3p2_pool2_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0212 : BasePool := (.leaf ⟨((-6545, 3434,
    -238), (1190, 2737, 6766), (3230, 5950, -2975)), 4, 5, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0213 : BasePool := (.leaf ⟨((-5355, 4080, -3060),
    (-5040, -3555, 4080), (780, 5040, 5355)), 0, 0, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0214 : BasePool := (.node gPool3p2_pool2_part_0212
    gPool3p2_pool2_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0215 : BasePool := (.leaf ⟨((-3285, 6480, -1380),
    (-4080, -765, 6120), (5220, 3480, 3915)), 0, 0, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0216 : BasePool := (.leaf ⟨((-4097, 2210, 5746), (-5746,
    1105, -4522), (-2210, -6970, 1105)), 3, 3, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0217 : BasePool := (.node gPool3p2_pool2_part_0215
    gPool3p2_pool2_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0218 : BasePool := (.node gPool3p2_pool2_part_0214
    gPool3p2_pool2_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0219 : BasePool := (.node gPool3p2_pool2_part_0211
    gPool3p2_pool2_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0220 : BasePool := (.node gPool3p2_pool2_part_0204
    gPool3p2_pool2_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0221 : BasePool := (.leaf ⟨((5185, -4930, 1870), (4114,
    5423,
    2890), (-3298, -986, 6545)), 3, 4, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0222 : BasePool := (.leaf ⟨((-2975,
    6698, -986), (-5270, -1615, 4930), (4250, 2686, 5423)), 3, 5, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0223 : BasePool := (.node gPool3p2_pool2_part_0221
    gPool3p2_pool2_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0224 : BasePool := (.leaf ⟨((-7055,
    170, -2210), (1190, 6511, -3298), (1870, -3502, -6239)), 3, 6, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0225 : BasePool := (.leaf ⟨((-2465, 5474,
    4318), (-4930, -4607, 3026), (4930, -1870, 5185)), 3, 6, 0, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0226 : BasePool := (.node gPool3p2_pool2_part_0224
    gPool3p2_pool2_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0227 : BasePool := (.node gPool3p2_pool2_part_0223
    gPool3p2_pool2_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0228 : BasePool := (.leaf ⟨((-3915, 6120, -1380), (-3480,
    -765, 6480), (5220, 4080, 3285)), 0, 0, 3, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0229 : BasePool := (.leaf ⟨((1265, -4030, -6070), (-5830,
    -4255, 1610), (-4370, 4510, -3905)), 1, 0, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0230 : BasePool := (.node gPool3p2_pool2_part_0228
    gPool3p2_pool2_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0231 : BasePool := (.leaf ⟨((7105, -50, 2050), (1450,
    -5105,
    -5150), (1450, 5350, -4895)), 1, 0, 14, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0232 : BasePool := (.leaf ⟨((-6545, 3430, -290), (-3230,
    -6335, -2030), (-1190, -1670, 7105)), 1, 0, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0233 : BasePool := (.node gPool3p2_pool2_part_0231
    gPool3p2_pool2_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0234 : BasePool := (.node gPool3p2_pool2_part_0230
    gPool3p2_pool2_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0235 : BasePool := (.node gPool3p2_pool2_part_0227
    gPool3p2_pool2_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0236 : BasePool := (.leaf ⟨((6305, -1010, -3730), (-1210,
    -7295, -70), (-3670, 670, -6385)), 3, 0,
    5, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0237 : BasePool := (.leaf ⟨((-3695, 6230, -1490), (2270,
    -335,
    -7030), (-5990, -3970, -1745)), 3, 0, 10,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0238 : BasePool := (.node gPool3p2_pool2_part_0236
    gPool3p2_pool2_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0239 : BasePool := (.leaf ⟨((-7265, -1330, -370), (-170,
    -1105, 7310), (-1370, 7190, 1055)), 4, 0,
    6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0240 : BasePool := (.leaf ⟨((-5105, 3170, 4310), (1930,
    -4465,
    5570), (4990, 4970, 2255)), 4, 0, 6,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0241 : BasePool := (.node gPool3p2_pool2_part_0239
    gPool3p2_pool2_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0242 : BasePool := (.node gPool3p2_pool2_part_0238
    gPool3p2_pool2_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0243 : BasePool := (.leaf ⟨((-545, 6890, 2630), (-6110,
    1055,
    -4030), (-4130, -2470, 5615)),
    4, 0, 6, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0244 : BasePool := (.leaf ⟨((6545, 1870, 2890), (-470,
    -5665,
    4730), (3410, -4370, -4895)), 4, 0,
    7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0245 : BasePool := (.node gPool3p2_pool2_part_0243
    gPool3p2_pool2_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0246 : BasePool := (.leaf ⟨((-5105, 4310, 3170), (4990,
    2255,
    4970), (1930, 5570, -4465)), 4, 0,
    7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0247 : BasePool := (.leaf ⟨((-7105, -2030, -290), (-1270,
    3535, 6370), (-1610, 6170, -3745)), 4, 0, 10,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0248 : BasePool := (.node gPool3p2_pool2_part_0246
    gPool3p2_pool2_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0249 : BasePool := (.node gPool3p2_pool2_part_0245
    gPool3p2_pool2_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0250 : BasePool := (.node gPool3p2_pool2_part_0242
    gPool3p2_pool2_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0251 : BasePool := (.node gPool3p2_pool2_part_0235
    gPool3p2_pool2_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0252 : BasePool := (.node gPool3p2_pool2_part_0220
    gPool3p2_pool2_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0253 : BasePool := (.node gPool3p2_pool2_part_0189
    gPool3p2_pool2_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0254 : BasePool := (.node gPool3p2_pool2_part_0126
    gPool3p2_pool2_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0255 : BasePool := (.leaf ⟨((5615, 2470, -4130),
    (-4030, -1055, -6110), (-2630, 6890, 545)), 4, 0, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0256 : BasePool := (.leaf ⟨((-4145, 5630, -2410),
    (2870, -785, -6770), (-5410, -4730, -1745)), 4, 0, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0257 : BasePool := (.node gPool3p2_pool2_part_0255
    gPool3p2_pool2_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0258 : BasePool := (.leaf ⟨((7105, 1450,
    1450), (2050, -4895, -5150), (-50, 5350, -5105)), 1, 0, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0259 : BasePool := (.leaf ⟨((-3295, -1090, 6530),
    (5510, -4495, 2030), (3670, 5770, 2815)), 1, 0, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0260 : BasePool := (.node gPool3p2_pool2_part_0258
    gPool3p2_pool2_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0261 : BasePool := (.node gPool3p2_pool2_part_0257
    gPool3p2_pool2_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0262 : BasePool := (.leaf ⟨((7055, 890,
    2030), (-2210, 2305, 6670), (170, -6970, 2465)), 1, 0, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0263 : BasePool := (.leaf ⟨((3745, 3970, -4990),
    (5270, -5185, -170), (-3590, -3470, -5455)), 2, 0, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0264 : BasePool := (.node gPool3p2_pool2_part_0262
    gPool3p2_pool2_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0265 : BasePool := (.leaf ⟨((-6815, -2030,
    2030), (-2870, 4945, -4690), (-70, -5110, -5345)), 2, 0, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0266 : BasePool := (.leaf ⟨((-5215, 2570, 4570),
    (5230, 2095, 4790), (370, 6610, -3295)), 2, 0, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0267 : BasePool := (.node gPool3p2_pool2_part_0265
    gPool3p2_pool2_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0268 : BasePool := (.node gPool3p2_pool2_part_0264
    gPool3p2_pool2_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0269 : BasePool := (.node gPool3p2_pool2_part_0261
    gPool3p2_pool2_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0270 : BasePool := (.leaf ⟨((-2785, 6830, -530), (3430,
    895,
    -6490), (-5930, -2690, -3505)), 2, 0, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0271 : BasePool := (.leaf ⟨((-6385, -670, 3670), (-70,
    7295,
    1210), (-3730, 1010, -6305)), 2, 0, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0272 : BasePool := (.node gPool3p2_pool2_part_0270
    gPool3p2_pool2_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0273 : BasePool := (.leaf ⟨((-5825, -230, 4550), (-3950,
    -3425, -5230), (2270, -6550, 2575)), 2, 0, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0274 : BasePool := (.leaf ⟨((-2305, 6970, 890), (-6670,
    -2465,
    2030), (2210, -170, 7055)), 3, 0, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0275 : BasePool := (.node gPool3p2_pool2_part_0273
    gPool3p2_pool2_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0276 : BasePool := (.node gPool3p2_pool2_part_0272
    gPool3p2_pool2_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0277 : BasePool := (.leaf ⟨((-1825, 2350, 6770), (-5770,
    -4625, 50), (4250, -5270, 2975)), 3, 0, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0278 : BasePool := (.leaf ⟨((7135, 230, 1930), (530, -7295,
    -1090), (1870, 1190, -7055)), 3, 0, 8, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0279 : BasePool := (.node gPool3p2_pool2_part_0277
    gPool3p2_pool2_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0280 : BasePool := (.leaf ⟨((-6385, 670, -3670), (70, 7295,
    1210), (3730, 1010, -6305)), 3, 0, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0281 : BasePool := (.leaf ⟨((-4625,
    50, 5770), (5270, -2975, 4250), (2350, 6770, 1825)), 3, 0, 11, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0282 : BasePool := (.node gPool3p2_pool2_part_0280
    gPool3p2_pool2_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0283 : BasePool := (.node gPool3p2_pool2_part_0279
    gPool3p2_pool2_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0284 : BasePool := (.node gPool3p2_pool2_part_0276
    gPool3p2_pool2_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0285 : BasePool := (.node gPool3p2_pool2_part_0269
    gPool3p2_pool2_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0286 : BasePool := (.leaf ⟨((-5455, -3590, 3470), (-4990,
    3745, -3970), (170, -5270, -5185)), 3, 0, 15,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0287 : BasePool := (.leaf ⟨((-6545, -2290, -2570), (-2890,
    6655, 1430), (1870, 2270, -6785)), 3, 0, 17,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0288 : BasePool := (.node gPool3p2_pool2_part_0286
    gPool3p2_pool2_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0289 : BasePool := (.leaf ⟨((-6145, -3470, -2210), (-2470,
    -65, 6970), (-3290, 6530, -1105)), 4, 0,
    1, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0290 : BasePool := (.leaf ⟨((-2305, -890, 6970), (-2210,
    7055,
    170), (-6670, -2030, -2465)), 4, 0, 4,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0291 : BasePool := (.node gPool3p2_pool2_part_0289
    gPool3p2_pool2_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0292 : BasePool := (.node gPool3p2_pool2_part_0288
    gPool3p2_pool2_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0293 : BasePool := (.leaf ⟨((5105, 3250, -4250), (4250,
    1105,
    5950), (3250, -6550, -1105)),
    4, 0, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0294 : BasePool := (.leaf ⟨((4625, 2350, -5270), (5770,
    -1825,
    4250), (50, -6770, -2975)), 4, 0, 4,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0295 : BasePool := (.node gPool3p2_pool2_part_0293
    gPool3p2_pool2_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0296 : BasePool := (.leaf ⟨((-1745, -2410, 6770), (-5410,
    -4145, -2870), (4730, -5630, -785)), 4, 0,
    5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0297 : BasePool := (.leaf ⟨((3535, -6370, -1270), (-6170,
    -3745, 1610), (-2030, 290, -7105)), 4, 0, 5,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0298 : BasePool := (.node gPool3p2_pool2_part_0296
    gPool3p2_pool2_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0299 : BasePool := (.node gPool3p2_pool2_part_0295
    gPool3p2_pool2_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0300 : BasePool := (.node gPool3p2_pool2_part_0292
    gPool3p2_pool2_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0301 : BasePool := (.leaf ⟨((3905, 790, -6230), (-3890,
    -5455,
    -3130), (-4930, 4930,
    -2465)), 4, 0, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0302 : BasePool := (.leaf ⟨((-145, 6670, 3190), (-230,
    3185,
    -6670), (-7390, -230, 145)),
    4, 0, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0303 : BasePool := (.node gPool3p2_pool2_part_0301
    gPool3p2_pool2_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0304 : BasePool := (.leaf ⟨((-1855, -350, 7150), (-2650,
    6895,
    -350), (-6650, -2650,
    -1855)), 4, 0, 7, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0305 : BasePool := (.leaf ⟨((-785, 4730, 5630), (6770,
    -1745,
    2410), (2870, 5410, -4145)),
    4, 0, 10, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0306 : BasePool := (.node gPool3p2_pool2_part_0304
    gPool3p2_pool2_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0307 : BasePool := (.node gPool3p2_pool2_part_0303
    gPool3p2_pool2_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0308 : BasePool := (.leaf ⟨((6385, -3730, -70), (-3670,
    -6305,
    1210), (-670,
    -1010, -7295)), 4, 0, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0309 : BasePool := (.leaf ⟨((385, 470, 7370), (3170, 6655,
    -590), (-6670, 3190,
    145)), 4, 0, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0310 : BasePool := (.node gPool3p2_pool2_part_0308
    gPool3p2_pool2_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0311 : BasePool := (.leaf ⟨((1055, -7190, -1370), (7310,
    1105,
    -170), (370, -1330,
    7265)), 4, 0, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0312 : BasePool := (.leaf ⟨((-4255, -1610, 5830), (-4510,
    -3905, -4370), (4030, -6070,
    1265)), 4, 0, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0313 : BasePool := (.node gPool3p2_pool2_part_0311
    gPool3p2_pool2_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0314 : BasePool := (.node gPool3p2_pool2_part_0310
    gPool3p2_pool2_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0315 : BasePool := (.node gPool3p2_pool2_part_0307
    gPool3p2_pool2_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0316 : BasePool := (.node gPool3p2_pool2_part_0300
    gPool3p2_pool2_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0317 : BasePool := (.node gPool3p2_pool2_part_0285
    gPool3p2_pool2_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0318 : BasePool := (.leaf ⟨((5215, -370, -5230),
    (-4570, 3295, -4790), (2570, 6610, 2095)), 4, 0, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0319 : BasePool := (.leaf ⟨((6895, -2650, 350), (-350,
    -1855, -7150), (2650, 6650, -1855)), 4, 0, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0320 : BasePool := (.node gPool3p2_pool2_part_0318
    gPool3p2_pool2_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0321 : BasePool := (.leaf ⟨((3505, -6490, 530), (2690,
    895, -6830), (5930, 3430, 2785)), 4, 0, 15, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0322 : BasePool := (.leaf ⟨((-7055, -170, -2210), (-2030,
    -2465,
    6670), (-890, 6970, 2305)), 1, 0, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0323 : BasePool := (.node gPool3p2_pool2_part_0321
    gPool3p2_pool2_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0324 : BasePool := (.node gPool3p2_pool2_part_0320
    gPool3p2_pool2_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0325 : BasePool := (.leaf ⟨((-5185, 170, 5270), (5230,
    1105, 5110), (-670, 7310, -895)), 1, 0, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0326 : BasePool := (.leaf ⟨((-6655, 2270, -2290), (-1430,
    -6785,
    -2570), (-2890, -1870, 6545)), 1, 0, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0327 : BasePool := (.node gPool3p2_pool2_part_0325
    gPool3p2_pool2_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0328 : BasePool := (.leaf ⟨((-6305, -1430, -3590), (-3170,
    -2015, 6370), (-2210, 6970, 1105)), 1, 0, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0329 : BasePool := (.leaf ⟨((7105, 2050, -50), (1450,
    -4895,
    5350), (1450, -5150, -5105)), 1, 0, 16, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0330 : BasePool := (.node gPool3p2_pool2_part_0328
    gPool3p2_pool2_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0331 : BasePool := (.node gPool3p2_pool2_part_0327
    gPool3p2_pool2_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0332 : BasePool := (.node gPool3p2_pool2_part_0324
    gPool3p2_pool2_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0333 : BasePool := (.leaf ⟨((-7055, -2210,
    -170), (-1190, 4255, -5930), (1870, -5630, -4415)), 1, 0, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0334 : BasePool := (.leaf ⟨((6305, 3170,
    -2210), (-1430, -2015, -6970), (-3590, 6370, -1105)), 2, 0, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0335 : BasePool := (.node gPool3p2_pool2_part_0333
    gPool3p2_pool2_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0336 : BasePool := (.leaf ⟨((-2305,
    890, 6970), (2210, 7055, -170), (-6670, 2030, -2465)), 2, 0, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0337 : BasePool := (.leaf ⟨((1105, -7310,
    170), (5110, 895, 5270), (-5230, -670, 5185)), 2, 0, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0338 : BasePool := (.node gPool3p2_pool2_part_0336
    gPool3p2_pool2_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0339 : BasePool := (.node gPool3p2_pool2_part_0335
    gPool3p2_pool2_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0340 : BasePool := (.leaf ⟨((2305,
    -2210, -6670), (890, 7055, -2030), (6970, -170, 2465)), 2, 0, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0341 : BasePool := (.leaf ⟨((7135, 1870,
    530), (1930, -7055, -1090), (230, 1190, -7295)), 2, 0, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0342 : BasePool := (.node gPool3p2_pool2_part_0340
    gPool3p2_pool2_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0343 : BasePool := (.leaf ⟨((-895, 7310,
    670), (5110, 1105, -5230), (-5270, -170, -5185)), 2, 0, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0344 : BasePool := (.leaf ⟨((-7295, -1190, 230),
    (1090, -7055, -1930), (530, -1870, 7135)), 2, 0, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0345 : BasePool := (.node gPool3p2_pool2_part_0343
    gPool3p2_pool2_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0346 : BasePool := (.node gPool3p2_pool2_part_0342
    gPool3p2_pool2_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0347 : BasePool := (.node gPool3p2_pool2_part_0339
    gPool3p2_pool2_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0348 : BasePool := (.node gPool3p2_pool2_part_0332
    gPool3p2_pool2_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0349 : BasePool := (.leaf ⟨((4975, -4730, 2750), (-2750,
    -5375, -4270), (4730, 1850, -5375)), 2, 0, 5, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0350 : BasePool := (.leaf ⟨((4495, -5390, 2330), (-3190,
    -4705, -4730), (4930, 1870, -5185)), 2, 0, 6, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0351 : BasePool := (.node gPool3p2_pool2_part_0349
    gPool3p2_pool2_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0352 : BasePool := (.leaf ⟨((3535, 1270, -6370), (2030,
    -7105,
    -290), (-6170, -1610, -3745)), 2, 0, 7,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0353 : BasePool := (.leaf ⟨((-1105, 2210, 6970), (3290,
    -6145,
    2470), (6530, 3470, -65)), 2, 0, 11, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0354 : BasePool := (.node gPool3p2_pool2_part_0352
    gPool3p2_pool2_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0355 : BasePool := (.node gPool3p2_pool2_part_0351
    gPool3p2_pool2_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0356 : BasePool := (.leaf ⟨((4145, 3890, -4730), (4390,
    2095,
    5570), (4270, -5930, -1135)), 2, 0,
    12, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0357 : BasePool := (.leaf ⟨((3745, -6170, 1610), (-6370,
    -3535, 1270), (-290, -2030, -7105)), 2, 0, 16,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0358 : BasePool := (.node gPool3p2_pool2_part_0356
    gPool3p2_pool2_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0359 : BasePool := (.leaf ⟨((7055, 890, -2030), (-2210,
    2305,
    -6670), (-170, 6970, 2465)), 2, 0, 17,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0360 : BasePool := (.leaf ⟨((-1105, -6370, -3590), (6970,
    -2015, 1430), (-2210, -3170, 6305)), 2, 0, 17,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0361 : BasePool := (.node gPool3p2_pool2_part_0359
    gPool3p2_pool2_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0362 : BasePool := (.node gPool3p2_pool2_part_0358
    gPool3p2_pool2_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0363 : BasePool := (.node gPool3p2_pool2_part_0355
    gPool3p2_pool2_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0364 : BasePool := (.leaf ⟨((-5185, 1870, -4930), (4570,
    -1855, -5510), (-2630,
    -6910, 145)), 3, 0, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0365 : BasePool := (.leaf ⟨((-2735, -3730, 5770), (-5930,
    -1855, -4010), (3470, -6110,
    -2305)), 3, 0, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0366 : BasePool := (.node gPool3p2_pool2_part_0364
    gPool3p2_pool2_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0367 : BasePool := (.leaf ⟨((-6145, -3290, -2470), (-2210,
    -1105, 6970), (-3470,
    6530, -65)), 3, 0, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0368 : BasePool := (.leaf ⟨((3505, -6490, -530), (2690,
    895,
    6830), (-5930, -3430,
    2785)), 3, 0, 16, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0369 : BasePool := (.node gPool3p2_pool2_part_0367
    gPool3p2_pool2_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0370 : BasePool := (.node gPool3p2_pool2_part_0366
    gPool3p2_pool2_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0371 : BasePool := (.leaf ⟨((-7055, -1090, 1930), (1190,
    -7295, 230),
    (1870, 530, 7135)), 3, 0, 18, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0372 : BasePool := (.leaf ⟨((7105, 1670, 1190), (2030,
    -6335,
    -3230), (290,
    3430, -6545)), 4, 0, 1, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0373 : BasePool := (.node gPool3p2_pool2_part_0371
    gPool3p2_pool2_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0374 : BasePool := (.leaf ⟨((2095, -7090, 170), (-2410,
    -545,
    6970), (-6670,
    -2030, -2465)), 4, 0, 4, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0375 : BasePool := (.leaf ⟨((5345, 3010, -4130), (-1190,
    6545,
    3230), (4970, -1670,
    5215)), 4, 0, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0376 : BasePool := (.node gPool3p2_pool2_part_0374
    gPool3p2_pool2_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0377 : BasePool := (.node gPool3p2_pool2_part_0373
    gPool3p2_pool2_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0378 : BasePool := (.node gPool3p2_pool2_part_0370
    gPool3p2_pool2_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0379 : BasePool := (.node gPool3p2_pool2_part_0363
    gPool3p2_pool2_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0380 : BasePool := (.node gPool3p2_pool2_part_0348
    gPool3p2_pool2_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0381 : BasePool := (.node gPool3p2_pool2_part_0317
    gPool3p2_pool2_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0382 : BasePool := (.leaf ⟨((-6145, 1150,
    -3950), (-3850, 895, 6250), (1450, 7250, -145)), 4, 0, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0383 : BasePool := (.leaf ⟨((-6305, -3670, -1210),
    (-3730, 6385, 70), (1010, 670, -7295)), 4, 0, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0384 : BasePool := (.node gPool3p2_pool2_part_0382
    gPool3p2_pool2_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0385 : BasePool := (.leaf ⟨((4655, 3430, -4610),
    (1330, -6415, -3430), (-5590, 1330, -4655)), 4, 0, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0386 : BasePool := (.leaf ⟨((-6645, -3060, 1080),
    (-2484, 3213, -6180), (2088, -5916, -3915)), 0, 1, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0387 : BasePool := (.node gPool3p2_pool2_part_0385
    gPool3p2_pool2_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0388 : BasePool := (.node gPool3p2_pool2_part_0384
    gPool3p2_pool2_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0389 : BasePool := (.leaf ⟨((51,
    -6732, -3060), (-5868, -1899, 4080), (-4500, 2400, -5355)), 0, 1, 4, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0390 : BasePool := (.leaf ⟨((4725,
    -4500, -3480), (-5076, -1293, -5220), (2568, 5724, -3915)), 0, 1, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0391 : BasePool := (.node gPool3p2_pool2_part_0389
    gPool3p2_pool2_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0392 : BasePool := (.leaf ⟨((-4053, 5796, 2160), (-3780,
    -4365, 4620), (4896, 1428, 5355)), 0, 1, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0393 : BasePool := (.leaf ⟨((-435, 5220, 5220), (-5796,
    2997,
    -3480), (-4572, -4296, 3915)), 0, 1, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0394 : BasePool := (.node gPool3p2_pool2_part_0392
    gPool3p2_pool2_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0395 : BasePool := (.node gPool3p2_pool2_part_0391
    gPool3p2_pool2_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0396 : BasePool := (.node gPool3p2_pool2_part_0388
    gPool3p2_pool2_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0397 : BasePool := (.leaf ⟨((5355, -3060, -4080), (1044,
    -5133, 5220), (-4992, -4356, -3285)), 0,
    1, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0398 : BasePool := (.leaf ⟨((6147, -4104, 240), (1800,
    3075,
    6480), (-3696, -5328, 3555)), 0, 1, 12,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0399 : BasePool := (.node gPool3p2_pool2_part_0397
    gPool3p2_pool2_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0400 : BasePool := (.leaf ⟨((-4437, 2784, -5220), (4080,
    6165,
    -180), (4284, -2988, -5235)), 0, 1,
    17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0401 : BasePool := (.leaf ⟨((7293, -576, -1080), (0, -6525,
    3480), (-1224, -3432, -6435)), 0, 1, 18,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0402 : BasePool := (.node gPool3p2_pool2_part_0400
    gPool3p2_pool2_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0403 : BasePool := (.node gPool3p2_pool2_part_0399
    gPool3p2_pool2_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0404 : BasePool := (.leaf ⟨((-6147, -4080, -504), (-1104,
    765,
    7272), (-3960, 6120, -1245)),
    0, 3, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0405 : BasePool := (.leaf ⟨((-1035, 180, 7320), (2484,
    6963,
    180), (-6888, 2484, -1035)), 0, 4, 8,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0406 : BasePool := (.node gPool3p2_pool2_part_0404
    gPool3p2_pool2_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0407 : BasePool := (.leaf ⟨((-6915, -1584, 2088), (-720,
    6813,
    2784), (-2520, 2400, -6525)), 0, 5,
    5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0408 : BasePool := (.leaf ⟨((-7245, -780, 1260), (780,
    3339,
    6552), (-1260, 6552, -3189)), 0, 5, 8,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0409 : BasePool := (.node gPool3p2_pool2_part_0407
    gPool3p2_pool2_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0410 : BasePool := (.node gPool3p2_pool2_part_0406
    gPool3p2_pool2_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0411 : BasePool := (.node gPool3p2_pool2_part_0403
    gPool3p2_pool2_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0412 : BasePool := (.node gPool3p2_pool2_part_0396
    gPool3p2_pool2_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0413 : BasePool := (.leaf ⟨((2325, 3564, -6048), (-2700,
    -5427, -4236),
    (-6480, 3540, -405)), 0, 5, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0414 : BasePool := (.leaf ⟨((-7245, 1476, -132), (540,
    3243,
    6624), (1380,
    6480, -3285)), 0, 5, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0415 : BasePool := (.node gPool3p2_pool2_part_0413
    gPool3p2_pool2_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0416 : BasePool := (.leaf ⟨((-7395, 0, 0), (0, -4221,
    6072),
    (0, 6072,
    4221)), 0, 5, 17, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0417 : BasePool := (.leaf ⟨((-3075, 6264, 2448), (1800,
    -1827,
    6936), (6480, 3480, -765)),
    0, 6, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0418 : BasePool := (.node gPool3p2_pool2_part_0416
    gPool3p2_pool2_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0419 : BasePool := (.node gPool3p2_pool2_part_0415
    gPool3p2_pool2_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0420 : BasePool := (.leaf ⟨((435, -6012, -4284), (5220,
    3285,
    -4080), (5220, -2784,
    4437)), 0, 6, 4, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0421 : BasePool := (.leaf ⟨((-6315, 1692, -3456), (3780,
    1485,
    -6180), (-720, -7044,
    -2133)), 0, 6, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0422 : BasePool := (.node gPool3p2_pool2_part_0420
    gPool3p2_pool2_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0423 : BasePool := (.leaf ⟨((-2595, 2952, 6264), (-1080,
    6435,
    -3480), (-6840,
    -2136, -1827)), 0, 6, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0424 : BasePool := (.leaf ⟨((5355, 5040, 780), (0, -1131,
    7308), (5100, -5292,
    -819)), 0, 6, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0425 : BasePool := (.node gPool3p2_pool2_part_0423
    gPool3p2_pool2_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0426 : BasePool := (.node gPool3p2_pool2_part_0422
    gPool3p2_pool2_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0427 : BasePool := (.node gPool3p2_pool2_part_0419
    gPool3p2_pool2_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0428 : BasePool := (.leaf ⟨((4495, -5510, -2030), (-5710,
    -3505,
    -3130), (1370, 3470, -6385)), 1, 0, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0429 : BasePool := (.leaf ⟨((2465, -6970, -170), (6670,
    2305,
    2210),
    (-2030, -890, 7055)), 2, 0, 1, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0430 : BasePool := (.node gPool3p2_pool2_part_0428
    gPool3p2_pool2_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0431 : BasePool := (.leaf ⟨((-1825, 4250, 5770), (-6770,
    -2975, 50),
    (2350, -5270, 4625)), 2, 0, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0432 : BasePool := (.leaf ⟨((2095, -170, -7090), (6670,
    -2465,
    2030), (-2410,
    -6970, -545)), 2, 0, 3, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0433 : BasePool := (.node gPool3p2_pool2_part_0431
    gPool3p2_pool2_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0434 : BasePool := (.node gPool3p2_pool2_part_0430
    gPool3p2_pool2_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0435 : BasePool := (.leaf ⟨((1855, -6650, -2650), (7150,
    1855,
    350),
    (350, -2650, 6895)), 2, 0, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0436 : BasePool := (.leaf ⟨((-1615, -1630, 7030), (5270,
    4655,
    2290), (-4930,
    5510, 145)), 2, 0, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0437 : BasePool := (.node gPool3p2_pool2_part_0435
    gPool3p2_pool2_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0438 : BasePool := (.leaf ⟨((5185, 3970, 3470), (-5270,
    3745,
    3590), (170,
    -4990, 5455)), 2, 0, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0439 : BasePool := (.leaf ⟨((-2465, 6670, 2030), (-6970,
    -2305, -890), (-170, -2210,
    7055)), 2, 0, 18, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0440 : BasePool := (.node gPool3p2_pool2_part_0438
    gPool3p2_pool2_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0441 : BasePool := (.node gPool3p2_pool2_part_0437
    gPool3p2_pool2_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0442 : BasePool := (.node gPool3p2_pool2_part_0434
    gPool3p2_pool2_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0443 : BasePool := (.node gPool3p2_pool2_part_0427
    gPool3p2_pool2_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0444 : BasePool := (.node gPool3p2_pool2_part_0412
    gPool3p2_pool2_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0445 : BasePool := (.leaf ⟨((-335, 6230, 3970),
    (-2270, 3695, -5990), (-7030, -1490, 1745)), 3, 0, 7, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0446 : BasePool := (.leaf ⟨((4495, 2330, -5390),
    (4930, -5185, 1870), (-3190, -4730, -4705)), 3, 0, 7, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0447 : BasePool := (.node gPool3p2_pool2_part_0445
    gPool3p2_pool2_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0448 : BasePool := (.leaf ⟨((5455, -4930,
    -790), (-3130, -2465, -6230), (3890, 4930, -3905)), 4, 0, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0449 : BasePool := (.leaf ⟨((-7265, -370,
    -1330), (-1370, 1055, 7190), (-170, 7310, -1105)), 4, 0, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0450 : BasePool := (.node gPool3p2_pool2_part_0448
    gPool3p2_pool2_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0451 : BasePool := (.node gPool3p2_pool2_part_0447
    gPool3p2_pool2_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0452 : BasePool := (.leaf ⟨((3745, -3970, -4990), (-5270,
    -5185, 170), (-3590, 3470, -5455)), 4, 0, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0453 : BasePool := (.leaf ⟨((6165, -180, -4080), (1836,
    -6477,
    3060), (-3648, -3564, -5355)), 0, 1, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0454 : BasePool := (.node gPool3p2_pool2_part_0452
    gPool3p2_pool2_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0455 : BasePool := (.leaf ⟨((-6477, -1836, -3060), (180,
    6165,
    -4080), (3564, -3648, -5355)), 0, 1, 1, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0456 : BasePool := (.leaf ⟨((6525, 0, 3480), (-3456, 867,
    6480), (-408, -7344, 765)), 0, 1, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0457 : BasePool := (.node gPool3p2_pool2_part_0455
    gPool3p2_pool2_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0458 : BasePool := (.node gPool3p2_pool2_part_0454
    gPool3p2_pool2_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0459 : BasePool := (.node gPool3p2_pool2_part_0451
    gPool3p2_pool2_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0460 : BasePool := (.leaf ⟨((5397, 4896, -1260), (5040,
    -5355,
    780), (-396, -1428, -7245)), 0, 1,
    3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0461 : BasePool := (.leaf ⟨((6525, 0, -3480), (-3456, 867,
    -6480), (408, 7344, 765)), 0, 1, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0462 : BasePool := (.node gPool3p2_pool2_part_0460
    gPool3p2_pool2_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0463 : BasePool := (.leaf ⟨((-6699, -3132, 0), (-2268,
    4851,
    -5100), (2160, -4620, -5355)), 0, 1, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0464 : BasePool := (.leaf ⟨((-435, 5220, 5220), (4284,
    4437,
    -4080), (-6012, 2784, -3285)), 0, 1, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0465 : BasePool := (.node gPool3p2_pool2_part_0463
    gPool3p2_pool2_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0466 : BasePool := (.node gPool3p2_pool2_part_0462
    gPool3p2_pool2_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0467 : BasePool := (.leaf ⟨((-5427, -4236, 2700), (3540,
    -405,
    6480), (-3564, 6048, 2325)), 0, 1, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0468 : BasePool := (.leaf ⟨((-6579, 1428, -3060), (-2028,
    -7029, 1080), (-2700, 1800, 6645)), 0, 1, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0469 : BasePool := (.node gPool3p2_pool2_part_0467
    gPool3p2_pool2_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0470 : BasePool := (.leaf ⟨((-5781, -4608, -180), (-1008,
    981,
    7260), (-4500, 5700, -1395)), 0, 1, 11,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0471 : BasePool := (.leaf ⟨((2763, -3816, -5700), (6840,
    1995,
    1980), (516, -6012, 4275)), 0, 1, 12,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0472 : BasePool := (.node gPool3p2_pool2_part_0470
    gPool3p2_pool2_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0473 : BasePool := (.node gPool3p2_pool2_part_0469
    gPool3p2_pool2_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0474 : BasePool := (.node gPool3p2_pool2_part_0466
    gPool3p2_pool2_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0475 : BasePool := (.node gPool3p2_pool2_part_0459
    gPool3p2_pool2_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0476 : BasePool := (.leaf ⟨((5931, 3708, 2400), (1692,
    -5619,
    4500), (4080,
    -3060, -5355)), 0, 1, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0477 : BasePool := (.leaf ⟨((-6963, -2484, 180), (-180,
    1035,
    7320), (-2484, 6888,
    -1035)), 0, 1, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0478 : BasePool := (.node gPool3p2_pool2_part_0476
    gPool3p2_pool2_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0479 : BasePool := (.leaf ⟨((-765, 6480, 3480), (7344, 867,
    0), (-408, 3456,
    -6525)), 0, 1, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0480 : BasePool := (.leaf ⟨((-819, 780, 7308), (5100, 5355,
    0), (-5292, 5040, -1131)), 0,
    2, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0481 : BasePool := (.node gPool3p2_pool2_part_0479
    gPool3p2_pool2_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0482 : BasePool := (.node gPool3p2_pool2_part_0478
    gPool3p2_pool2_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0483 : BasePool := (.leaf ⟨((-5133, 4500, -2844), (1044,
    4725,
    5592), (5220, 3480,
    -3915)), 0, 2, 5, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0484 : BasePool := (.leaf ⟨((-6915, 720, -2520), (2448,
    -765,
    -6936), (-936, -7320, 477)),
    0, 2, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0485 : BasePool := (.node gPool3p2_pool2_part_0483
    gPool3p2_pool2_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0486 : BasePool := (.leaf ⟨((-6147, -1800, -3696), (4104,
    -3075, -5328), (-240, -6480,
    3555)), 0, 2, 10, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0487 : BasePool := (.leaf ⟨((6525, 2520, 2400), (2088,
    -6915,
    1584), (2784, -720, -6813)),
    0, 2, 10, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0488 : BasePool := (.node gPool3p2_pool2_part_0486
    gPool3p2_pool2_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0489 : BasePool := (.node gPool3p2_pool2_part_0485
    gPool3p2_pool2_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0490 : BasePool := (.node gPool3p2_pool2_part_0482
    gPool3p2_pool2_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0491 : BasePool := (.leaf ⟨((2133, -6180, -3456), (-7044,
    -1485, -1692),
    (720, 3780, -6315)), 0, 2, 11, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0492 : BasePool := (.leaf ⟨((-6435, 1080, -3480), (-2952,
    2595, 6264), (2136,
    6840, -1827)), 0, 2, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0493 : BasePool := (.node gPool3p2_pool2_part_0491
    gPool3p2_pool2_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0494 : BasePool := (.leaf ⟨((4149, 3960, -4668), (6120,
    -2805,
    3060), (-132,
    -5580, -4851)), 0, 2, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0495 : BasePool := (.leaf ⟨((-3339, -3240, 5748), (1800,
    -6645, -2700), (6348, 180,
    3789)), 0, 2, 14, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0496 : BasePool := (.node gPool3p2_pool2_part_0494
    gPool3p2_pool2_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0497 : BasePool := (.node gPool3p2_pool2_part_0493
    gPool3p2_pool2_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0498 : BasePool := (.leaf ⟨((-5661, 4080, -2448), (-4080,
    -2205, 5760),
    (2448, 5760, 3939)), 0, 2, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0499 : BasePool := (.leaf ⟨((-6579, -3060, -1428), (-180,
    -2805, 6840),
    (-3372, 6120, 2421)), 0, 3, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0500 : BasePool := (.node gPool3p2_pool2_part_0498
    gPool3p2_pool2_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0501 : BasePool := (.leaf ⟨((4437, 0, -5916), (5616, -2325,
    4212),
    (-1860, -7020, -1395)), 0, 3, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0502 : BasePool := (.leaf ⟨((6315, 3780, -720), (1692,
    -1485,
    7044), (3456,
    -6180, -2133)), 0, 3, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0503 : BasePool := (.node gPool3p2_pool2_part_0501
    gPool3p2_pool2_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0504 : BasePool := (.node gPool3p2_pool2_part_0500
    gPool3p2_pool2_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0505 : BasePool := (.node gPool3p2_pool2_part_0497
    gPool3p2_pool2_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0506 : BasePool := (.node gPool3p2_pool2_part_0490
    gPool3p2_pool2_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0507 : BasePool := (.node gPool3p2_pool2_part_0475
    gPool3p2_pool2_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0508 : BasePool := (.node gPool3p2_pool2_part_0444
    gPool3p2_pool2_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0509 : BasePool := (.node gPool3p2_pool2_part_0381
    gPool3p2_pool2_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p2_pool2_part_0510 : BasePool := (.node gPool3p2_pool2_part_0254
    gPool3p2_pool2_part_0509)

/-- Generated certificate root. -/
noncomputable def pool2 : BasePool := gPool3p2_pool2_part_0510

theorem pool2_ok : poolValid 17 29 dirs17 dirs29 pool2 = true := by
  decide +kernel

end Sun273568.Quad.Geo3
