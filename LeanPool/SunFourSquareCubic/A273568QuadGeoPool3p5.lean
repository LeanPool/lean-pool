/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable3

/-! # Quad Geo Pool3p5 -/

@[expose] public section

namespace Sun273568.Quad.Geo3
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool5` for the quad geo pool3p5 case. -/
noncomputable abbrev gPool3p5_pool5Part0000 : BasePool := (.leaf ⟨((-5661, 2448, 4080), (4080,
    -765, 6120), (2448, 6936, -765)), 0, 4, 0, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0001 : BasePool := (.leaf ⟨((5355, 5100, 0), (-3060, 3213,
    -5916), (-4080, 4284, 4437)), 0, 5, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0002 : BasePool := (.node gPool3p5_pool5Part0000
    gPool3p5_pool5Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0003 : BasePool := (.leaf ⟨((-5185, -5270, 170), (1870,
    -1615,
    6970), (-4930, 4930, 2465)), 3, 0, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0004 : BasePool := (.leaf ⟨((3213, -5916, -3060), (4284,
    4437,
    -4080),
    (5100, 0, 5355)), 0, 1, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0005 : BasePool := (.node gPool3p5_pool5Part0003
    gPool3p5_pool5Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0006 : BasePool := (.node gPool3p5_pool5Part0002
    gPool3p5_pool5Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0007 : BasePool := (.leaf ⟨((-7055, 170, -2210), (-2210,
    -1105,
    6970), (-170, 7310, 1105)), 3, 0, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0008 : BasePool := (.leaf ⟨((5713, -2030, -4234), (-1450,
    -7105, 1450),
    (-4466, -290, -5887)), 2, 3, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0009 : BasePool := (.node gPool3p5_pool5Part0007
    gPool3p5_pool5Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0010 : BasePool := (.leaf ⟨((2465, -6970, 170), (-4930,
    -1615,
    5270), (-4930, -1870, -5185)), 1, 0, 0, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0011 : BasePool := (.leaf ⟨((3103, 754, 6670), (6554, 1247,
    -3190),
    (-1450, 7250, -145)), 1, 1, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0012 : BasePool := (.node gPool3p5_pool5Part0010
    gPool3p5_pool5Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0013 : BasePool := (.node gPool3p5_pool5Part0009
    gPool3p5_pool5Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0014 : BasePool := (.node gPool3p5_pool5Part0006
    gPool3p5_pool5Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0015 : BasePool := (.leaf ⟨((2639, -1798, 6670),
    (-290, 7105, 2030), (-6902, -986, 2465)), 2, 1, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0016 : BasePool := (.leaf ⟨((2975, 3230, -5950), (-5270,
    -2975, -4250), (-4250, 5950, 1105)), 1, 0, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0017 : BasePool := (.node gPool3p5_pool5Part0015
    gPool3p5_pool5Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0018 : BasePool := (.leaf ⟨((-6477, -3060, 1836),
    (-3060, 2805, -6120), (1836, -6120, -3723)), 0, 3, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0019 : BasePool := (.leaf ⟨((-2465, 4930, -4930),
    (-4118, -5249, -3190), (-5626, 1682, 4495)), 2, 1, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0020 : BasePool := (.node gPool3p5_pool5Part0018
    gPool3p5_pool5Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0021 : BasePool := (.node gPool3p5_pool5Part0017
    gPool3p5_pool5Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0022 : BasePool := (.leaf ⟨((5423,
    -3886, 3190), (986, 5423, 4930), (-4930, -3190, 4495)), 2, 1, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0023 : BasePool := (.leaf ⟨((-5713, -4466,
    1450), (-4234, 5887, 1450), (-2030, 290, -7105)), 4, 4, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0024 : BasePool := (.node gPool3p5_pool5Part0022
    gPool3p5_pool5Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0025 : BasePool := (.leaf ⟨((3213, 5100,
    -4284), (-3060, 5355, 4080), (5916, 0, 4437)), 0, 3, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0026 : BasePool := (.leaf ⟨((1247, 6554, 3190),
    (754, 3103, -6670), (-7250, 1450, -145)), 2, 4, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0027 : BasePool := (.node gPool3p5_pool5Part0025
    gPool3p5_pool5Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0028 : BasePool := (.node gPool3p5_pool5Part0024
    gPool3p5_pool5Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0029 : BasePool := (.node gPool3p5_pool5Part0021
    gPool3p5_pool5Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0030 : BasePool := (.node gPool3p5_pool5Part0014
    gPool3p5_pool5Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0031 : BasePool := (.leaf ⟨((4495, -5858, -406), (-5510,
    -4031, -2842), (2030, 2030, -6815)), 2, 6, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0032 : BasePool := (.leaf ⟨((2639, -1798, -6670), (-290,
    7105,
    -2030), (6902, 986, 2465)), 1, 1, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0033 : BasePool := (.node gPool3p5_pool5Part0031
    gPool3p5_pool5Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0034 : BasePool := (.leaf ⟨((3857, 3074, 5510), (5974,
    -3857,
    -2030), (2030, 5510, -4495)), 1, 4, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0035 : BasePool := (.leaf ⟨((-7105, -1450, 1450), (290,
    -5887,
    -4466), (2030, -4234, 5713)), 2, 5, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0036 : BasePool := (.node gPool3p5_pool5Part0034
    gPool3p5_pool5Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0037 : BasePool := (.node gPool3p5_pool5Part0033
    gPool3p5_pool5Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0038 : BasePool := (.leaf ⟨((-4437, 0, 5916), (-4080,
    -5355,
    -3060), (4284, -5100, 3213)), 0, 3, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0039 : BasePool := (.leaf ⟨((-2465, -4930, 4930), (-2378,
    -4321, -5510), (6554, -3422, -145)), 3, 4, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0040 : BasePool := (.node gPool3p5_pool5Part0038
    gPool3p5_pool5Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0041 : BasePool := (.leaf ⟨((4365, 4620, 3780), (-3780,
    -1485,
    6180), (4620, -5580, 1485)), 0, 0, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0042 : BasePool := (.leaf ⟨((7395, 0, 0), (0, 2325, -7020),
    (0, 7020, 2325)), 0, 0, 18, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0043 : BasePool := (.node gPool3p5_pool5Part0041
    gPool3p5_pool5Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0044 : BasePool := (.node gPool3p5_pool5Part0040
    gPool3p5_pool5Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0045 : BasePool := (.node gPool3p5_pool5Part0037
    gPool3p5_pool5Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0046 : BasePool := (.leaf ⟨((-4131, -408, -6120), (-6120,
    765,
    4080), (408, 7344, -765)), 0, 1, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0047 : BasePool := (.leaf ⟨((-2975, -4250, -5270), (986,
    5423,
    -4930), (6698, -2686, -1615)), 1, 1, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0048 : BasePool := (.node gPool3p5_pool5Part0046
    gPool3p5_pool5Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0049 : BasePool := (.leaf ⟨((-7055, -782, 2074), (1870,
    1615,
    6970), (-1190, 7174, -1343)), 1, 5, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0050 : BasePool := (.leaf ⟨((6239, -3502, 1870), (3298,
    6511,
    1190), (-2210, -170, 7055)), 2, 4, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0051 : BasePool := (.node gPool3p5_pool5Part0049
    gPool3p5_pool5Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0052 : BasePool := (.node gPool3p5_pool5Part0048
    gPool3p5_pool5Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0053 : BasePool := (.leaf ⟨((-4913, -1666, 5270), (-2210,
    7055, 170), (-5066, -1462, -5185)), 4, 4, 0,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0054 : BasePool := (.leaf ⟨((5355, -3060, 4080), (1428,
    6579,
    3060), (-4896, -1428, 5355)), 0, 1, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0055 : BasePool := (.node gPool3p5_pool5Part0053
    gPool3p5_pool5Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0056 : BasePool := (.leaf ⟨((4495, -5626, -1682), (-4930,
    -2465, -4930), (3190, 4118, -5249)), 3, 6, 8,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0057 : BasePool := (.leaf ⟨((7245, 1380, 540), (-1260,
    7155,
    -1380), (-780, 1260, 7245)), 0, 0, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0058 : BasePool := (.node gPool3p5_pool5Part0056
    gPool3p5_pool5Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0059 : BasePool := (.node gPool3p5_pool5Part0055
    gPool3p5_pool5Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0060 : BasePool := (.node gPool3p5_pool5Part0052
    gPool3p5_pool5Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0061 : BasePool := (.node gPool3p5_pool5Part0045
    gPool3p5_pool5Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0062 : BasePool := (.node gPool3p5_pool5Part0030
    gPool3p5_pool5Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0063 : BasePool := (.leaf ⟨((-4369, -5542, 2210), (-442,
    -2431, -6970), (5950,
    -4250, 1105)), 1, 1, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0064 : BasePool := (.leaf ⟨((-6545, 238, -3434), (-3230,
    -2975, 5950), (-1190, 6766,
    2737)), 1, 6, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0065 : BasePool := (.node gPool3p5_pool5Part0063
    gPool3p5_pool5Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0066 : BasePool := (.leaf ⟨((-4097, -4454, 4250), (170,
    -5185,
    -5270), (6154,
    -2822, 2975)), 2, 4, 0, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0067 : BasePool := (.leaf ⟨((2975, -238, 6766), (-3230,
    -6545,
    1190), (5950, -3434,
    -2737)), 2, 5, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0068 : BasePool := (.node gPool3p5_pool5Part0066
    gPool3p5_pool5Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0069 : BasePool := (.node gPool3p5_pool5Part0065
    gPool3p5_pool5Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0070 : BasePool := (.leaf ⟨((-2465, 4318, 5474), (4930,
    5185,
    -1870),
    (-4930, 3026, -4607)), 2, 5, 0, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0071 : BasePool := (.leaf ⟨((-6545, -1870, -2890), (-1870,
    -3281, 6358),
    (-2890, 6358, 2431)), 4, 6, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0072 : BasePool := (.node gPool3p5_pool5Part0070
    gPool3p5_pool5Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0073 : BasePool := (.leaf ⟨((-6545, 1190, 3230), (1190,
    -5729,
    4522),
    (3230, 4522, 4879)), 4, 6, 0, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0074 : BasePool := (.leaf ⟨((7245, 1260, -780), (-1380,
    7155,
    -1260), (540,
    1380, 7245)), 0, 0, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0075 : BasePool := (.node gPool3p5_pool5Part0073
    gPool3p5_pool5Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0076 : BasePool := (.node gPool3p5_pool5Part0072
    gPool3p5_pool5Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0077 : BasePool := (.node gPool3p5_pool5Part0069
    gPool3p5_pool5Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0078 : BasePool := (.leaf ⟨((-2325, 6480, 2700), (6480,
    3075,
    -1800), (-2700, 1800, -6645)), 0, 0, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0079 : BasePool := (.leaf ⟨((3915, -3480, -5220), (6120,
    765,
    4080),
    (-1380, -6480, 3285)), 0, 0, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0080 : BasePool := (.node gPool3p5_pool5Part0078
    gPool3p5_pool5Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0081 : BasePool := (.leaf ⟨((-3555, -240, 6480), (6480,
    -405,
    3540), (240, 7380, 405)), 0, 0, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0082 : BasePool := (.leaf ⟨((-7055, 2210, -170), (-1870,
    -6239, -3502),
    (-1190, -3298, 6511)), 3, 5, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0083 : BasePool := (.node gPool3p5_pool5Part0081
    gPool3p5_pool5Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0084 : BasePool := (.node gPool3p5_pool5Part0080
    gPool3p5_pool5Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0085 : BasePool := (.leaf ⟨((-4607, -4930, 3026), (5474,
    -2465, 4318), (-1870, 4930, 5185)), 4, 3, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0086 : BasePool := (.leaf ⟨((-1245, 3960, 6120), (-6120,
    2805,
    -3060), (-3960, -5580, 2805)), 0, 0, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0087 : BasePool := (.node gPool3p5_pool5Part0085
    gPool3p5_pool5Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0088 : BasePool := (.leaf ⟨((-1035, -4020, -6120), (180,
    6165, -4080), (7320, -720, -765)), 0, 0, 1, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0089 : BasePool := (.leaf ⟨((6315, -720, -3780), (-720,
    6915,
    -2520), (3780, 2520, 5835)), 0, 0, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0090 : BasePool := (.node gPool3p5_pool5Part0088
    gPool3p5_pool5Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0091 : BasePool := (.node gPool3p5_pool5Part0087
    gPool3p5_pool5Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0092 : BasePool := (.node gPool3p5_pool5Part0084
    gPool3p5_pool5Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0093 : BasePool := (.node gPool3p5_pool5Part0077
    gPool3p5_pool5Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0094 : BasePool := (.leaf ⟨((4275,
    1980, -5700), (-4020, -4275, -4500), (-4500, 5700, -1395)), 0, 0, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0095 : BasePool := (.leaf ⟨((5835,
    -3780, 2520), (3780, 6315, 720), (-2520, 720, 6915)), 0, 0, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0096 : BasePool := (.node gPool3p5_pool5Part0094
    gPool3p5_pool5Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0097 : BasePool := (.leaf ⟨((-6645,
    2700, -1800), (-2700, -2325, 6480), (1800, 6480, 3075)), 0, 0, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0098 : BasePool := (.leaf ⟨((-2975, 6154,
    2822), (4250, 4097, -4454), (-5270, -170, -5185)), 2, 5, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0099 : BasePool := (.node gPool3p5_pool5Part0097
    gPool3p5_pool5Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0100 : BasePool := (.node gPool3p5_pool5Part0096
    gPool3p5_pool5Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0101 : BasePool := (.leaf ⟨((-4097, 170, -6154), (4454,
    5185,
    -2822), (4250, -5270, -2975)), 4, 3, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0102 : BasePool := (.leaf ⟨((-2205, 5760, 4080), (-6720,
    -405,
    -3060), (-2160, -4620, 5355)), 0, 0, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0103 : BasePool := (.node gPool3p5_pool5Part0101
    gPool3p5_pool5Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0104 : BasePool := (.leaf ⟨((2595, 6120, -3240), (-6840,
    2805,
    -180), (1080, 3060, 6645)), 0, 0, 2, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0105 : BasePool := (.leaf ⟨((-7155, -180, -1860), (-1860,
    1395, 7020), (180, 7260, -1395)), 0, 0, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0106 : BasePool := (.node gPool3p5_pool5Part0104
    gPool3p5_pool5Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0107 : BasePool := (.node gPool3p5_pool5Part0103
    gPool3p5_pool5Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0108 : BasePool := (.node gPool3p5_pool5Part0100
    gPool3p5_pool5Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0109 : BasePool := (.leaf ⟨((7155, -1260, 1380), (1380,
    7245,
    -540), (-1260, 780, 7245)), 0, 0, 12,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0110 : BasePool := (.leaf ⟨((-6435, -3480, -1080), (1080,
    -3915, 6180), (-3480, 5220, 3915)), 0, 0, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0111 : BasePool := (.node gPool3p5_pool5Part0109
    gPool3p5_pool5Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0112 : BasePool := (.leaf ⟨((-3555, 6480, 240), (240, 405,
    -7380), (-6480, -3540, -405)), 0, 0, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0113 : BasePool := (.leaf ⟨((5355, -780, 5040), (3060,
    -5355,
    -4080), (4080, 5040, -3555)), 0, 0, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0114 : BasePool := (.node gPool3p5_pool5Part0112
    gPool3p5_pool5Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0115 : BasePool := (.node gPool3p5_pool5Part0111
    gPool3p5_pool5Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0116 : BasePool := (.leaf ⟨((5423, 2890, -4114), (-986,
    6545,
    3298), (4930, -1870, 5185)), 3, 3, 0,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0117 : BasePool := (.leaf ⟨((5185, -4114, 3298), (-4930,
    -5423, 986), (1870, -2890, -6545)), 3, 5, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0118 : BasePool := (.node gPool3p5_pool5Part0116
    gPool3p5_pool5Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0119 : BasePool := (.leaf ⟨((-5185, -5270, -170), (2822,
    -2975, 6154), (-4454, 4250, 4097)), 4, 3, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0120 : BasePool := (.leaf ⟨((-6545, 3230, 1190), (3230,
    4879,
    4522), (1190, 4522, -5729)), 4, 5, 0, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0121 : BasePool := (.node gPool3p5_pool5Part0119
    gPool3p5_pool5Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0122 : BasePool := (.node gPool3p5_pool5Part0118
    gPool3p5_pool5Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0123 : BasePool := (.node gPool3p5_pool5Part0115
    gPool3p5_pool5Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0124 : BasePool := (.node gPool3p5_pool5Part0108
    gPool3p5_pool5Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0125 : BasePool := (.node gPool3p5_pool5Part0093
    gPool3p5_pool5Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0126 : BasePool := (.node gPool3p5_pool5Part0062
    gPool3p5_pool5Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0127 : BasePool := (.leaf ⟨((-2975, -6154, 2822), (-4250,
    4097, 4454),
    (-5270, 170, -5185)), 4, 6, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0128 : BasePool := (.leaf ⟨((1485, -5580, 4620), (6180,
    -1485,
    -3780), (3780,
    4620, 4365)), 0, 0, 8, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0129 : BasePool := (.node gPool3p5_pool5Part0127
    gPool3p5_pool5Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0130 : BasePool := (.leaf ⟨((-6645, 2700, 1800), (-2700,
    -2325, -6480),
    (-1800, -6480, 3075)), 0, 0, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0131 : BasePool := (.leaf ⟨((-6165, 4020, -720), (180,
    -1035,
    -7320),
    (-4080, -6120, 765)), 0, 0, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0132 : BasePool := (.node gPool3p5_pool5Part0130
    gPool3p5_pool5Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0133 : BasePool := (.node gPool3p5_pool5Part0129
    gPool3p5_pool5Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0134 : BasePool := (.leaf ⟨((5185, -4318, 3026), (-4930,
    -2465, 4930), (-1870, -5474, -4607)), 4, 5, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0135 : BasePool := (.leaf ⟨((-6785, -2270, -1870), (-1430,
    6655, -2890), (2570, -2290, -6545)), 2, 0, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0136 : BasePool := (.node gPool3p5_pool5Part0134
    gPool3p5_pool5Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0137 : BasePool := (.leaf ⟨((-405, -5760, -4620),
    (1584, -4587, 5580), (-7212, -684, 1485)), 0, 4, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0138 : BasePool := (.leaf ⟨((5235, 4068, -3276),
    (-5220, 3915, -3480), (-180, 4776, 5643)), 0, 5, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0139 : BasePool := (.node gPool3p5_pool5Part0137
    gPool3p5_pool5Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0140 : BasePool := (.node gPool3p5_pool5Part0136
    gPool3p5_pool5Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0141 : BasePool := (.node gPool3p5_pool5Part0133
    gPool3p5_pool5Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0142 : BasePool := (.leaf ⟨((4275, 1188, 5916), (-1980,
    7125,
    0), (-5700, -1584, 4437)), 0, 6, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0143 : BasePool := (.leaf ⟨((-5355,
    -3060, -4080), (780, 5355, -5040), (5040, -4080, -3555)), 0, 0, 3, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0144 : BasePool := (.node gPool3p5_pool5Part0142
    gPool3p5_pool5Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0145 : BasePool := (.leaf ⟨((-3285, 5220, -4080), (-1380,
    3915, 6120), (6480, 3480, -765)), 0, 0, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0146 : BasePool := (.leaf ⟨((5835,
    -2520, -3780), (2520, 6915, -720), (3780, -720, 6315)), 0, 0, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0147 : BasePool := (.node gPool3p5_pool5Part0145
    gPool3p5_pool5Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0148 : BasePool := (.node gPool3p5_pool5Part0144
    gPool3p5_pool5Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0149 : BasePool := (.leaf ⟨((-6815, -2030, -2030), (-70,
    5345,
    -5110), (2870, -4690, -4945)), 1, 0, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0150 : BasePool := (.leaf ⟨((-5215, 2570, -4570), (5230,
    2095,
    -4790), (-370, -6610, -3295)), 1, 0, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0151 : BasePool := (.node gPool3p5_pool5Part0149
    gPool3p5_pool5Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0152 : BasePool := (.leaf ⟨((-4465, 4970, 3170), (5570,
    2255,
    4310), (1930, 4990, -5105)), 1, 0, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0153 : BasePool := (.leaf ⟨((145, -5510, -4930), (-6910,
    -1855, 1870), (-2630, 4570, -5185)), 2, 0, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0154 : BasePool := (.node gPool3p5_pool5Part0152
    gPool3p5_pool5Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0155 : BasePool := (.node gPool3p5_pool5Part0151
    gPool3p5_pool5Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0156 : BasePool := (.node gPool3p5_pool5Part0148
    gPool3p5_pool5Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0157 : BasePool := (.node gPool3p5_pool5Part0141
    gPool3p5_pool5Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0158 : BasePool := (.leaf ⟨((-5185, 170, -5270), (5230,
    1105,
    -5110), (670, -7310, -895)),
    2, 0, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0159 : BasePool := (.leaf ⟨((7265, 170, -1370), (1330,
    1105,
    7190), (370, -7310, 1055)), 2, 0, 3,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0160 : BasePool := (.node gPool3p5_pool5Part0158
    gPool3p5_pool5Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0161 : BasePool := (.leaf ⟨((6545, -1870, 2890), (470,
    -5665,
    -4730), (3410, 4370, -4895)), 2, 0, 5,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0162 : BasePool := (.leaf ⟨((-6415, -1330, 3430), (-3430,
    4655, -4610), (-1330, -5590, -4655)), 2, 0, 5,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0163 : BasePool := (.node gPool3p5_pool5Part0161
    gPool3p5_pool5Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0164 : BasePool := (.node gPool3p5_pool5Part0160
    gPool3p5_pool5Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0165 : BasePool := (.leaf ⟨((4945, 5110, 2030), (-4690,
    5345,
    -2030), (-2870, 70, 6815)), 2,
    0, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0166 : BasePool := (.leaf ⟨((4945, -2030, -5110), (2870,
    6815,
    70), (4690, -2030, 5345)), 2, 0, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0167 : BasePool := (.node gPool3p5_pool5Part0165
    gPool3p5_pool5Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0168 : BasePool := (.leaf ⟨((3745, 4990, -3970), (3590,
    -5455,
    -3470), (-5270, -170, -5185)), 2, 0, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0169 : BasePool := (.leaf ⟨((-5215, -4570, -2570), (-370,
    -3295, 6610), (-5230, 4790, 2095)), 2, 0, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0170 : BasePool := (.node gPool3p5_pool5Part0168
    gPool3p5_pool5Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0171 : BasePool := (.node gPool3p5_pool5Part0167
    gPool3p5_pool5Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0172 : BasePool := (.node gPool3p5_pool5Part0164
    gPool3p5_pool5Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0173 : BasePool := (.leaf ⟨((-2975, -4250, 5270), (-6770,
    1825, -2350), (50, -5770, -4625)),
    2, 0, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0174 : BasePool := (.leaf ⟨((-6545, -3430, -290), (3230,
    -6335, 2030), (-1190, 1670, 7105)), 3, 0,
    18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0175 : BasePool := (.node gPool3p5_pool5Part0173
    gPool3p5_pool5Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0176 : BasePool := (.leaf ⟨((4495, -2590, 5270), (-3190,
    4495,
    4930), (-4930, -5270, 1615)), 4,
    0, 4, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0177 : BasePool := (.leaf ⟨((1745, -4730, 5410), (-6770,
    785,
    2870), (-2410, -5630, -4145)), 4, 0, 6,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0178 : BasePool := (.node gPool3p5_pool5Part0176
    gPool3p5_pool5Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0179 : BasePool := (.node gPool3p5_pool5Part0175
    gPool3p5_pool5Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0180 : BasePool := (.leaf ⟨((-3123, -3060, 5964), (-5364,
    -2805, -4248), (4020, -6120,
    -1035)), 0, 3, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0181 : BasePool := (.leaf ⟨((3213, -4284, 5100), (-3780,
    -5835, -2520), (5484, -1512,
    -4725)), 0, 4, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0182 : BasePool := (.node gPool3p5_pool5Part0180
    gPool3p5_pool5Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0183 : BasePool := (.leaf ⟨((-4779, -5328, 1860), (5472,
    -4971, -180), (1380,
    1260, 7155)), 0, 4, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0184 : BasePool := (.leaf ⟨((7155, 1860, -180), (1596,
    -6453,
    -3240), (-972, 3096,
    -6645)), 0, 4, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0185 : BasePool := (.node gPool3p5_pool5Part0183
    gPool3p5_pool5Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0186 : BasePool := (.node gPool3p5_pool5Part0182
    gPool3p5_pool5Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0187 : BasePool := (.node gPool3p5_pool5Part0179
    gPool3p5_pool5Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0188 : BasePool := (.node gPool3p5_pool5Part0172
    gPool3p5_pool5Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0189 : BasePool := (.node gPool3p5_pool5Part0157
    gPool3p5_pool5Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0190 : BasePool := (.leaf ⟨((-6219, -3108, -2520),
    (-3108, 819, 6660), (-2520, 6660, -1995)), 0, 4, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0191 : BasePool := (.leaf ⟨((-6315, 1692, 3456), (3780,
    1485, 6180), (720, 7044, -2133)), 0, 5, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0192 : BasePool := (.node gPool3p5_pool5Part0190
    gPool3p5_pool5Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0193 : BasePool := (.leaf ⟨((3285, 6624, 132), (6480,
    -3243, 1476), (1380, -540, -7245)), 0, 5, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0194 : BasePool := (.leaf ⟨((-3075, 5328, -4104), (-6480,
    -3555, 240), (-1800, 3696, 6147)), 0, 6, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0195 : BasePool := (.node gPool3p5_pool5Part0193
    gPool3p5_pool5Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0196 : BasePool := (.node gPool3p5_pool5Part0192
    gPool3p5_pool5Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0197 : BasePool := (.leaf ⟨((6165, -2784, -2988),
    (-4080, -4437, -4284), (-180, 5220, -5235)), 0, 6, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0198 : BasePool := (.leaf ⟨((-765, -2448, -6936),
    (-720, -6915, 2520), (-7320, 936, 477)), 0, 6, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0199 : BasePool := (.node gPool3p5_pool5Part0197
    gPool3p5_pool5Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0200 : BasePool := (.leaf ⟨((5355, -1428, -4896),
    (4620, 4365, 3780), (2160, -5796, 4053)), 0, 6, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0201 : BasePool := (.leaf ⟨((5355, 780, -5040), (5100,
    -819, 5292), (0, -7308, -1131)), 0, 6, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0202 : BasePool := (.node gPool3p5_pool5Part0200
    gPool3p5_pool5Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0203 : BasePool := (.node gPool3p5_pool5Part0199
    gPool3p5_pool5Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0204 : BasePool := (.node gPool3p5_pool5Part0196
    gPool3p5_pool5Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0205 : BasePool := (.leaf ⟨((-5355,
    -4080, -3060), (2160, 2205, -6720), (4620, -5760, -405)), 0, 0, 5, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0206 : BasePool := (.leaf ⟨((-6165, 4020,
    720), (180, -1035, 7320), (4080, 6120, 765)), 0, 0, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0207 : BasePool := (.node gPool3p5_pool5Part0205
    gPool3p5_pool5Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0208 : BasePool := (.leaf ⟨((-5355, 4500,
    -2400), (-5100, -4725, 2520), (0, 3480, 6525)), 0, 0, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0209 : BasePool := (.leaf ⟨((-4145, 1450, 5950),
    (6050, -145, 4250), (950, 7250, -1105)), 1, 0, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0210 : BasePool := (.node gPool3p5_pool5Part0208
    gPool3p5_pool5Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0211 : BasePool := (.node gPool3p5_pool5Part0207
    gPool3p5_pool5Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0212 : BasePool := (.leaf ⟨((-6415, -3430,
    -1330), (1330, -4655, 5590), (-3430, 4610, 4655)), 1, 0, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0213 : BasePool := (.leaf ⟨((2255, -4990, 4970),
    (-4310, -5105, -3170), (5570, -1930, -4465)), 1, 0, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0214 : BasePool := (.node gPool3p5_pool5Part0212
    gPool3p5_pool5Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0215 : BasePool := (.leaf ⟨((7295, -70,
    -1210), (-670, -6385, -3670), (-1010, 3730, -6305)), 1, 0, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0216 : BasePool := (.leaf ⟨((-4655, -5270,
    -2290), (1630, 1615, -7030), (5510, -4930, 145)), 2, 0, 2, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0217 : BasePool := (.node gPool3p5_pool5Part0215
    gPool3p5_pool5Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0218 : BasePool := (.node gPool3p5_pool5Part0214
    gPool3p5_pool5Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0219 : BasePool := (.node gPool3p5_pool5Part0211
    gPool3p5_pool5Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0220 : BasePool := (.node gPool3p5_pool5Part0204
    gPool3p5_pool5Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0221 : BasePool := (.leaf ⟨((-65, 6970, -2470), (6530,
    -1105,
    -3290), (-3470, -2210, -6145)), 2, 0, 3,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0222 : BasePool := (.leaf ⟨((6545, -2890, 1870), (-2290,
    -6655, -2270), (2570, 1430, -6785)), 2, 0, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0223 : BasePool := (.node gPool3p5_pool5Part0221
    gPool3p5_pool5Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0224 : BasePool := (.leaf ⟨((-6655, 470, 3190), (-3170,
    385,
    -6670), (-590, -7370, -145)), 2, 0, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0225 : BasePool := (.leaf ⟨((-6145, -3850, 1450), (-1150,
    -895, -7250), (3950, -6250, 145)), 2, 0, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0226 : BasePool := (.node gPool3p5_pool5Part0224
    gPool3p5_pool5Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0227 : BasePool := (.node gPool3p5_pool5Part0223
    gPool3p5_pool5Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0228 : BasePool := (.leaf ⟨((-6545, 3010, 1670), (-1190,
    -5345, 4970), (3230, 4130, 5215)), 2, 0,
    18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0229 : BasePool := (.leaf ⟨((-2975, 3730, -5650), (4250,
    -3775, -4730), (-5270, -5150, -625)), 2, 0, 18,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0230 : BasePool := (.node gPool3p5_pool5Part0228
    gPool3p5_pool5Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0231 : BasePool := (.leaf ⟨((-5345, 1190, -4970), (-3010,
    -6545, 1670), (-4130, 3230, 5215)), 3, 0,
    2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0232 : BasePool := (.leaf ⟨((-6545, 3410, -470), (-2890,
    -4895, 4730), (1870, 4370, 5665)), 3, 0, 18,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0233 : BasePool := (.node gPool3p5_pool5Part0231
    gPool3p5_pool5Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0234 : BasePool := (.node gPool3p5_pool5Part0230
    gPool3p5_pool5Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0235 : BasePool := (.node gPool3p5_pool5Part0227
    gPool3p5_pool5Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0236 : BasePool := (.leaf ⟨((3745, 5270, 3590), (-3970,
    5185,
    -3470), (-4990, -170,
    5455)), 4, 0, 3, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0237 : BasePool := (.leaf ⟨((-4705, -5390, 1870), (-3190,
    4495, 4930), (-4730, 2330,
    -5185)), 4, 0, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0238 : BasePool := (.node gPool3p5_pool5Part0236
    gPool3p5_pool5Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0239 : BasePool := (.leaf ⟨((4895, 1450, 5350), (2050,
    -7105,
    50), (5150, 1450,
    -5105)), 4, 0, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0240 : BasePool := (.leaf ⟨((-6415, 1330, 3430), (3430,
    4655,
    4610), (-1330, 5590, -4655)),
    4, 0, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0241 : BasePool := (.node gPool3p5_pool5Part0239
    gPool3p5_pool5Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0242 : BasePool := (.node gPool3p5_pool5Part0238
    gPool3p5_pool5Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0243 : BasePool := (.leaf ⟨((4495, -5770, -1090), (2030,
    2815,
    -6530), (5510, 3670,
    3295)), 4, 0, 14, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0244 : BasePool := (.leaf ⟨((-5615, -4030, 2630), (2470,
    1055,
    6890), (-4130, 6110, 545)),
    4, 0, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0245 : BasePool := (.node gPool3p5_pool5Part0243
    gPool3p5_pool5Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0246 : BasePool := (.leaf ⟨((-483, -7344, -720), (-720,
    765,
    -7320), (7344, -408, -765)),
    0, 1, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0247 : BasePool := (.leaf ⟨((4851, 2268, 5100), (3132,
    -6699,
    0), (4620, 2160, -5355)), 0, 1, 4,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0248 : BasePool := (.node gPool3p5_pool5Part0246
    gPool3p5_pool5Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0249 : BasePool := (.node gPool3p5_pool5Part0245
    gPool3p5_pool5Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0250 : BasePool := (.node gPool3p5_pool5Part0242
    gPool3p5_pool5Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0251 : BasePool := (.node gPool3p5_pool5Part0235
    gPool3p5_pool5Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0252 : BasePool := (.node gPool3p5_pool5Part0220
    gPool3p5_pool5Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0253 : BasePool := (.node gPool3p5_pool5Part0189
    gPool3p5_pool5Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0254 : BasePool := (.node gPool3p5_pool5Part0126
    gPool3p5_pool5Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0255 : BasePool := (.leaf ⟨((-3915, 6180, -1080),
    (-5916, -3213, 3060), (2088, 2484, 6645)), 0, 1, 7, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0256 : BasePool := (.leaf ⟨((4149, 2232, 5700), (-5832,
    -651, 4500), (1860, -7020, 1395)), 0, 1, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0257 : BasePool := (.node gPool3p5_pool5Part0255
    gPool3p5_pool5Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0258 : BasePool := (.leaf ⟨((3285, 1380, 6480), (-6396,
    2547, 2700), (-1728, -6804, 2325)), 0, 1, 8, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0259 : BasePool := (.leaf ⟨((2691, 0, -6888), (0, -7395,
    0),
    (-6888, 0, -2691)), 0, 3, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0260 : BasePool := (.node gPool3p5_pool5Part0258
    gPool3p5_pool5Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0261 : BasePool := (.node gPool3p5_pool5Part0257
    gPool3p5_pool5Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0262 : BasePool := (.leaf ⟨((-6579, 3060, -1428), (180,
    -2805,
    -6840), (-3372, -6120, 2421)), 0, 3, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0263 : BasePool := (.leaf ⟨((-765, -4080, 6120), (-6288,
    3555,
    1584), (-3816, -5040, -3837)), 0, 3, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0264 : BasePool := (.node gPool3p5_pool5Part0262
    gPool3p5_pool5Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0265 : BasePool := (.leaf ⟨((3243, 540, -6624), (1476,
    -7245, 132), (-6480, -1380, -3285)), 0, 3, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0266 : BasePool := (.leaf ⟨((-6477, 180, -3564), (-1836,
    6165,
    3648), (3060, 4080, -5355)), 0, 3, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0267 : BasePool := (.node gPool3p5_pool5Part0265
    gPool3p5_pool5Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0268 : BasePool := (.node gPool3p5_pool5Part0264
    gPool3p5_pool5Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0269 : BasePool := (.node gPool3p5_pool5Part0261
    gPool3p5_pool5Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0270 : BasePool := (.leaf ⟨((51, 7380, -468),
    (3060, 405, 6720), (6732, -240, -3051)), 0, 3, 18, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0271 : BasePool := (.leaf ⟨((-5133, -4356, -3060),
    (-5220, 3285, 4080), (-1044, 4992, -5355)), 0, 4, 1, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0272 : BasePool := (.node gPool3p5_pool5Part0270
    gPool3p5_pool5Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0273 : BasePool := (.leaf ⟨((-6165, -4080,
    -180), (-2784, 4437, -5220), (2988, -4284, -5235)), 0, 4, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0274 : BasePool := (.leaf ⟨((117, 1044, -7320),
    (7380, 435, 180), (456, -7308, -1035)), 0, 4, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0275 : BasePool := (.node gPool3p5_pool5Part0273
    gPool3p5_pool5Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0276 : BasePool := (.node gPool3p5_pool5Part0272
    gPool3p5_pool5Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0277 : BasePool := (.leaf ⟨((5643, 4776,
    180), (3480, -3915, -5220), (-3276, 4068, -5235)), 0, 4, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0278 : BasePool := (.leaf ⟨((-5661, 2448,
    -4080), (-2448, 3939, 5760), (4080, 5760, -2205)), 0, 4, 18, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0279 : BasePool := (.node gPool3p5_pool5Part0277
    gPool3p5_pool5Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0280 : BasePool := (.leaf ⟨((-4365,
    1428, -5796), (4620, 5355, -2160), (3780, -4896, -4053)), 0, 5, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0281 : BasePool := (.leaf ⟨((-6915, -2448,
    936), (720, 765, 7320), (-2520, 6936, -477)), 0, 5, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0282 : BasePool := (.node gPool3p5_pool5Part0280
    gPool3p5_pool5Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0283 : BasePool := (.node gPool3p5_pool5Part0279
    gPool3p5_pool5Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0284 : BasePool := (.node gPool3p5_pool5Part0276
    gPool3p5_pool5Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0285 : BasePool := (.node gPool3p5_pool5Part0269
    gPool3p5_pool5Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0286 : BasePool := (.leaf ⟨((3555, -4080, -5040), (240,
    -5661,
    4752), (-6480, -2448, -2589)), 0, 5, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0287 : BasePool := (.leaf ⟨((-4275, 5004, 3372), (-4500,
    -5397, 2304), (4020, -720, 6165)), 0, 5, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0288 : BasePool := (.node gPool3p5_pool5Part0286
    gPool3p5_pool5Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0289 : BasePool := (.leaf ⟨((6645, 1800, -2700), (-3240,
    3339,
    -5748), (-180, 6348, 3789)), 0, 5, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0290 : BasePool := (.leaf ⟨((-3915, 4572, 4296), (5220,
    -435,
    5220), (3480, 5796, -2997)), 0, 5, 15, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0291 : BasePool := (.node gPool3p5_pool5Part0289
    gPool3p5_pool5Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0292 : BasePool := (.node gPool3p5_pool5Part0288
    gPool3p5_pool5Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0293 : BasePool := (.leaf ⟨((-3915, -2088, -5916), (6120,
    -2805, -3060), (-1380, -6516, 3213)), 0, 6, 1,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0294 : BasePool := (.leaf ⟨((-5835, -252, 4536), (-3780,
    4365,
    -4620), (-2520, -5964, -3573)), 0, 6, 6, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0295 : BasePool := (.node gPool3p5_pool5Part0293
    gPool3p5_pool5Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0296 : BasePool := (.leaf ⟨((-7155, 180, 1860), (-1260,
    4971,
    -5328), (-1380, -5472, -4779)), 0, 6, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0297 : BasePool := (.leaf ⟨((2805, -1224, 6732), (6840,
    693,
    -2724), (-180, 7260, 1395)), 0, 6, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0298 : BasePool := (.node gPool3p5_pool5Part0296
    gPool3p5_pool5Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0299 : BasePool := (.node gPool3p5_pool5Part0295
    gPool3p5_pool5Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0300 : BasePool := (.node gPool3p5_pool5Part0292
    gPool3p5_pool5Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0301 : BasePool := (.leaf ⟨((-2595, -4968, 4824), (6120,
    765,
    4080), (-3240, 5424, 3843)), 0, 6, 8,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0302 : BasePool := (.leaf ⟨((3285, -132, -6624), (1380,
    7245,
    540), (6480, -1476, 3243)), 0, 6, 11, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0303 : BasePool := (.node gPool3p5_pool5Part0301
    gPool3p5_pool5Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0304 : BasePool := (.leaf ⟨((-2325, 6480, -2700), (6480,
    3075,
    1800), (2700, -1800, -6645)), 0, 0, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0305 : BasePool := (.leaf ⟨((-3695, 5410, 3430), (4090,
    -1055,
    6070), (4930, 4930, -2465)), 1, 0, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0306 : BasePool := (.node gPool3p5_pool5Part0304
    gPool3p5_pool5Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0307 : BasePool := (.node gPool3p5_pool5Part0303
    gPool3p5_pool5Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0308 : BasePool := (.leaf ⟨((3745, -1610, -6170), (290,
    -7105,
    2030), (-6370, -1270, -3535)), 1, 0,
    12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0309 : BasePool := (.leaf ⟨((4495, 3190, -4930), (5390,
    -4705,
    1870), (-2330, -4730, -5185)), 2, 0, 4,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0310 : BasePool := (.node gPool3p5_pool5Part0308
    gPool3p5_pool5Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0311 : BasePool := (.leaf ⟨((1745, -7030, -1490), (3970,
    -335,
    6230), (-5990, -2270, 3695)), 2, 0,
    10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0312 : BasePool := (.leaf ⟨((4945, 4690, 2870), (5110,
    -5345,
    -70), (2030, 2030, -6815)), 2, 0, 11,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0313 : BasePool := (.node gPool3p5_pool5Part0311
    gPool3p5_pool5Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0314 : BasePool := (.node gPool3p5_pool5Part0310
    gPool3p5_pool5Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0315 : BasePool := (.node gPool3p5_pool5Part0307
    gPool3p5_pool5Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0316 : BasePool := (.node gPool3p5_pool5Part0300
    gPool3p5_pool5Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0317 : BasePool := (.node gPool3p5_pool5Part0285
    gPool3p5_pool5Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0318 : BasePool := (.leaf ⟨((7105, -1450, 1450), (-2050,
    -4895,
    5150), (-50, -5350, -5105)), 3, 0, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0319 : BasePool := (.leaf ⟨((-6655, -590, 3170), (-3190,
    145,
    -6670),
    (470, -7370, -385)), 3, 0, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0320 : BasePool := (.node gPool3p5_pool5Part0318
    gPool3p5_pool5Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0321 : BasePool := (.leaf ⟨((-4465, -4970, 3170), (-5570,
    2255,
    -4310), (1930, -4990, -5105)), 3, 0, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0322 : BasePool := (.leaf ⟨((5345, 4690, 2030), (-5110,
    4945,
    2030), (-70, -2870, 6815)), 3, 0, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0323 : BasePool := (.node gPool3p5_pool5Part0321
    gPool3p5_pool5Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0324 : BasePool := (.node gPool3p5_pool5Part0320
    gPool3p5_pool5Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0325 : BasePool := (.leaf ⟨((7105, 1190, 1670), (290,
    -6545, 3430), (2030, -3230, -6335)), 4, 0, 2, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0326 : BasePool := (.leaf ⟨((-4145, -5950, -1450), (-950,
    -1105, 7250), (-6050, 4250, -145)), 4, 0, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0327 : BasePool := (.node gPool3p5_pool5Part0325
    gPool3p5_pool5Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0328 : BasePool := (.leaf ⟨((7265, -170, -1370), (-1330,
    1105, -7190), (370, 7310, 1055)), 4, 0, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0329 : BasePool := (.leaf ⟨((7135, -1930, 230), (-1870,
    -7055,
    -1190), (530, 1090, -7295)), 4, 0, 6, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0330 : BasePool := (.node gPool3p5_pool5Part0328
    gPool3p5_pool5Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0331 : BasePool := (.node gPool3p5_pool5Part0327
    gPool3p5_pool5Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0332 : BasePool := (.node gPool3p5_pool5Part0324
    gPool3p5_pool5Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0333 : BasePool := (.leaf ⟨((4495, 5390,
    2330), (3190, -4705, 4730), (4930, -1870, -5185)), 4, 0, 8, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0334 : BasePool := (.leaf ⟨((5345, 70, 5110),
    (2030, -6815, -2030), (4690, 2870, -4945)), 4, 0, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0335 : BasePool := (.node gPool3p5_pool5Part0333
    gPool3p5_pool5Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0336 : BasePool := (.leaf ⟨((5375, -1850,
    -4730), (-4270, -5375, -2750), (-2750, 4730, -4975)), 4, 0, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0337 : BasePool := (.leaf ⟨((5105, 5350,
    -50), (-5150, 4895, -2050), (-1450, 1450, 7105)), 4, 0, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0338 : BasePool := (.node gPool3p5_pool5Part0336
    gPool3p5_pool5Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0339 : BasePool := (.node gPool3p5_pool5Part0335
    gPool3p5_pool5Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0340 : BasePool := (.leaf ⟨((-4895, 5150, -2050), (-5350,
    -5105, -50), (-1450, 1450, 7105)), 4, 0, 14, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0341 : BasePool := (.leaf ⟨((5345, 4690, -2030), (-5110,
    4945,
    -2030), (70, 2870, 6815)), 4, 0, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0342 : BasePool := (.node gPool3p5_pool5Part0340
    gPool3p5_pool5Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0343 : BasePool := (.leaf ⟨((5105, -50, 5350), (-1450,
    7105,
    1450), (-5150, -2050, 4895)), 4, 0, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0344 : BasePool := (.leaf ⟨((-6785, 2570, 1430), (1870,
    6545,
    -2890), (-2270, -2290, -6655)), 4, 0, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0345 : BasePool := (.node gPool3p5_pool5Part0343
    gPool3p5_pool5Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0346 : BasePool := (.node gPool3p5_pool5Part0342
    gPool3p5_pool5Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0347 : BasePool := (.node gPool3p5_pool5Part0339
    gPool3p5_pool5Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0348 : BasePool := (.node gPool3p5_pool5Part0332
    gPool3p5_pool5Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0349 : BasePool := (.leaf ⟨((-7055, 2210, 170), (1190,
    4255,
    -5930), (-1870, -5630, -4415)),
    4, 0, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0350 : BasePool := (.leaf ⟨((4149, 132, -6120), (4668,
    -4851,
    3060), (-3960, -5580, -2805)), 0, 1,
    1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0351 : BasePool := (.node gPool3p5_pool5Part0349
    gPool3p5_pool5Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0352 : BasePool := (.leaf ⟨((3837, 3816, -5040), (-6120,
    765,
    -4080), (-1584, 6288, 3555)), 0, 1,
    6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0353 : BasePool := (.leaf ⟨((6669, -2508, -1980), (-2508,
    -1269, -6840), (1980, 6840, -1995)), 0, 1, 7,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0354 : BasePool := (.node gPool3p5_pool5Part0352
    gPool3p5_pool5Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0355 : BasePool := (.node gPool3p5_pool5Part0351
    gPool3p5_pool5Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0356 : BasePool := (.leaf ⟨((-4725, -4500, -3480), (1044,
    -5133, 5220), (-5592, 2844, 3915)),
    0, 1, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0357 : BasePool := (.leaf ⟨((3285, 6480, 1380), (6624,
    -3243,
    -540), (132, 1476, -7245)), 0, 1, 8,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0358 : BasePool := (.node gPool3p5_pool5Part0356
    gPool3p5_pool5Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0359 : BasePool := (.leaf ⟨((4587, -1584, 5580), (5760,
    405,
    -4620), (684, 7212, 1485)), 0, 1, 11,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0360 : BasePool := (.leaf ⟨((-5397, 2304, -4500), (-720,
    6165,
    4020), (5004, 3372, -4275)), 0, 1, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0361 : BasePool := (.node gPool3p5_pool5Part0359
    gPool3p5_pool5Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0362 : BasePool := (.node gPool3p5_pool5Part0358
    gPool3p5_pool5Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0363 : BasePool := (.node gPool3p5_pool5Part0355
    gPool3p5_pool5Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0364 : BasePool := (.leaf ⟨((-6165, -720, 4020), (2304,
    5397,
    4500), (-3372, 5004, -4275)),
    0, 1, 14, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0365 : BasePool := (.leaf ⟨((5397, 396, -5040), (1260,
    -7245,
    780), (-4896, -1428, -5355)), 0, 1,
    16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0366 : BasePool := (.node gPool3p5_pool5Part0364
    gPool3p5_pool5Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0367 : BasePool := (.leaf ⟨((-1827, 1800, 6936), (6264,
    -3075,
    2448), (3480, 6480, -765)), 0, 3,
    1, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0368 : BasePool := (.leaf ⟨((-3555, -4080, 5040), (-6288,
    765,
    -3816), (1584, -6120, -3837)), 0, 3, 2,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0369 : BasePool := (.node gPool3p5_pool5Part0367
    gPool3p5_pool5Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0370 : BasePool := (.node gPool3p5_pool5Part0366
    gPool3p5_pool5Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0371 : BasePool := (.leaf ⟨((6147, -240, 4104), (3696,
    3555,
    -5328), (-1800, 6480, 3075)), 0,
    3, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0372 : BasePool := (.leaf ⟨((4971, 1260, -5328), (-180,
    -7155,
    -1860), (-5472, 1380, -4779)), 0, 3,
    10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0373 : BasePool := (.node gPool3p5_pool5Part0371
    gPool3p5_pool5Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0374 : BasePool := (.leaf ⟨((-3915, 3480, 5220), (5592,
    4725,
    1044), (-2844, 4500, -5133)), 0,
    3, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0375 : BasePool := (.leaf ⟨((-117, 7380, 456), (-1044, 435,
    -7308), (-7320, -180, 1035)), 0, 3, 12,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0376 : BasePool := (.node gPool3p5_pool5Part0374
    gPool3p5_pool5Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0377 : BasePool := (.node gPool3p5_pool5Part0373
    gPool3p5_pool5Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0378 : BasePool := (.node gPool3p5_pool5Part0370
    gPool3p5_pool5Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0379 : BasePool := (.node gPool3p5_pool5Part0363
    gPool3p5_pool5Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0380 : BasePool := (.node gPool3p5_pool5Part0348
    gPool3p5_pool5Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0381 : BasePool := (.node gPool3p5_pool5Part0317
    gPool3p5_pool5Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0382 : BasePool := (.leaf ⟨((765, 720, -7320), (-2448,
    -6915,
    -936), (-6936, 2520, -477)), 0, 3, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0383 : BasePool := (.leaf ⟨((4437, -5916, 0), (-1860,
    -1395,
    7020),
    (-5616, -4212, -2325)), 0, 4, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0384 : BasePool := (.node gPool3p5_pool5Part0382
    gPool3p5_pool5Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0385 : BasePool := (.leaf ⟨((-5517, -2844, -4020), (-3780,
    6315,
    720), (3156, 2592, -6165)), 0, 4, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0386 : BasePool := (.leaf ⟨((3243, -6624, 540), (-6480,
    -3285,
    -1380),
    (1476, 132, -7245)), 0, 4, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0387 : BasePool := (.node gPool3p5_pool5Part0385
    gPool3p5_pool5Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0388 : BasePool := (.node gPool3p5_pool5Part0384
    gPool3p5_pool5Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0389 : BasePool := (.leaf ⟨((2805, -3060, 6120), (180,
    -6579,
    -3372), (6840, 1428, -2421)), 0, 5, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0390 : BasePool := (.leaf ⟨((-7155, 1860, 180), (1380,
    4779,
    5472),
    (1260, 5328, -4971)), 0, 5, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0391 : BasePool := (.node gPool3p5_pool5Part0389
    gPool3p5_pool5Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0392 : BasePool := (.leaf ⟨((-4725, -5688, -84), (-2520,
    1995,
    6660),
    (-5100, 4284, -3213)), 0, 5, 15, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0393 : BasePool := (.leaf ⟨((-7245, 1260, -780), (1260,
    3189,
    -6552),
    (-780, -6552, -3339)), 0, 6, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0394 : BasePool := (.node gPool3p5_pool5Part0392
    gPool3p5_pool5Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0395 : BasePool := (.node gPool3p5_pool5Part0391
    gPool3p5_pool5Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0396 : BasePool := (.node gPool3p5_pool5Part0388
    gPool3p5_pool5Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0397 : BasePool := (.leaf ⟨((-4725, 2568, 5076),
    (-3480, 3915, -5220), (-4500, -5724, -1293)), 0, 6, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0398 : BasePool := (.leaf ⟨((6165, 2304, -3372),
    (720, 5397, 5004), (4020, -4500, 4275)), 0, 6, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0399 : BasePool := (.node gPool3p5_pool5Part0397
    gPool3p5_pool5Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0400 : BasePool := (.leaf ⟨((3285, 4992, -4356),
    (4080, -5355, -3060), (-5220, -1044, -5133)), 0, 6, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0401 : BasePool := (.leaf ⟨((5903, 4454, 50), (3046,
    -4097, 5350), (3250, -4250, -5105)), 1, 1, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0402 : BasePool := (.node gPool3p5_pool5Part0400
    gPool3p5_pool5Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0403 : BasePool := (.node gPool3p5_pool5Part0399
    gPool3p5_pool5Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0404 : BasePool := (.leaf ⟨((-2975, 5950,
    -3230), (-4558, -4369, -3850), (-5006, 442, 5425)), 1, 1, 3, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0405 : BasePool := (.leaf ⟨((4879, 4522,
    -3230), (5510, -4495, 2030), (-722, -3746, -6335)), 1, 1, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0406 : BasePool := (.node gPool3p5_pool5Part0404
    gPool3p5_pool5Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0407 : BasePool := (.leaf ⟨((6385, 3730,
    70), (-2738, 4591, 5110), (2534, -4438, 5345)), 1, 1, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0408 : BasePool := (.leaf ⟨((5423, 4814, -1450),
    (-4114, 3023, -5350), (-2890, 4730, 4895)), 1, 1, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0409 : BasePool := (.node gPool3p5_pool5Part0407
    gPool3p5_pool5Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0410 : BasePool := (.node gPool3p5_pool5Part0406
    gPool3p5_pool5Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0411 : BasePool := (.node gPool3p5_pool5Part0403
    gPool3p5_pool5Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0412 : BasePool := (.node gPool3p5_pool5Part0396
    gPool3p5_pool5Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0413 : BasePool := (.leaf ⟨((2431, 5542, -4250), (-3670,
    -2815, -5770), (-5942, 4006, 1825)), 1, 4, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0414 : BasePool := (.leaf ⟨((-527, -2414, 6970), (-5986,
    4223,
    1010), (-4310, -5570, -2255)), 1, 4, 8, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0415 : BasePool := (.node gPool3p5_pool5Part0413
    gPool3p5_pool5Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0416 : BasePool := (.leaf ⟨((799, -782, -7310), (6610,
    3295,
    370), (3218, -6574, 1055)), 1, 4, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0417 : BasePool := (.leaf ⟨((6545, 1190, 3230), (-2918,
    5599,
    3850), (-1826, -4682, 5425)), 1, 4, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0418 : BasePool := (.node gPool3p5_pool5Part0416
    gPool3p5_pool5Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0419 : BasePool := (.node gPool3p5_pool5Part0415
    gPool3p5_pool5Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0420 : BasePool := (.leaf ⟨((-3905, -1610, 6070), (-6202,
    2111, -3430), (-986, -6902, -2465)), 1,
    4, 12, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0421 : BasePool := (.leaf ⟨((6001, 2182, 3730), (-4250,
    1825,
    5770), (782, -6826, 2735)), 1, 4, 18,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0422 : BasePool := (.node gPool3p5_pool5Part0420
    gPool3p5_pool5Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0423 : BasePool := (.leaf ⟨((4097, -3046, -5350), (-4454,
    -5903, -50), (-4250, 3250, -5105)), 1, 4,
    18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0424 : BasePool := (.leaf ⟨((-5345, -3122, -4046), (4690,
    -671, -5678), (2030, -6670, 2465)), 1, 5, 4,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0425 : BasePool := (.node gPool3p5_pool5Part0423
    gPool3p5_pool5Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0426 : BasePool := (.node gPool3p5_pool5Part0422
    gPool3p5_pool5Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0427 : BasePool := (.node gPool3p5_pool5Part0419
    gPool3p5_pool5Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0428 : BasePool := (.leaf ⟨((5825, -2914, -3502), (2270,
    6785,
    -1870), (3950, 398,
    6239)), 1, 5, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0429 : BasePool := (.leaf ⟨((-1855, -3730, 6110), (350,
    6257,
    3926), (-7150, 1274, -1393)),
    1, 5, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0430 : BasePool := (.node gPool3p5_pool5Part0428
    gPool3p5_pool5Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0431 : BasePool := (.leaf ⟨((2975, -6562, -1666), (50,
    1841,
    -7162), (6770, 2870, 785)), 1,
    5, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0432 : BasePool := (.leaf ⟨((-1105, -4522, -5746), (-7190,
    1729, 22), (1330, 5590, -4655)), 1, 5, 6,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0433 : BasePool := (.node gPool3p5_pool5Part0431
    gPool3p5_pool5Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0434 : BasePool := (.node gPool3p5_pool5Part0430
    gPool3p5_pool5Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0435 : BasePool := (.leaf ⟨((-1745, -4730, 5410), (-5990,
    4033, 1594), (-3970, -4006,
    -4783)), 1, 5, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0436 : BasePool := (.leaf ⟨((5215, -2114, 4798), (-5230,
    -2575, 4550), (370, -6602,
    -3311)), 1, 5, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0437 : BasePool := (.node gPool3p5_pool5Part0435
    gPool3p5_pool5Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0438 : BasePool := (.leaf ⟨((5215, -686, -5198), (370,
    -7265,
    1330), (-5230,
    -1198, -5089)), 1, 5, 10, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0439 : BasePool := (.leaf ⟨((5185, 3298, 4114), (670, 5311,
    -5102), (-5230, 3950,
    3425)), 1, 5, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0440 : BasePool := (.node gPool3p5_pool5Part0438
    gPool3p5_pool5Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0441 : BasePool := (.node gPool3p5_pool5Part0437
    gPool3p5_pool5Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0442 : BasePool := (.node gPool3p5_pool5Part0434
    gPool3p5_pool5Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0443 : BasePool := (.node gPool3p5_pool5Part0427
    gPool3p5_pool5Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0444 : BasePool := (.node gPool3p5_pool5Part0412
    gPool3p5_pool5Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0445 : BasePool := (.leaf ⟨((5455, 790, 4930),
    (-170, 7327, -986), (-4990, 614, 5423)), 1, 6, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0446 : BasePool := (.leaf ⟨((7105, -986, 1798), (-1270,
    2975, 6650), (-1610, -6698, 2689)), 1, 6, 3, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0447 : BasePool := (.node gPool3p5_pool5Part0445
    gPool3p5_pool5Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0448 : BasePool := (.leaf ⟨((5185, 1462, -5066), (2330,
    -7009, 362), (-4730, -1850, -5375)), 1, 6, 6, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0449 : BasePool := (.leaf ⟨((5105, -4990, -1930), (50,
    -2623,
    6914), (-5350, -4786, -1777)), 1, 6, 8, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0450 : BasePool := (.node gPool3p5_pool5Part0448
    gPool3p5_pool5Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0451 : BasePool := (.node gPool3p5_pool5Part0447
    gPool3p5_pool5Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0452 : BasePool := (.leaf ⟨((-5185, 974, -5182),
    (-1870, -7135, 530), (-4930, 1682, 5249)), 1, 6, 18, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0453 : BasePool := (.leaf ⟨((-5455, -790, 4930),
    (-4838, 2641, -4930), (-1234, -6862, -2465)), 2, 1, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0454 : BasePool := (.node gPool3p5_pool5Part0452
    gPool3p5_pool5Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0455 : BasePool := (.leaf ⟨((-6335, -3230,
    2030), (-722, 4879, 5510), (-3746, 4522, -4495)), 2, 1, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0456 : BasePool := (.leaf ⟨((3151, 4318, -5110),
    (6670, -2465, 2030), (-518, -5474, -4945)), 2, 1, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0457 : BasePool := (.node gPool3p5_pool5Part0455
    gPool3p5_pool5Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0458 : BasePool := (.node gPool3p5_pool5Part0454
    gPool3p5_pool5Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0459 : BasePool := (.node gPool3p5_pool5Part0451
    gPool3p5_pool5Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0460 : BasePool := (.leaf ⟨((3695, -4090, 4930), (502,
    -5489,
    -4930), (6386, 2798, -2465)), 2, 1, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0461 : BasePool := (.leaf ⟨((-7183, -1294, -1190), (-1694,
    6433, 3230), (470, 3410, -6545)), 2, 1, 4, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0462 : BasePool := (.node gPool3p5_pool5Part0460
    gPool3p5_pool5Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0463 : BasePool := (.leaf ⟨((-3103, -754, 6670), (3746,
    5903,
    2410), (-5570, 4390, -2095)), 2, 1, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0464 : BasePool := (.leaf ⟨((-4927, -4186, -3590), (3514,
    1327, -6370), (4250, -5950, 1105)), 2, 1, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0465 : BasePool := (.node gPool3p5_pool5Part0463
    gPool3p5_pool5Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0466 : BasePool := (.node gPool3p5_pool5Part0462
    gPool3p5_pool5Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0467 : BasePool := (.leaf ⟨((1727, -5914, 4090), (-86,
    -4223,
    -6070), (7190, 1370, -1055)), 2, 1, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0468 : BasePool := (.leaf ⟨((-6335, -2030, 3230), (-3746,
    4495, -4522), (-722, -5510, -4879)), 2, 3, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0469 : BasePool := (.node gPool3p5_pool5Part0467
    gPool3p5_pool5Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0470 : BasePool := (.leaf ⟨((5137, -950, 5234), (4730,
    4145,
    -3890), (-2434, 6050, 3487)), 2, 3, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0471 : BasePool := (.leaf ⟨((-2575, 2270, 6550), (1454,
    -6655,
    2878), (6778, 2290, 1871)), 2, 3, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0472 : BasePool := (.node gPool3p5_pool5Part0470
    gPool3p5_pool5Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0473 : BasePool := (.node gPool3p5_pool5Part0469
    gPool3p5_pool5Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0474 : BasePool := (.node gPool3p5_pool5Part0466
    gPool3p5_pool5Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0475 : BasePool := (.node gPool3p5_pool5Part0459
    gPool3p5_pool5Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0476 : BasePool := (.leaf ⟨((4031, 5510, 2842), (-2842,
    4655,
    -4994), (-5510, 1630,
    4655)), 2, 3, 11, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0477 : BasePool := (.leaf ⟨((4063, 4270, 4466), (5950,
    -4145,
    -1450), (1666, 4390,
    -5713)), 2, 3, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0478 : BasePool := (.node gPool3p5_pool5Part0476
    gPool3p5_pool5Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0479 : BasePool := (.leaf ⟨((6127, 4114, 470), (3886,
    -5423,
    -3190), (-1430, 2890,
    -6655)), 2, 4, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0480 : BasePool := (.leaf ⟨((5537, -1666, -4610), (-4334,
    -4913, -3430), (-2290, 5270,
    -4655)), 2, 4, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0481 : BasePool := (.node gPool3p5_pool5Part0479
    gPool3p5_pool5Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0482 : BasePool := (.node gPool3p5_pool5Part0478
    gPool3p5_pool5Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0483 : BasePool := (.leaf ⟨((3905, -790, -6230), (6278,
    671,
    3850), (154,
    -7322, 1025)), 2, 4, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0484 : BasePool := (.leaf ⟨((5887, -2066, -3970), (4466,
    3137,
    4990), (290, -6370,
    3745)), 2, 4, 8, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0485 : BasePool := (.node gPool3p5_pool5Part0483
    gPool3p5_pool5Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0486 : BasePool := (.leaf ⟨((5729, -4522, -1190), (-4550,
    -5825, 230), (-1078, 554,
    -7295)), 2, 4, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0487 : BasePool := (.leaf ⟨((7183, 706, 1610), (994, -7217,
    -1270), (1450, 1450, -7105)),
    2, 4, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0488 : BasePool := (.node gPool3p5_pool5Part0486
    gPool3p5_pool5Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0489 : BasePool := (.node gPool3p5_pool5Part0485
    gPool3p5_pool5Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0490 : BasePool := (.node gPool3p5_pool5Part0482
    gPool3p5_pool5Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0491 : BasePool := (.leaf ⟨((-959, -4838, 5510), (6170,
    -3535,
    -2030),
    (3962, 4334, 4495)), 2, 4, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0492 : BasePool := (.leaf ⟨((5423, -4114, 2890), (-3886,
    -6127, -1430), (3190,
    -470, -6655)), 2, 4, 14, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0493 : BasePool := (.node gPool3p5_pool5Part0491
    gPool3p5_pool5Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0494 : BasePool := (.leaf ⟨((7295, -1210, 70), (-1142,
    -6719,
    2870), (-406,
    -2842, -6815)), 2, 4, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0495 : BasePool := (.leaf ⟨((5215, 4798, 2114), (370,
    -3311,
    6602), (5230, -4550,
    -2575)), 2, 5, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0496 : BasePool := (.node gPool3p5_pool5Part0494
    gPool3p5_pool5Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0497 : BasePool := (.node gPool3p5_pool5Part0493
    gPool3p5_pool5Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0498 : BasePool := (.leaf ⟨((4625, 4586, 3502), (5270,
    -5185,
    -170),
    (2350, 2602, -6511)), 2, 6, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0499 : BasePool := (.leaf ⟨((4495, -3746, -4522), (-2030,
    -6335, 3230),
    (-5510, -722, -4879)), 2, 6, 4, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0500 : BasePool := (.node gPool3p5_pool5Part0498
    gPool3p5_pool5Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0501 : BasePool := (.leaf ⟨((7105, 1450, -1450), (-1270,
    7217,
    994),
    (1610, -706, 7183)), 2, 6, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0502 : BasePool := (.leaf ⟨((7055, -1462, 1666), (1190,
    -2191,
    -6962), (1870,
    6910, -1855)), 2, 6, 18, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0503 : BasePool := (.node gPool3p5_pool5Part0501
    gPool3p5_pool5Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0504 : BasePool := (.node gPool3p5_pool5Part0500
    gPool3p5_pool5Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0505 : BasePool := (.node gPool3p5_pool5Part0497
    gPool3p5_pool5Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0506 : BasePool := (.node gPool3p5_pool5Part0490
    gPool3p5_pool5Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0507 : BasePool := (.node gPool3p5_pool5Part0475
    gPool3p5_pool5Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0508 : BasePool := (.node gPool3p5_pool5Part0444
    gPool3p5_pool5Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0509 : BasePool := (.node gPool3p5_pool5Part0381
    gPool3p5_pool5Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5Part0510 : BasePool := (.node gPool3p5_pool5Part0254
    gPool3p5_pool5Part0509)

/-- Generated certificate root. -/
noncomputable def pool5 : BasePool := gPool3p5_pool5Part0510

theorem pool5_ok : poolValid 17 29 dirs17 dirs29 pool5 = true := by
  decide +kernel

end Sun273568.Quad.Geo3
