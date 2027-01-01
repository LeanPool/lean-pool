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
noncomputable abbrev gPool3p5_pool5_part_0000 : BasePool := (.leaf ⟨((-5661, 2448, 4080), (4080,
    -765, 6120), (2448, 6936, -765)), 0, 4, 0, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0001 : BasePool := (.leaf ⟨((5355, 5100, 0), (-3060, 3213,
    -5916), (-4080, 4284, 4437)), 0, 5, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0002 : BasePool := (.node gPool3p5_pool5_part_0000
    gPool3p5_pool5_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0003 : BasePool := (.leaf ⟨((-5185, -5270, 170), (1870,
    -1615,
    6970), (-4930, 4930, 2465)), 3, 0, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0004 : BasePool := (.leaf ⟨((3213, -5916, -3060), (4284,
    4437,
    -4080),
    (5100, 0, 5355)), 0, 1, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0005 : BasePool := (.node gPool3p5_pool5_part_0003
    gPool3p5_pool5_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0006 : BasePool := (.node gPool3p5_pool5_part_0002
    gPool3p5_pool5_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0007 : BasePool := (.leaf ⟨((-7055, 170, -2210), (-2210,
    -1105,
    6970), (-170, 7310, 1105)), 3, 0, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0008 : BasePool := (.leaf ⟨((5713, -2030, -4234), (-1450,
    -7105, 1450),
    (-4466, -290, -5887)), 2, 3, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0009 : BasePool := (.node gPool3p5_pool5_part_0007
    gPool3p5_pool5_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0010 : BasePool := (.leaf ⟨((2465, -6970, 170), (-4930,
    -1615,
    5270), (-4930, -1870, -5185)), 1, 0, 0, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0011 : BasePool := (.leaf ⟨((3103, 754, 6670), (6554, 1247,
    -3190),
    (-1450, 7250, -145)), 1, 1, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0012 : BasePool := (.node gPool3p5_pool5_part_0010
    gPool3p5_pool5_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0013 : BasePool := (.node gPool3p5_pool5_part_0009
    gPool3p5_pool5_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0014 : BasePool := (.node gPool3p5_pool5_part_0006
    gPool3p5_pool5_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0015 : BasePool := (.leaf ⟨((2639, -1798, 6670),
    (-290, 7105, 2030), (-6902, -986, 2465)), 2, 1, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0016 : BasePool := (.leaf ⟨((2975, 3230, -5950), (-5270,
    -2975, -4250), (-4250, 5950, 1105)), 1, 0, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0017 : BasePool := (.node gPool3p5_pool5_part_0015
    gPool3p5_pool5_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0018 : BasePool := (.leaf ⟨((-6477, -3060, 1836),
    (-3060, 2805, -6120), (1836, -6120, -3723)), 0, 3, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0019 : BasePool := (.leaf ⟨((-2465, 4930, -4930),
    (-4118, -5249, -3190), (-5626, 1682, 4495)), 2, 1, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0020 : BasePool := (.node gPool3p5_pool5_part_0018
    gPool3p5_pool5_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0021 : BasePool := (.node gPool3p5_pool5_part_0017
    gPool3p5_pool5_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0022 : BasePool := (.leaf ⟨((5423,
    -3886, 3190), (986, 5423, 4930), (-4930, -3190, 4495)), 2, 1, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0023 : BasePool := (.leaf ⟨((-5713, -4466,
    1450), (-4234, 5887, 1450), (-2030, 290, -7105)), 4, 4, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0024 : BasePool := (.node gPool3p5_pool5_part_0022
    gPool3p5_pool5_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0025 : BasePool := (.leaf ⟨((3213, 5100,
    -4284), (-3060, 5355, 4080), (5916, 0, 4437)), 0, 3, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0026 : BasePool := (.leaf ⟨((1247, 6554, 3190),
    (754, 3103, -6670), (-7250, 1450, -145)), 2, 4, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0027 : BasePool := (.node gPool3p5_pool5_part_0025
    gPool3p5_pool5_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0028 : BasePool := (.node gPool3p5_pool5_part_0024
    gPool3p5_pool5_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0029 : BasePool := (.node gPool3p5_pool5_part_0021
    gPool3p5_pool5_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0030 : BasePool := (.node gPool3p5_pool5_part_0014
    gPool3p5_pool5_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0031 : BasePool := (.leaf ⟨((4495, -5858, -406), (-5510,
    -4031, -2842), (2030, 2030, -6815)), 2, 6, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0032 : BasePool := (.leaf ⟨((2639, -1798, -6670), (-290,
    7105,
    -2030), (6902, 986, 2465)), 1, 1, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0033 : BasePool := (.node gPool3p5_pool5_part_0031
    gPool3p5_pool5_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0034 : BasePool := (.leaf ⟨((3857, 3074, 5510), (5974,
    -3857,
    -2030), (2030, 5510, -4495)), 1, 4, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0035 : BasePool := (.leaf ⟨((-7105, -1450, 1450), (290,
    -5887,
    -4466), (2030, -4234, 5713)), 2, 5, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0036 : BasePool := (.node gPool3p5_pool5_part_0034
    gPool3p5_pool5_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0037 : BasePool := (.node gPool3p5_pool5_part_0033
    gPool3p5_pool5_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0038 : BasePool := (.leaf ⟨((-4437, 0, 5916), (-4080,
    -5355,
    -3060), (4284, -5100, 3213)), 0, 3, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0039 : BasePool := (.leaf ⟨((-2465, -4930, 4930), (-2378,
    -4321, -5510), (6554, -3422, -145)), 3, 4, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0040 : BasePool := (.node gPool3p5_pool5_part_0038
    gPool3p5_pool5_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0041 : BasePool := (.leaf ⟨((4365, 4620, 3780), (-3780,
    -1485,
    6180), (4620, -5580, 1485)), 0, 0, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0042 : BasePool := (.leaf ⟨((7395, 0, 0), (0, 2325, -7020),
    (0, 7020, 2325)), 0, 0, 18, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0043 : BasePool := (.node gPool3p5_pool5_part_0041
    gPool3p5_pool5_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0044 : BasePool := (.node gPool3p5_pool5_part_0040
    gPool3p5_pool5_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0045 : BasePool := (.node gPool3p5_pool5_part_0037
    gPool3p5_pool5_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0046 : BasePool := (.leaf ⟨((-4131, -408, -6120), (-6120,
    765,
    4080), (408, 7344, -765)), 0, 1, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0047 : BasePool := (.leaf ⟨((-2975, -4250, -5270), (986,
    5423,
    -4930), (6698, -2686, -1615)), 1, 1, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0048 : BasePool := (.node gPool3p5_pool5_part_0046
    gPool3p5_pool5_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0049 : BasePool := (.leaf ⟨((-7055, -782, 2074), (1870,
    1615,
    6970), (-1190, 7174, -1343)), 1, 5, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0050 : BasePool := (.leaf ⟨((6239, -3502, 1870), (3298,
    6511,
    1190), (-2210, -170, 7055)), 2, 4, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0051 : BasePool := (.node gPool3p5_pool5_part_0049
    gPool3p5_pool5_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0052 : BasePool := (.node gPool3p5_pool5_part_0048
    gPool3p5_pool5_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0053 : BasePool := (.leaf ⟨((-4913, -1666, 5270), (-2210,
    7055, 170), (-5066, -1462, -5185)), 4, 4, 0,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0054 : BasePool := (.leaf ⟨((5355, -3060, 4080), (1428,
    6579,
    3060), (-4896, -1428, 5355)), 0, 1, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0055 : BasePool := (.node gPool3p5_pool5_part_0053
    gPool3p5_pool5_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0056 : BasePool := (.leaf ⟨((4495, -5626, -1682), (-4930,
    -2465, -4930), (3190, 4118, -5249)), 3, 6, 8,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0057 : BasePool := (.leaf ⟨((7245, 1380, 540), (-1260,
    7155,
    -1380), (-780, 1260, 7245)), 0, 0, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0058 : BasePool := (.node gPool3p5_pool5_part_0056
    gPool3p5_pool5_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0059 : BasePool := (.node gPool3p5_pool5_part_0055
    gPool3p5_pool5_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0060 : BasePool := (.node gPool3p5_pool5_part_0052
    gPool3p5_pool5_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0061 : BasePool := (.node gPool3p5_pool5_part_0045
    gPool3p5_pool5_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0062 : BasePool := (.node gPool3p5_pool5_part_0030
    gPool3p5_pool5_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0063 : BasePool := (.leaf ⟨((-4369, -5542, 2210), (-442,
    -2431, -6970), (5950,
    -4250, 1105)), 1, 1, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0064 : BasePool := (.leaf ⟨((-6545, 238, -3434), (-3230,
    -2975, 5950), (-1190, 6766,
    2737)), 1, 6, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0065 : BasePool := (.node gPool3p5_pool5_part_0063
    gPool3p5_pool5_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0066 : BasePool := (.leaf ⟨((-4097, -4454, 4250), (170,
    -5185,
    -5270), (6154,
    -2822, 2975)), 2, 4, 0, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0067 : BasePool := (.leaf ⟨((2975, -238, 6766), (-3230,
    -6545,
    1190), (5950, -3434,
    -2737)), 2, 5, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0068 : BasePool := (.node gPool3p5_pool5_part_0066
    gPool3p5_pool5_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0069 : BasePool := (.node gPool3p5_pool5_part_0065
    gPool3p5_pool5_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0070 : BasePool := (.leaf ⟨((-2465, 4318, 5474), (4930,
    5185,
    -1870),
    (-4930, 3026, -4607)), 2, 5, 0, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0071 : BasePool := (.leaf ⟨((-6545, -1870, -2890), (-1870,
    -3281, 6358),
    (-2890, 6358, 2431)), 4, 6, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0072 : BasePool := (.node gPool3p5_pool5_part_0070
    gPool3p5_pool5_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0073 : BasePool := (.leaf ⟨((-6545, 1190, 3230), (1190,
    -5729,
    4522),
    (3230, 4522, 4879)), 4, 6, 0, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0074 : BasePool := (.leaf ⟨((7245, 1260, -780), (-1380,
    7155,
    -1260), (540,
    1380, 7245)), 0, 0, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0075 : BasePool := (.node gPool3p5_pool5_part_0073
    gPool3p5_pool5_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0076 : BasePool := (.node gPool3p5_pool5_part_0072
    gPool3p5_pool5_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0077 : BasePool := (.node gPool3p5_pool5_part_0069
    gPool3p5_pool5_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0078 : BasePool := (.leaf ⟨((-2325, 6480, 2700), (6480,
    3075,
    -1800), (-2700, 1800, -6645)), 0, 0, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0079 : BasePool := (.leaf ⟨((3915, -3480, -5220), (6120,
    765,
    4080),
    (-1380, -6480, 3285)), 0, 0, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0080 : BasePool := (.node gPool3p5_pool5_part_0078
    gPool3p5_pool5_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0081 : BasePool := (.leaf ⟨((-3555, -240, 6480), (6480,
    -405,
    3540), (240, 7380, 405)), 0, 0, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0082 : BasePool := (.leaf ⟨((-7055, 2210, -170), (-1870,
    -6239, -3502),
    (-1190, -3298, 6511)), 3, 5, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0083 : BasePool := (.node gPool3p5_pool5_part_0081
    gPool3p5_pool5_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0084 : BasePool := (.node gPool3p5_pool5_part_0080
    gPool3p5_pool5_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0085 : BasePool := (.leaf ⟨((-4607, -4930, 3026), (5474,
    -2465, 4318), (-1870, 4930, 5185)), 4, 3, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0086 : BasePool := (.leaf ⟨((-1245, 3960, 6120), (-6120,
    2805,
    -3060), (-3960, -5580, 2805)), 0, 0, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0087 : BasePool := (.node gPool3p5_pool5_part_0085
    gPool3p5_pool5_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0088 : BasePool := (.leaf ⟨((-1035, -4020, -6120), (180,
    6165, -4080), (7320, -720, -765)), 0, 0, 1, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0089 : BasePool := (.leaf ⟨((6315, -720, -3780), (-720,
    6915,
    -2520), (3780, 2520, 5835)), 0, 0, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0090 : BasePool := (.node gPool3p5_pool5_part_0088
    gPool3p5_pool5_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0091 : BasePool := (.node gPool3p5_pool5_part_0087
    gPool3p5_pool5_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0092 : BasePool := (.node gPool3p5_pool5_part_0084
    gPool3p5_pool5_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0093 : BasePool := (.node gPool3p5_pool5_part_0077
    gPool3p5_pool5_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0094 : BasePool := (.leaf ⟨((4275,
    1980, -5700), (-4020, -4275, -4500), (-4500, 5700, -1395)), 0, 0, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0095 : BasePool := (.leaf ⟨((5835,
    -3780, 2520), (3780, 6315, 720), (-2520, 720, 6915)), 0, 0, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0096 : BasePool := (.node gPool3p5_pool5_part_0094
    gPool3p5_pool5_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0097 : BasePool := (.leaf ⟨((-6645,
    2700, -1800), (-2700, -2325, 6480), (1800, 6480, 3075)), 0, 0, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0098 : BasePool := (.leaf ⟨((-2975, 6154,
    2822), (4250, 4097, -4454), (-5270, -170, -5185)), 2, 5, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0099 : BasePool := (.node gPool3p5_pool5_part_0097
    gPool3p5_pool5_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0100 : BasePool := (.node gPool3p5_pool5_part_0096
    gPool3p5_pool5_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0101 : BasePool := (.leaf ⟨((-4097, 170, -6154), (4454,
    5185,
    -2822), (4250, -5270, -2975)), 4, 3, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0102 : BasePool := (.leaf ⟨((-2205, 5760, 4080), (-6720,
    -405,
    -3060), (-2160, -4620, 5355)), 0, 0, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0103 : BasePool := (.node gPool3p5_pool5_part_0101
    gPool3p5_pool5_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0104 : BasePool := (.leaf ⟨((2595, 6120, -3240), (-6840,
    2805,
    -180), (1080, 3060, 6645)), 0, 0, 2, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0105 : BasePool := (.leaf ⟨((-7155, -180, -1860), (-1860,
    1395, 7020), (180, 7260, -1395)), 0, 0, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0106 : BasePool := (.node gPool3p5_pool5_part_0104
    gPool3p5_pool5_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0107 : BasePool := (.node gPool3p5_pool5_part_0103
    gPool3p5_pool5_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0108 : BasePool := (.node gPool3p5_pool5_part_0100
    gPool3p5_pool5_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0109 : BasePool := (.leaf ⟨((7155, -1260, 1380), (1380,
    7245,
    -540), (-1260, 780, 7245)), 0, 0, 12,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0110 : BasePool := (.leaf ⟨((-6435, -3480, -1080), (1080,
    -3915, 6180), (-3480, 5220, 3915)), 0, 0, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0111 : BasePool := (.node gPool3p5_pool5_part_0109
    gPool3p5_pool5_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0112 : BasePool := (.leaf ⟨((-3555, 6480, 240), (240, 405,
    -7380), (-6480, -3540, -405)), 0, 0, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0113 : BasePool := (.leaf ⟨((5355, -780, 5040), (3060,
    -5355,
    -4080), (4080, 5040, -3555)), 0, 0, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0114 : BasePool := (.node gPool3p5_pool5_part_0112
    gPool3p5_pool5_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0115 : BasePool := (.node gPool3p5_pool5_part_0111
    gPool3p5_pool5_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0116 : BasePool := (.leaf ⟨((5423, 2890, -4114), (-986,
    6545,
    3298), (4930, -1870, 5185)), 3, 3, 0,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0117 : BasePool := (.leaf ⟨((5185, -4114, 3298), (-4930,
    -5423, 986), (1870, -2890, -6545)), 3, 5, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0118 : BasePool := (.node gPool3p5_pool5_part_0116
    gPool3p5_pool5_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0119 : BasePool := (.leaf ⟨((-5185, -5270, -170), (2822,
    -2975, 6154), (-4454, 4250, 4097)), 4, 3, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0120 : BasePool := (.leaf ⟨((-6545, 3230, 1190), (3230,
    4879,
    4522), (1190, 4522, -5729)), 4, 5, 0, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0121 : BasePool := (.node gPool3p5_pool5_part_0119
    gPool3p5_pool5_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0122 : BasePool := (.node gPool3p5_pool5_part_0118
    gPool3p5_pool5_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0123 : BasePool := (.node gPool3p5_pool5_part_0115
    gPool3p5_pool5_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0124 : BasePool := (.node gPool3p5_pool5_part_0108
    gPool3p5_pool5_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0125 : BasePool := (.node gPool3p5_pool5_part_0093
    gPool3p5_pool5_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0126 : BasePool := (.node gPool3p5_pool5_part_0062
    gPool3p5_pool5_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0127 : BasePool := (.leaf ⟨((-2975, -6154, 2822), (-4250,
    4097, 4454),
    (-5270, 170, -5185)), 4, 6, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0128 : BasePool := (.leaf ⟨((1485, -5580, 4620), (6180,
    -1485,
    -3780), (3780,
    4620, 4365)), 0, 0, 8, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0129 : BasePool := (.node gPool3p5_pool5_part_0127
    gPool3p5_pool5_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0130 : BasePool := (.leaf ⟨((-6645, 2700, 1800), (-2700,
    -2325, -6480),
    (-1800, -6480, 3075)), 0, 0, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0131 : BasePool := (.leaf ⟨((-6165, 4020, -720), (180,
    -1035,
    -7320),
    (-4080, -6120, 765)), 0, 0, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0132 : BasePool := (.node gPool3p5_pool5_part_0130
    gPool3p5_pool5_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0133 : BasePool := (.node gPool3p5_pool5_part_0129
    gPool3p5_pool5_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0134 : BasePool := (.leaf ⟨((5185, -4318, 3026), (-4930,
    -2465, 4930), (-1870, -5474, -4607)), 4, 5, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0135 : BasePool := (.leaf ⟨((-6785, -2270, -1870), (-1430,
    6655, -2890), (2570, -2290, -6545)), 2, 0, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0136 : BasePool := (.node gPool3p5_pool5_part_0134
    gPool3p5_pool5_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0137 : BasePool := (.leaf ⟨((-405, -5760, -4620),
    (1584, -4587, 5580), (-7212, -684, 1485)), 0, 4, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0138 : BasePool := (.leaf ⟨((5235, 4068, -3276),
    (-5220, 3915, -3480), (-180, 4776, 5643)), 0, 5, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0139 : BasePool := (.node gPool3p5_pool5_part_0137
    gPool3p5_pool5_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0140 : BasePool := (.node gPool3p5_pool5_part_0136
    gPool3p5_pool5_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0141 : BasePool := (.node gPool3p5_pool5_part_0133
    gPool3p5_pool5_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0142 : BasePool := (.leaf ⟨((4275, 1188, 5916), (-1980,
    7125,
    0), (-5700, -1584, 4437)), 0, 6, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0143 : BasePool := (.leaf ⟨((-5355,
    -3060, -4080), (780, 5355, -5040), (5040, -4080, -3555)), 0, 0, 3, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0144 : BasePool := (.node gPool3p5_pool5_part_0142
    gPool3p5_pool5_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0145 : BasePool := (.leaf ⟨((-3285, 5220, -4080), (-1380,
    3915, 6120), (6480, 3480, -765)), 0, 0, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0146 : BasePool := (.leaf ⟨((5835,
    -2520, -3780), (2520, 6915, -720), (3780, -720, 6315)), 0, 0, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0147 : BasePool := (.node gPool3p5_pool5_part_0145
    gPool3p5_pool5_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0148 : BasePool := (.node gPool3p5_pool5_part_0144
    gPool3p5_pool5_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0149 : BasePool := (.leaf ⟨((-6815, -2030, -2030), (-70,
    5345,
    -5110), (2870, -4690, -4945)), 1, 0, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0150 : BasePool := (.leaf ⟨((-5215, 2570, -4570), (5230,
    2095,
    -4790), (-370, -6610, -3295)), 1, 0, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0151 : BasePool := (.node gPool3p5_pool5_part_0149
    gPool3p5_pool5_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0152 : BasePool := (.leaf ⟨((-4465, 4970, 3170), (5570,
    2255,
    4310), (1930, 4990, -5105)), 1, 0, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0153 : BasePool := (.leaf ⟨((145, -5510, -4930), (-6910,
    -1855, 1870), (-2630, 4570, -5185)), 2, 0, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0154 : BasePool := (.node gPool3p5_pool5_part_0152
    gPool3p5_pool5_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0155 : BasePool := (.node gPool3p5_pool5_part_0151
    gPool3p5_pool5_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0156 : BasePool := (.node gPool3p5_pool5_part_0148
    gPool3p5_pool5_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0157 : BasePool := (.node gPool3p5_pool5_part_0141
    gPool3p5_pool5_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0158 : BasePool := (.leaf ⟨((-5185, 170, -5270), (5230,
    1105,
    -5110), (670, -7310, -895)),
    2, 0, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0159 : BasePool := (.leaf ⟨((7265, 170, -1370), (1330,
    1105,
    7190), (370, -7310, 1055)), 2, 0, 3,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0160 : BasePool := (.node gPool3p5_pool5_part_0158
    gPool3p5_pool5_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0161 : BasePool := (.leaf ⟨((6545, -1870, 2890), (470,
    -5665,
    -4730), (3410, 4370, -4895)), 2, 0, 5,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0162 : BasePool := (.leaf ⟨((-6415, -1330, 3430), (-3430,
    4655, -4610), (-1330, -5590, -4655)), 2, 0, 5,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0163 : BasePool := (.node gPool3p5_pool5_part_0161
    gPool3p5_pool5_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0164 : BasePool := (.node gPool3p5_pool5_part_0160
    gPool3p5_pool5_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0165 : BasePool := (.leaf ⟨((4945, 5110, 2030), (-4690,
    5345,
    -2030), (-2870, 70, 6815)), 2,
    0, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0166 : BasePool := (.leaf ⟨((4945, -2030, -5110), (2870,
    6815,
    70), (4690, -2030, 5345)), 2, 0, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0167 : BasePool := (.node gPool3p5_pool5_part_0165
    gPool3p5_pool5_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0168 : BasePool := (.leaf ⟨((3745, 4990, -3970), (3590,
    -5455,
    -3470), (-5270, -170, -5185)), 2, 0, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0169 : BasePool := (.leaf ⟨((-5215, -4570, -2570), (-370,
    -3295, 6610), (-5230, 4790, 2095)), 2, 0, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0170 : BasePool := (.node gPool3p5_pool5_part_0168
    gPool3p5_pool5_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0171 : BasePool := (.node gPool3p5_pool5_part_0167
    gPool3p5_pool5_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0172 : BasePool := (.node gPool3p5_pool5_part_0164
    gPool3p5_pool5_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0173 : BasePool := (.leaf ⟨((-2975, -4250, 5270), (-6770,
    1825, -2350), (50, -5770, -4625)),
    2, 0, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0174 : BasePool := (.leaf ⟨((-6545, -3430, -290), (3230,
    -6335, 2030), (-1190, 1670, 7105)), 3, 0,
    18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0175 : BasePool := (.node gPool3p5_pool5_part_0173
    gPool3p5_pool5_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0176 : BasePool := (.leaf ⟨((4495, -2590, 5270), (-3190,
    4495,
    4930), (-4930, -5270, 1615)), 4,
    0, 4, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0177 : BasePool := (.leaf ⟨((1745, -4730, 5410), (-6770,
    785,
    2870), (-2410, -5630, -4145)), 4, 0, 6,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0178 : BasePool := (.node gPool3p5_pool5_part_0176
    gPool3p5_pool5_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0179 : BasePool := (.node gPool3p5_pool5_part_0175
    gPool3p5_pool5_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0180 : BasePool := (.leaf ⟨((-3123, -3060, 5964), (-5364,
    -2805, -4248), (4020, -6120,
    -1035)), 0, 3, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0181 : BasePool := (.leaf ⟨((3213, -4284, 5100), (-3780,
    -5835, -2520), (5484, -1512,
    -4725)), 0, 4, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0182 : BasePool := (.node gPool3p5_pool5_part_0180
    gPool3p5_pool5_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0183 : BasePool := (.leaf ⟨((-4779, -5328, 1860), (5472,
    -4971, -180), (1380,
    1260, 7155)), 0, 4, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0184 : BasePool := (.leaf ⟨((7155, 1860, -180), (1596,
    -6453,
    -3240), (-972, 3096,
    -6645)), 0, 4, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0185 : BasePool := (.node gPool3p5_pool5_part_0183
    gPool3p5_pool5_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0186 : BasePool := (.node gPool3p5_pool5_part_0182
    gPool3p5_pool5_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0187 : BasePool := (.node gPool3p5_pool5_part_0179
    gPool3p5_pool5_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0188 : BasePool := (.node gPool3p5_pool5_part_0172
    gPool3p5_pool5_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0189 : BasePool := (.node gPool3p5_pool5_part_0157
    gPool3p5_pool5_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0190 : BasePool := (.leaf ⟨((-6219, -3108, -2520),
    (-3108, 819, 6660), (-2520, 6660, -1995)), 0, 4, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0191 : BasePool := (.leaf ⟨((-6315, 1692, 3456), (3780,
    1485, 6180), (720, 7044, -2133)), 0, 5, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0192 : BasePool := (.node gPool3p5_pool5_part_0190
    gPool3p5_pool5_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0193 : BasePool := (.leaf ⟨((3285, 6624, 132), (6480,
    -3243, 1476), (1380, -540, -7245)), 0, 5, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0194 : BasePool := (.leaf ⟨((-3075, 5328, -4104), (-6480,
    -3555, 240), (-1800, 3696, 6147)), 0, 6, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0195 : BasePool := (.node gPool3p5_pool5_part_0193
    gPool3p5_pool5_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0196 : BasePool := (.node gPool3p5_pool5_part_0192
    gPool3p5_pool5_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0197 : BasePool := (.leaf ⟨((6165, -2784, -2988),
    (-4080, -4437, -4284), (-180, 5220, -5235)), 0, 6, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0198 : BasePool := (.leaf ⟨((-765, -2448, -6936),
    (-720, -6915, 2520), (-7320, 936, 477)), 0, 6, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0199 : BasePool := (.node gPool3p5_pool5_part_0197
    gPool3p5_pool5_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0200 : BasePool := (.leaf ⟨((5355, -1428, -4896),
    (4620, 4365, 3780), (2160, -5796, 4053)), 0, 6, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0201 : BasePool := (.leaf ⟨((5355, 780, -5040), (5100,
    -819, 5292), (0, -7308, -1131)), 0, 6, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0202 : BasePool := (.node gPool3p5_pool5_part_0200
    gPool3p5_pool5_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0203 : BasePool := (.node gPool3p5_pool5_part_0199
    gPool3p5_pool5_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0204 : BasePool := (.node gPool3p5_pool5_part_0196
    gPool3p5_pool5_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0205 : BasePool := (.leaf ⟨((-5355,
    -4080, -3060), (2160, 2205, -6720), (4620, -5760, -405)), 0, 0, 5, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0206 : BasePool := (.leaf ⟨((-6165, 4020,
    720), (180, -1035, 7320), (4080, 6120, 765)), 0, 0, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0207 : BasePool := (.node gPool3p5_pool5_part_0205
    gPool3p5_pool5_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0208 : BasePool := (.leaf ⟨((-5355, 4500,
    -2400), (-5100, -4725, 2520), (0, 3480, 6525)), 0, 0, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0209 : BasePool := (.leaf ⟨((-4145, 1450, 5950),
    (6050, -145, 4250), (950, 7250, -1105)), 1, 0, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0210 : BasePool := (.node gPool3p5_pool5_part_0208
    gPool3p5_pool5_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0211 : BasePool := (.node gPool3p5_pool5_part_0207
    gPool3p5_pool5_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0212 : BasePool := (.leaf ⟨((-6415, -3430,
    -1330), (1330, -4655, 5590), (-3430, 4610, 4655)), 1, 0, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0213 : BasePool := (.leaf ⟨((2255, -4990, 4970),
    (-4310, -5105, -3170), (5570, -1930, -4465)), 1, 0, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0214 : BasePool := (.node gPool3p5_pool5_part_0212
    gPool3p5_pool5_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0215 : BasePool := (.leaf ⟨((7295, -70,
    -1210), (-670, -6385, -3670), (-1010, 3730, -6305)), 1, 0, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0216 : BasePool := (.leaf ⟨((-4655, -5270,
    -2290), (1630, 1615, -7030), (5510, -4930, 145)), 2, 0, 2, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0217 : BasePool := (.node gPool3p5_pool5_part_0215
    gPool3p5_pool5_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0218 : BasePool := (.node gPool3p5_pool5_part_0214
    gPool3p5_pool5_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0219 : BasePool := (.node gPool3p5_pool5_part_0211
    gPool3p5_pool5_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0220 : BasePool := (.node gPool3p5_pool5_part_0204
    gPool3p5_pool5_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0221 : BasePool := (.leaf ⟨((-65, 6970, -2470), (6530,
    -1105,
    -3290), (-3470, -2210, -6145)), 2, 0, 3,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0222 : BasePool := (.leaf ⟨((6545, -2890, 1870), (-2290,
    -6655, -2270), (2570, 1430, -6785)), 2, 0, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0223 : BasePool := (.node gPool3p5_pool5_part_0221
    gPool3p5_pool5_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0224 : BasePool := (.leaf ⟨((-6655, 470, 3190), (-3170,
    385,
    -6670), (-590, -7370, -145)), 2, 0, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0225 : BasePool := (.leaf ⟨((-6145, -3850, 1450), (-1150,
    -895, -7250), (3950, -6250, 145)), 2, 0, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0226 : BasePool := (.node gPool3p5_pool5_part_0224
    gPool3p5_pool5_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0227 : BasePool := (.node gPool3p5_pool5_part_0223
    gPool3p5_pool5_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0228 : BasePool := (.leaf ⟨((-6545, 3010, 1670), (-1190,
    -5345, 4970), (3230, 4130, 5215)), 2, 0,
    18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0229 : BasePool := (.leaf ⟨((-2975, 3730, -5650), (4250,
    -3775, -4730), (-5270, -5150, -625)), 2, 0, 18,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0230 : BasePool := (.node gPool3p5_pool5_part_0228
    gPool3p5_pool5_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0231 : BasePool := (.leaf ⟨((-5345, 1190, -4970), (-3010,
    -6545, 1670), (-4130, 3230, 5215)), 3, 0,
    2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0232 : BasePool := (.leaf ⟨((-6545, 3410, -470), (-2890,
    -4895, 4730), (1870, 4370, 5665)), 3, 0, 18,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0233 : BasePool := (.node gPool3p5_pool5_part_0231
    gPool3p5_pool5_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0234 : BasePool := (.node gPool3p5_pool5_part_0230
    gPool3p5_pool5_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0235 : BasePool := (.node gPool3p5_pool5_part_0227
    gPool3p5_pool5_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0236 : BasePool := (.leaf ⟨((3745, 5270, 3590), (-3970,
    5185,
    -3470), (-4990, -170,
    5455)), 4, 0, 3, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0237 : BasePool := (.leaf ⟨((-4705, -5390, 1870), (-3190,
    4495, 4930), (-4730, 2330,
    -5185)), 4, 0, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0238 : BasePool := (.node gPool3p5_pool5_part_0236
    gPool3p5_pool5_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0239 : BasePool := (.leaf ⟨((4895, 1450, 5350), (2050,
    -7105,
    50), (5150, 1450,
    -5105)), 4, 0, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0240 : BasePool := (.leaf ⟨((-6415, 1330, 3430), (3430,
    4655,
    4610), (-1330, 5590, -4655)),
    4, 0, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0241 : BasePool := (.node gPool3p5_pool5_part_0239
    gPool3p5_pool5_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0242 : BasePool := (.node gPool3p5_pool5_part_0238
    gPool3p5_pool5_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0243 : BasePool := (.leaf ⟨((4495, -5770, -1090), (2030,
    2815,
    -6530), (5510, 3670,
    3295)), 4, 0, 14, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0244 : BasePool := (.leaf ⟨((-5615, -4030, 2630), (2470,
    1055,
    6890), (-4130, 6110, 545)),
    4, 0, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0245 : BasePool := (.node gPool3p5_pool5_part_0243
    gPool3p5_pool5_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0246 : BasePool := (.leaf ⟨((-483, -7344, -720), (-720,
    765,
    -7320), (7344, -408, -765)),
    0, 1, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0247 : BasePool := (.leaf ⟨((4851, 2268, 5100), (3132,
    -6699,
    0), (4620, 2160, -5355)), 0, 1, 4,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0248 : BasePool := (.node gPool3p5_pool5_part_0246
    gPool3p5_pool5_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0249 : BasePool := (.node gPool3p5_pool5_part_0245
    gPool3p5_pool5_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0250 : BasePool := (.node gPool3p5_pool5_part_0242
    gPool3p5_pool5_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0251 : BasePool := (.node gPool3p5_pool5_part_0235
    gPool3p5_pool5_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0252 : BasePool := (.node gPool3p5_pool5_part_0220
    gPool3p5_pool5_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0253 : BasePool := (.node gPool3p5_pool5_part_0189
    gPool3p5_pool5_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0254 : BasePool := (.node gPool3p5_pool5_part_0126
    gPool3p5_pool5_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0255 : BasePool := (.leaf ⟨((-3915, 6180, -1080),
    (-5916, -3213, 3060), (2088, 2484, 6645)), 0, 1, 7, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0256 : BasePool := (.leaf ⟨((4149, 2232, 5700), (-5832,
    -651, 4500), (1860, -7020, 1395)), 0, 1, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0257 : BasePool := (.node gPool3p5_pool5_part_0255
    gPool3p5_pool5_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0258 : BasePool := (.leaf ⟨((3285, 1380, 6480), (-6396,
    2547, 2700), (-1728, -6804, 2325)), 0, 1, 8, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0259 : BasePool := (.leaf ⟨((2691, 0, -6888), (0, -7395,
    0),
    (-6888, 0, -2691)), 0, 3, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0260 : BasePool := (.node gPool3p5_pool5_part_0258
    gPool3p5_pool5_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0261 : BasePool := (.node gPool3p5_pool5_part_0257
    gPool3p5_pool5_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0262 : BasePool := (.leaf ⟨((-6579, 3060, -1428), (180,
    -2805,
    -6840), (-3372, -6120, 2421)), 0, 3, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0263 : BasePool := (.leaf ⟨((-765, -4080, 6120), (-6288,
    3555,
    1584), (-3816, -5040, -3837)), 0, 3, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0264 : BasePool := (.node gPool3p5_pool5_part_0262
    gPool3p5_pool5_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0265 : BasePool := (.leaf ⟨((3243, 540, -6624), (1476,
    -7245, 132), (-6480, -1380, -3285)), 0, 3, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0266 : BasePool := (.leaf ⟨((-6477, 180, -3564), (-1836,
    6165,
    3648), (3060, 4080, -5355)), 0, 3, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0267 : BasePool := (.node gPool3p5_pool5_part_0265
    gPool3p5_pool5_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0268 : BasePool := (.node gPool3p5_pool5_part_0264
    gPool3p5_pool5_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0269 : BasePool := (.node gPool3p5_pool5_part_0261
    gPool3p5_pool5_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0270 : BasePool := (.leaf ⟨((51, 7380, -468),
    (3060, 405, 6720), (6732, -240, -3051)), 0, 3, 18, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0271 : BasePool := (.leaf ⟨((-5133, -4356, -3060),
    (-5220, 3285, 4080), (-1044, 4992, -5355)), 0, 4, 1, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0272 : BasePool := (.node gPool3p5_pool5_part_0270
    gPool3p5_pool5_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0273 : BasePool := (.leaf ⟨((-6165, -4080,
    -180), (-2784, 4437, -5220), (2988, -4284, -5235)), 0, 4, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0274 : BasePool := (.leaf ⟨((117, 1044, -7320),
    (7380, 435, 180), (456, -7308, -1035)), 0, 4, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0275 : BasePool := (.node gPool3p5_pool5_part_0273
    gPool3p5_pool5_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0276 : BasePool := (.node gPool3p5_pool5_part_0272
    gPool3p5_pool5_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0277 : BasePool := (.leaf ⟨((5643, 4776,
    180), (3480, -3915, -5220), (-3276, 4068, -5235)), 0, 4, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0278 : BasePool := (.leaf ⟨((-5661, 2448,
    -4080), (-2448, 3939, 5760), (4080, 5760, -2205)), 0, 4, 18, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0279 : BasePool := (.node gPool3p5_pool5_part_0277
    gPool3p5_pool5_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0280 : BasePool := (.leaf ⟨((-4365,
    1428, -5796), (4620, 5355, -2160), (3780, -4896, -4053)), 0, 5, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0281 : BasePool := (.leaf ⟨((-6915, -2448,
    936), (720, 765, 7320), (-2520, 6936, -477)), 0, 5, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0282 : BasePool := (.node gPool3p5_pool5_part_0280
    gPool3p5_pool5_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0283 : BasePool := (.node gPool3p5_pool5_part_0279
    gPool3p5_pool5_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0284 : BasePool := (.node gPool3p5_pool5_part_0276
    gPool3p5_pool5_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0285 : BasePool := (.node gPool3p5_pool5_part_0269
    gPool3p5_pool5_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0286 : BasePool := (.leaf ⟨((3555, -4080, -5040), (240,
    -5661,
    4752), (-6480, -2448, -2589)), 0, 5, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0287 : BasePool := (.leaf ⟨((-4275, 5004, 3372), (-4500,
    -5397, 2304), (4020, -720, 6165)), 0, 5, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0288 : BasePool := (.node gPool3p5_pool5_part_0286
    gPool3p5_pool5_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0289 : BasePool := (.leaf ⟨((6645, 1800, -2700), (-3240,
    3339,
    -5748), (-180, 6348, 3789)), 0, 5, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0290 : BasePool := (.leaf ⟨((-3915, 4572, 4296), (5220,
    -435,
    5220), (3480, 5796, -2997)), 0, 5, 15, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0291 : BasePool := (.node gPool3p5_pool5_part_0289
    gPool3p5_pool5_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0292 : BasePool := (.node gPool3p5_pool5_part_0288
    gPool3p5_pool5_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0293 : BasePool := (.leaf ⟨((-3915, -2088, -5916), (6120,
    -2805, -3060), (-1380, -6516, 3213)), 0, 6, 1,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0294 : BasePool := (.leaf ⟨((-5835, -252, 4536), (-3780,
    4365,
    -4620), (-2520, -5964, -3573)), 0, 6, 6, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0295 : BasePool := (.node gPool3p5_pool5_part_0293
    gPool3p5_pool5_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0296 : BasePool := (.leaf ⟨((-7155, 180, 1860), (-1260,
    4971,
    -5328), (-1380, -5472, -4779)), 0, 6, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0297 : BasePool := (.leaf ⟨((2805, -1224, 6732), (6840,
    693,
    -2724), (-180, 7260, 1395)), 0, 6, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0298 : BasePool := (.node gPool3p5_pool5_part_0296
    gPool3p5_pool5_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0299 : BasePool := (.node gPool3p5_pool5_part_0295
    gPool3p5_pool5_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0300 : BasePool := (.node gPool3p5_pool5_part_0292
    gPool3p5_pool5_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0301 : BasePool := (.leaf ⟨((-2595, -4968, 4824), (6120,
    765,
    4080), (-3240, 5424, 3843)), 0, 6, 8,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0302 : BasePool := (.leaf ⟨((3285, -132, -6624), (1380,
    7245,
    540), (6480, -1476, 3243)), 0, 6, 11, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0303 : BasePool := (.node gPool3p5_pool5_part_0301
    gPool3p5_pool5_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0304 : BasePool := (.leaf ⟨((-2325, 6480, -2700), (6480,
    3075,
    1800), (2700, -1800, -6645)), 0, 0, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0305 : BasePool := (.leaf ⟨((-3695, 5410, 3430), (4090,
    -1055,
    6070), (4930, 4930, -2465)), 1, 0, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0306 : BasePool := (.node gPool3p5_pool5_part_0304
    gPool3p5_pool5_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0307 : BasePool := (.node gPool3p5_pool5_part_0303
    gPool3p5_pool5_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0308 : BasePool := (.leaf ⟨((3745, -1610, -6170), (290,
    -7105,
    2030), (-6370, -1270, -3535)), 1, 0,
    12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0309 : BasePool := (.leaf ⟨((4495, 3190, -4930), (5390,
    -4705,
    1870), (-2330, -4730, -5185)), 2, 0, 4,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0310 : BasePool := (.node gPool3p5_pool5_part_0308
    gPool3p5_pool5_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0311 : BasePool := (.leaf ⟨((1745, -7030, -1490), (3970,
    -335,
    6230), (-5990, -2270, 3695)), 2, 0,
    10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0312 : BasePool := (.leaf ⟨((4945, 4690, 2870), (5110,
    -5345,
    -70), (2030, 2030, -6815)), 2, 0, 11,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0313 : BasePool := (.node gPool3p5_pool5_part_0311
    gPool3p5_pool5_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0314 : BasePool := (.node gPool3p5_pool5_part_0310
    gPool3p5_pool5_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0315 : BasePool := (.node gPool3p5_pool5_part_0307
    gPool3p5_pool5_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0316 : BasePool := (.node gPool3p5_pool5_part_0300
    gPool3p5_pool5_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0317 : BasePool := (.node gPool3p5_pool5_part_0285
    gPool3p5_pool5_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0318 : BasePool := (.leaf ⟨((7105, -1450, 1450), (-2050,
    -4895,
    5150), (-50, -5350, -5105)), 3, 0, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0319 : BasePool := (.leaf ⟨((-6655, -590, 3170), (-3190,
    145,
    -6670),
    (470, -7370, -385)), 3, 0, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0320 : BasePool := (.node gPool3p5_pool5_part_0318
    gPool3p5_pool5_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0321 : BasePool := (.leaf ⟨((-4465, -4970, 3170), (-5570,
    2255,
    -4310), (1930, -4990, -5105)), 3, 0, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0322 : BasePool := (.leaf ⟨((5345, 4690, 2030), (-5110,
    4945,
    2030), (-70, -2870, 6815)), 3, 0, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0323 : BasePool := (.node gPool3p5_pool5_part_0321
    gPool3p5_pool5_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0324 : BasePool := (.node gPool3p5_pool5_part_0320
    gPool3p5_pool5_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0325 : BasePool := (.leaf ⟨((7105, 1190, 1670), (290,
    -6545, 3430), (2030, -3230, -6335)), 4, 0, 2, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0326 : BasePool := (.leaf ⟨((-4145, -5950, -1450), (-950,
    -1105, 7250), (-6050, 4250, -145)), 4, 0, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0327 : BasePool := (.node gPool3p5_pool5_part_0325
    gPool3p5_pool5_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0328 : BasePool := (.leaf ⟨((7265, -170, -1370), (-1330,
    1105, -7190), (370, 7310, 1055)), 4, 0, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0329 : BasePool := (.leaf ⟨((7135, -1930, 230), (-1870,
    -7055,
    -1190), (530, 1090, -7295)), 4, 0, 6, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0330 : BasePool := (.node gPool3p5_pool5_part_0328
    gPool3p5_pool5_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0331 : BasePool := (.node gPool3p5_pool5_part_0327
    gPool3p5_pool5_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0332 : BasePool := (.node gPool3p5_pool5_part_0324
    gPool3p5_pool5_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0333 : BasePool := (.leaf ⟨((4495, 5390,
    2330), (3190, -4705, 4730), (4930, -1870, -5185)), 4, 0, 8, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0334 : BasePool := (.leaf ⟨((5345, 70, 5110),
    (2030, -6815, -2030), (4690, 2870, -4945)), 4, 0, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0335 : BasePool := (.node gPool3p5_pool5_part_0333
    gPool3p5_pool5_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0336 : BasePool := (.leaf ⟨((5375, -1850,
    -4730), (-4270, -5375, -2750), (-2750, 4730, -4975)), 4, 0, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0337 : BasePool := (.leaf ⟨((5105, 5350,
    -50), (-5150, 4895, -2050), (-1450, 1450, 7105)), 4, 0, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0338 : BasePool := (.node gPool3p5_pool5_part_0336
    gPool3p5_pool5_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0339 : BasePool := (.node gPool3p5_pool5_part_0335
    gPool3p5_pool5_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0340 : BasePool := (.leaf ⟨((-4895, 5150, -2050), (-5350,
    -5105, -50), (-1450, 1450, 7105)), 4, 0, 14, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0341 : BasePool := (.leaf ⟨((5345, 4690, -2030), (-5110,
    4945,
    -2030), (70, 2870, 6815)), 4, 0, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0342 : BasePool := (.node gPool3p5_pool5_part_0340
    gPool3p5_pool5_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0343 : BasePool := (.leaf ⟨((5105, -50, 5350), (-1450,
    7105,
    1450), (-5150, -2050, 4895)), 4, 0, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0344 : BasePool := (.leaf ⟨((-6785, 2570, 1430), (1870,
    6545,
    -2890), (-2270, -2290, -6655)), 4, 0, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0345 : BasePool := (.node gPool3p5_pool5_part_0343
    gPool3p5_pool5_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0346 : BasePool := (.node gPool3p5_pool5_part_0342
    gPool3p5_pool5_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0347 : BasePool := (.node gPool3p5_pool5_part_0339
    gPool3p5_pool5_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0348 : BasePool := (.node gPool3p5_pool5_part_0332
    gPool3p5_pool5_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0349 : BasePool := (.leaf ⟨((-7055, 2210, 170), (1190,
    4255,
    -5930), (-1870, -5630, -4415)),
    4, 0, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0350 : BasePool := (.leaf ⟨((4149, 132, -6120), (4668,
    -4851,
    3060), (-3960, -5580, -2805)), 0, 1,
    1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0351 : BasePool := (.node gPool3p5_pool5_part_0349
    gPool3p5_pool5_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0352 : BasePool := (.leaf ⟨((3837, 3816, -5040), (-6120,
    765,
    -4080), (-1584, 6288, 3555)), 0, 1,
    6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0353 : BasePool := (.leaf ⟨((6669, -2508, -1980), (-2508,
    -1269, -6840), (1980, 6840, -1995)), 0, 1, 7,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0354 : BasePool := (.node gPool3p5_pool5_part_0352
    gPool3p5_pool5_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0355 : BasePool := (.node gPool3p5_pool5_part_0351
    gPool3p5_pool5_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0356 : BasePool := (.leaf ⟨((-4725, -4500, -3480), (1044,
    -5133, 5220), (-5592, 2844, 3915)),
    0, 1, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0357 : BasePool := (.leaf ⟨((3285, 6480, 1380), (6624,
    -3243,
    -540), (132, 1476, -7245)), 0, 1, 8,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0358 : BasePool := (.node gPool3p5_pool5_part_0356
    gPool3p5_pool5_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0359 : BasePool := (.leaf ⟨((4587, -1584, 5580), (5760,
    405,
    -4620), (684, 7212, 1485)), 0, 1, 11,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0360 : BasePool := (.leaf ⟨((-5397, 2304, -4500), (-720,
    6165,
    4020), (5004, 3372, -4275)), 0, 1, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0361 : BasePool := (.node gPool3p5_pool5_part_0359
    gPool3p5_pool5_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0362 : BasePool := (.node gPool3p5_pool5_part_0358
    gPool3p5_pool5_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0363 : BasePool := (.node gPool3p5_pool5_part_0355
    gPool3p5_pool5_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0364 : BasePool := (.leaf ⟨((-6165, -720, 4020), (2304,
    5397,
    4500), (-3372, 5004, -4275)),
    0, 1, 14, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0365 : BasePool := (.leaf ⟨((5397, 396, -5040), (1260,
    -7245,
    780), (-4896, -1428, -5355)), 0, 1,
    16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0366 : BasePool := (.node gPool3p5_pool5_part_0364
    gPool3p5_pool5_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0367 : BasePool := (.leaf ⟨((-1827, 1800, 6936), (6264,
    -3075,
    2448), (3480, 6480, -765)), 0, 3,
    1, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0368 : BasePool := (.leaf ⟨((-3555, -4080, 5040), (-6288,
    765,
    -3816), (1584, -6120, -3837)), 0, 3, 2,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0369 : BasePool := (.node gPool3p5_pool5_part_0367
    gPool3p5_pool5_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0370 : BasePool := (.node gPool3p5_pool5_part_0366
    gPool3p5_pool5_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0371 : BasePool := (.leaf ⟨((6147, -240, 4104), (3696,
    3555,
    -5328), (-1800, 6480, 3075)), 0,
    3, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0372 : BasePool := (.leaf ⟨((4971, 1260, -5328), (-180,
    -7155,
    -1860), (-5472, 1380, -4779)), 0, 3,
    10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0373 : BasePool := (.node gPool3p5_pool5_part_0371
    gPool3p5_pool5_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0374 : BasePool := (.leaf ⟨((-3915, 3480, 5220), (5592,
    4725,
    1044), (-2844, 4500, -5133)), 0,
    3, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0375 : BasePool := (.leaf ⟨((-117, 7380, 456), (-1044, 435,
    -7308), (-7320, -180, 1035)), 0, 3, 12,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0376 : BasePool := (.node gPool3p5_pool5_part_0374
    gPool3p5_pool5_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0377 : BasePool := (.node gPool3p5_pool5_part_0373
    gPool3p5_pool5_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0378 : BasePool := (.node gPool3p5_pool5_part_0370
    gPool3p5_pool5_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0379 : BasePool := (.node gPool3p5_pool5_part_0363
    gPool3p5_pool5_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0380 : BasePool := (.node gPool3p5_pool5_part_0348
    gPool3p5_pool5_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0381 : BasePool := (.node gPool3p5_pool5_part_0317
    gPool3p5_pool5_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0382 : BasePool := (.leaf ⟨((765, 720, -7320), (-2448,
    -6915,
    -936), (-6936, 2520, -477)), 0, 3, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0383 : BasePool := (.leaf ⟨((4437, -5916, 0), (-1860,
    -1395,
    7020),
    (-5616, -4212, -2325)), 0, 4, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0384 : BasePool := (.node gPool3p5_pool5_part_0382
    gPool3p5_pool5_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0385 : BasePool := (.leaf ⟨((-5517, -2844, -4020), (-3780,
    6315,
    720), (3156, 2592, -6165)), 0, 4, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0386 : BasePool := (.leaf ⟨((3243, -6624, 540), (-6480,
    -3285,
    -1380),
    (1476, 132, -7245)), 0, 4, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0387 : BasePool := (.node gPool3p5_pool5_part_0385
    gPool3p5_pool5_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0388 : BasePool := (.node gPool3p5_pool5_part_0384
    gPool3p5_pool5_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0389 : BasePool := (.leaf ⟨((2805, -3060, 6120), (180,
    -6579,
    -3372), (6840, 1428, -2421)), 0, 5, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0390 : BasePool := (.leaf ⟨((-7155, 1860, 180), (1380,
    4779,
    5472),
    (1260, 5328, -4971)), 0, 5, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0391 : BasePool := (.node gPool3p5_pool5_part_0389
    gPool3p5_pool5_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0392 : BasePool := (.leaf ⟨((-4725, -5688, -84), (-2520,
    1995,
    6660),
    (-5100, 4284, -3213)), 0, 5, 15, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0393 : BasePool := (.leaf ⟨((-7245, 1260, -780), (1260,
    3189,
    -6552),
    (-780, -6552, -3339)), 0, 6, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0394 : BasePool := (.node gPool3p5_pool5_part_0392
    gPool3p5_pool5_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0395 : BasePool := (.node gPool3p5_pool5_part_0391
    gPool3p5_pool5_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0396 : BasePool := (.node gPool3p5_pool5_part_0388
    gPool3p5_pool5_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0397 : BasePool := (.leaf ⟨((-4725, 2568, 5076),
    (-3480, 3915, -5220), (-4500, -5724, -1293)), 0, 6, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0398 : BasePool := (.leaf ⟨((6165, 2304, -3372),
    (720, 5397, 5004), (4020, -4500, 4275)), 0, 6, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0399 : BasePool := (.node gPool3p5_pool5_part_0397
    gPool3p5_pool5_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0400 : BasePool := (.leaf ⟨((3285, 4992, -4356),
    (4080, -5355, -3060), (-5220, -1044, -5133)), 0, 6, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0401 : BasePool := (.leaf ⟨((5903, 4454, 50), (3046,
    -4097, 5350), (3250, -4250, -5105)), 1, 1, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0402 : BasePool := (.node gPool3p5_pool5_part_0400
    gPool3p5_pool5_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0403 : BasePool := (.node gPool3p5_pool5_part_0399
    gPool3p5_pool5_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0404 : BasePool := (.leaf ⟨((-2975, 5950,
    -3230), (-4558, -4369, -3850), (-5006, 442, 5425)), 1, 1, 3, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0405 : BasePool := (.leaf ⟨((4879, 4522,
    -3230), (5510, -4495, 2030), (-722, -3746, -6335)), 1, 1, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0406 : BasePool := (.node gPool3p5_pool5_part_0404
    gPool3p5_pool5_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0407 : BasePool := (.leaf ⟨((6385, 3730,
    70), (-2738, 4591, 5110), (2534, -4438, 5345)), 1, 1, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0408 : BasePool := (.leaf ⟨((5423, 4814, -1450),
    (-4114, 3023, -5350), (-2890, 4730, 4895)), 1, 1, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0409 : BasePool := (.node gPool3p5_pool5_part_0407
    gPool3p5_pool5_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0410 : BasePool := (.node gPool3p5_pool5_part_0406
    gPool3p5_pool5_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0411 : BasePool := (.node gPool3p5_pool5_part_0403
    gPool3p5_pool5_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0412 : BasePool := (.node gPool3p5_pool5_part_0396
    gPool3p5_pool5_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0413 : BasePool := (.leaf ⟨((2431, 5542, -4250), (-3670,
    -2815, -5770), (-5942, 4006, 1825)), 1, 4, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0414 : BasePool := (.leaf ⟨((-527, -2414, 6970), (-5986,
    4223,
    1010), (-4310, -5570, -2255)), 1, 4, 8, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0415 : BasePool := (.node gPool3p5_pool5_part_0413
    gPool3p5_pool5_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0416 : BasePool := (.leaf ⟨((799, -782, -7310), (6610,
    3295,
    370), (3218, -6574, 1055)), 1, 4, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0417 : BasePool := (.leaf ⟨((6545, 1190, 3230), (-2918,
    5599,
    3850), (-1826, -4682, 5425)), 1, 4, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0418 : BasePool := (.node gPool3p5_pool5_part_0416
    gPool3p5_pool5_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0419 : BasePool := (.node gPool3p5_pool5_part_0415
    gPool3p5_pool5_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0420 : BasePool := (.leaf ⟨((-3905, -1610, 6070), (-6202,
    2111, -3430), (-986, -6902, -2465)), 1,
    4, 12, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0421 : BasePool := (.leaf ⟨((6001, 2182, 3730), (-4250,
    1825,
    5770), (782, -6826, 2735)), 1, 4, 18,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0422 : BasePool := (.node gPool3p5_pool5_part_0420
    gPool3p5_pool5_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0423 : BasePool := (.leaf ⟨((4097, -3046, -5350), (-4454,
    -5903, -50), (-4250, 3250, -5105)), 1, 4,
    18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0424 : BasePool := (.leaf ⟨((-5345, -3122, -4046), (4690,
    -671, -5678), (2030, -6670, 2465)), 1, 5, 4,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0425 : BasePool := (.node gPool3p5_pool5_part_0423
    gPool3p5_pool5_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0426 : BasePool := (.node gPool3p5_pool5_part_0422
    gPool3p5_pool5_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0427 : BasePool := (.node gPool3p5_pool5_part_0419
    gPool3p5_pool5_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0428 : BasePool := (.leaf ⟨((5825, -2914, -3502), (2270,
    6785,
    -1870), (3950, 398,
    6239)), 1, 5, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0429 : BasePool := (.leaf ⟨((-1855, -3730, 6110), (350,
    6257,
    3926), (-7150, 1274, -1393)),
    1, 5, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0430 : BasePool := (.node gPool3p5_pool5_part_0428
    gPool3p5_pool5_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0431 : BasePool := (.leaf ⟨((2975, -6562, -1666), (50,
    1841,
    -7162), (6770, 2870, 785)), 1,
    5, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0432 : BasePool := (.leaf ⟨((-1105, -4522, -5746), (-7190,
    1729, 22), (1330, 5590, -4655)), 1, 5, 6,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0433 : BasePool := (.node gPool3p5_pool5_part_0431
    gPool3p5_pool5_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0434 : BasePool := (.node gPool3p5_pool5_part_0430
    gPool3p5_pool5_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0435 : BasePool := (.leaf ⟨((-1745, -4730, 5410), (-5990,
    4033, 1594), (-3970, -4006,
    -4783)), 1, 5, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0436 : BasePool := (.leaf ⟨((5215, -2114, 4798), (-5230,
    -2575, 4550), (370, -6602,
    -3311)), 1, 5, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0437 : BasePool := (.node gPool3p5_pool5_part_0435
    gPool3p5_pool5_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0438 : BasePool := (.leaf ⟨((5215, -686, -5198), (370,
    -7265,
    1330), (-5230,
    -1198, -5089)), 1, 5, 10, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0439 : BasePool := (.leaf ⟨((5185, 3298, 4114), (670, 5311,
    -5102), (-5230, 3950,
    3425)), 1, 5, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0440 : BasePool := (.node gPool3p5_pool5_part_0438
    gPool3p5_pool5_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0441 : BasePool := (.node gPool3p5_pool5_part_0437
    gPool3p5_pool5_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0442 : BasePool := (.node gPool3p5_pool5_part_0434
    gPool3p5_pool5_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0443 : BasePool := (.node gPool3p5_pool5_part_0427
    gPool3p5_pool5_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0444 : BasePool := (.node gPool3p5_pool5_part_0412
    gPool3p5_pool5_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0445 : BasePool := (.leaf ⟨((5455, 790, 4930),
    (-170, 7327, -986), (-4990, 614, 5423)), 1, 6, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0446 : BasePool := (.leaf ⟨((7105, -986, 1798), (-1270,
    2975, 6650), (-1610, -6698, 2689)), 1, 6, 3, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0447 : BasePool := (.node gPool3p5_pool5_part_0445
    gPool3p5_pool5_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0448 : BasePool := (.leaf ⟨((5185, 1462, -5066), (2330,
    -7009, 362), (-4730, -1850, -5375)), 1, 6, 6, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0449 : BasePool := (.leaf ⟨((5105, -4990, -1930), (50,
    -2623,
    6914), (-5350, -4786, -1777)), 1, 6, 8, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0450 : BasePool := (.node gPool3p5_pool5_part_0448
    gPool3p5_pool5_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0451 : BasePool := (.node gPool3p5_pool5_part_0447
    gPool3p5_pool5_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0452 : BasePool := (.leaf ⟨((-5185, 974, -5182),
    (-1870, -7135, 530), (-4930, 1682, 5249)), 1, 6, 18, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0453 : BasePool := (.leaf ⟨((-5455, -790, 4930),
    (-4838, 2641, -4930), (-1234, -6862, -2465)), 2, 1, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0454 : BasePool := (.node gPool3p5_pool5_part_0452
    gPool3p5_pool5_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0455 : BasePool := (.leaf ⟨((-6335, -3230,
    2030), (-722, 4879, 5510), (-3746, 4522, -4495)), 2, 1, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0456 : BasePool := (.leaf ⟨((3151, 4318, -5110),
    (6670, -2465, 2030), (-518, -5474, -4945)), 2, 1, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0457 : BasePool := (.node gPool3p5_pool5_part_0455
    gPool3p5_pool5_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0458 : BasePool := (.node gPool3p5_pool5_part_0454
    gPool3p5_pool5_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0459 : BasePool := (.node gPool3p5_pool5_part_0451
    gPool3p5_pool5_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0460 : BasePool := (.leaf ⟨((3695, -4090, 4930), (502,
    -5489,
    -4930), (6386, 2798, -2465)), 2, 1, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0461 : BasePool := (.leaf ⟨((-7183, -1294, -1190), (-1694,
    6433, 3230), (470, 3410, -6545)), 2, 1, 4, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0462 : BasePool := (.node gPool3p5_pool5_part_0460
    gPool3p5_pool5_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0463 : BasePool := (.leaf ⟨((-3103, -754, 6670), (3746,
    5903,
    2410), (-5570, 4390, -2095)), 2, 1, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0464 : BasePool := (.leaf ⟨((-4927, -4186, -3590), (3514,
    1327, -6370), (4250, -5950, 1105)), 2, 1, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0465 : BasePool := (.node gPool3p5_pool5_part_0463
    gPool3p5_pool5_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0466 : BasePool := (.node gPool3p5_pool5_part_0462
    gPool3p5_pool5_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0467 : BasePool := (.leaf ⟨((1727, -5914, 4090), (-86,
    -4223,
    -6070), (7190, 1370, -1055)), 2, 1, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0468 : BasePool := (.leaf ⟨((-6335, -2030, 3230), (-3746,
    4495, -4522), (-722, -5510, -4879)), 2, 3, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0469 : BasePool := (.node gPool3p5_pool5_part_0467
    gPool3p5_pool5_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0470 : BasePool := (.leaf ⟨((5137, -950, 5234), (4730,
    4145,
    -3890), (-2434, 6050, 3487)), 2, 3, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0471 : BasePool := (.leaf ⟨((-2575, 2270, 6550), (1454,
    -6655,
    2878), (6778, 2290, 1871)), 2, 3, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0472 : BasePool := (.node gPool3p5_pool5_part_0470
    gPool3p5_pool5_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0473 : BasePool := (.node gPool3p5_pool5_part_0469
    gPool3p5_pool5_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0474 : BasePool := (.node gPool3p5_pool5_part_0466
    gPool3p5_pool5_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0475 : BasePool := (.node gPool3p5_pool5_part_0459
    gPool3p5_pool5_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0476 : BasePool := (.leaf ⟨((4031, 5510, 2842), (-2842,
    4655,
    -4994), (-5510, 1630,
    4655)), 2, 3, 11, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0477 : BasePool := (.leaf ⟨((4063, 4270, 4466), (5950,
    -4145,
    -1450), (1666, 4390,
    -5713)), 2, 3, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0478 : BasePool := (.node gPool3p5_pool5_part_0476
    gPool3p5_pool5_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0479 : BasePool := (.leaf ⟨((6127, 4114, 470), (3886,
    -5423,
    -3190), (-1430, 2890,
    -6655)), 2, 4, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0480 : BasePool := (.leaf ⟨((5537, -1666, -4610), (-4334,
    -4913, -3430), (-2290, 5270,
    -4655)), 2, 4, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0481 : BasePool := (.node gPool3p5_pool5_part_0479
    gPool3p5_pool5_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0482 : BasePool := (.node gPool3p5_pool5_part_0478
    gPool3p5_pool5_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0483 : BasePool := (.leaf ⟨((3905, -790, -6230), (6278,
    671,
    3850), (154,
    -7322, 1025)), 2, 4, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0484 : BasePool := (.leaf ⟨((5887, -2066, -3970), (4466,
    3137,
    4990), (290, -6370,
    3745)), 2, 4, 8, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0485 : BasePool := (.node gPool3p5_pool5_part_0483
    gPool3p5_pool5_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0486 : BasePool := (.leaf ⟨((5729, -4522, -1190), (-4550,
    -5825, 230), (-1078, 554,
    -7295)), 2, 4, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0487 : BasePool := (.leaf ⟨((7183, 706, 1610), (994, -7217,
    -1270), (1450, 1450, -7105)),
    2, 4, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0488 : BasePool := (.node gPool3p5_pool5_part_0486
    gPool3p5_pool5_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0489 : BasePool := (.node gPool3p5_pool5_part_0485
    gPool3p5_pool5_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0490 : BasePool := (.node gPool3p5_pool5_part_0482
    gPool3p5_pool5_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0491 : BasePool := (.leaf ⟨((-959, -4838, 5510), (6170,
    -3535,
    -2030),
    (3962, 4334, 4495)), 2, 4, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0492 : BasePool := (.leaf ⟨((5423, -4114, 2890), (-3886,
    -6127, -1430), (3190,
    -470, -6655)), 2, 4, 14, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0493 : BasePool := (.node gPool3p5_pool5_part_0491
    gPool3p5_pool5_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0494 : BasePool := (.leaf ⟨((7295, -1210, 70), (-1142,
    -6719,
    2870), (-406,
    -2842, -6815)), 2, 4, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0495 : BasePool := (.leaf ⟨((5215, 4798, 2114), (370,
    -3311,
    6602), (5230, -4550,
    -2575)), 2, 5, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0496 : BasePool := (.node gPool3p5_pool5_part_0494
    gPool3p5_pool5_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0497 : BasePool := (.node gPool3p5_pool5_part_0493
    gPool3p5_pool5_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0498 : BasePool := (.leaf ⟨((4625, 4586, 3502), (5270,
    -5185,
    -170),
    (2350, 2602, -6511)), 2, 6, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0499 : BasePool := (.leaf ⟨((4495, -3746, -4522), (-2030,
    -6335, 3230),
    (-5510, -722, -4879)), 2, 6, 4, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0500 : BasePool := (.node gPool3p5_pool5_part_0498
    gPool3p5_pool5_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0501 : BasePool := (.leaf ⟨((7105, 1450, -1450), (-1270,
    7217,
    994),
    (1610, -706, 7183)), 2, 6, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0502 : BasePool := (.leaf ⟨((7055, -1462, 1666), (1190,
    -2191,
    -6962), (1870,
    6910, -1855)), 2, 6, 18, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0503 : BasePool := (.node gPool3p5_pool5_part_0501
    gPool3p5_pool5_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0504 : BasePool := (.node gPool3p5_pool5_part_0500
    gPool3p5_pool5_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0505 : BasePool := (.node gPool3p5_pool5_part_0497
    gPool3p5_pool5_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0506 : BasePool := (.node gPool3p5_pool5_part_0490
    gPool3p5_pool5_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0507 : BasePool := (.node gPool3p5_pool5_part_0475
    gPool3p5_pool5_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0508 : BasePool := (.node gPool3p5_pool5_part_0444
    gPool3p5_pool5_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0509 : BasePool := (.node gPool3p5_pool5_part_0381
    gPool3p5_pool5_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p5_pool5_part_0510 : BasePool := (.node gPool3p5_pool5_part_0254
    gPool3p5_pool5_part_0509)

/-- Generated certificate root. -/
noncomputable def pool5 : BasePool := gPool3p5_pool5_part_0510

theorem pool5_ok : poolValid 17 29 dirs17 dirs29 pool5 = true := by
  decide +kernel

end Sun273568.Quad.Geo3
