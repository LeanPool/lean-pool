/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable6

/-! # Quad Geo Pool6p40 -/

@[expose] public section

namespace Sun273568.Quad.Geo6
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool40` for the quad geo pool6p40 case. -/
noncomputable abbrev gPool6p40_pool40Part0000 : BasePool := (.leaf ⟨((3847, 3196, -6580), (3196,
    5953, 4760), (6580, -4760, 1535)), 2, 1, 19, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0001 : BasePool := (.leaf ⟨((7679, -2828, 1160), (-3020,
    -6535,
    4060), (-472, -4196, -7105)), 3, 1, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0002 : BasePool := (.node gPool6p40_pool40Part0000
    gPool6p40_pool40Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0003 : BasePool := (.leaf ⟨((-7127, 4064, 1000), (736,
    -727,
    8200), (4120, 7160, 265)), 3, 1, 1, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0004 : BasePool := (.leaf ⟨((-5369, 1508, 6100), (2140,
    -7105, 3640),
    (5908, 3944, 4225)), 3, 1, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0005 : BasePool := (.node gPool6p40_pool40Part0003
    gPool6p40_pool40Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0006 : BasePool := (.node gPool6p40_pool40Part0002
    gPool6p40_pool40Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0007 : BasePool := (.leaf ⟨((5063, -5516, 3500), (5684,
    1537,
    -5800), (3220, 5960, 4735)), 3, 1, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0008 : BasePool := (.leaf ⟨((-3167, -3760, -6644), (5440,
    3935,
    -4820), (5356, -6220, 967)), 3, 3, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0009 : BasePool := (.node gPool6p40_pool40Part0007
    gPool6p40_pool40Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0010 : BasePool := (.leaf ⟨((-1495, 6040, -5440), (104,
    5545,
    6128), (8128, 1040, -1079)), 3, 3, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0011 : BasePool := (.leaf ⟨((-1567, 7900, 1856), (8060,
    1735, -580),
    (-944, 1700, -8033)), 3, 3, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0012 : BasePool := (.node gPool6p40_pool40Part0010
    gPool6p40_pool40Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0013 : BasePool := (.node gPool6p40_pool40Part0009
    gPool6p40_pool40Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0014 : BasePool := (.node gPool6p40_pool40Part0006
    gPool6p40_pool40Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0015 : BasePool := (.leaf ⟨((2615, 3760, -6880),
    (6320, -5303, -496), (-4640, -5104, -4553)), 3, 6, 9, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0016 : BasePool := (.leaf ⟨((4105, -3256, -6392),
    (-440, -7465, 3520), (-7160, -1408, -3881)), 3, 6, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0017 : BasePool := (.node gPool6p40_pool40Part0015
    gPool6p40_pool40Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0018 : BasePool := (.leaf ⟨((3629, -4978,
    5510), (5890, -1805, -5510), (4522, 6346, 2755)), 1, 1, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0019 : BasePool := (.leaf ⟨((-6815, 2320, 4060),
    (-2960, 3415, -6920), (-3620, -7160, -1985)), 1, 0, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0020 : BasePool := (.node gPool6p40_pool40Part0018
    gPool6p40_pool40Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0021 : BasePool := (.node gPool6p40_pool40Part0017
    gPool6p40_pool40Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0022 : BasePool := (.leaf ⟨((-1341,
    5862, 5670), (-6138, -4509, 3210), (5370, -3690, 5085)), 0, 1, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0023 : BasePool := (.leaf ⟨((2925, -7650,
    1110), (-354, 1053, 8190), (-7722, -2946, 45)), 0, 1, 16, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0024 : BasePool := (.node gPool6p40_pool40Part0022
    gPool6p40_pool40Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0025 : BasePool := (.leaf ⟨((-45, -1110,
    -8190), (666, 8163, -1110), (8238, -666, 45)), 0, 1, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0026 : BasePool := (.leaf ⟨((915, -4410, 6930),
    (4410, -5619, -4158), (6930, 4158, 1731)), 0, 6, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0027 : BasePool := (.node gPool6p40_pool40Part0025
    gPool6p40_pool40Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0028 : BasePool := (.node gPool6p40_pool40Part0024
    gPool6p40_pool40Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0029 : BasePool := (.node gPool6p40_pool40Part0021
    gPool6p40_pool40Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0030 : BasePool := (.node gPool6p40_pool40Part0014
    gPool6p40_pool40Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0031 : BasePool := (.leaf ⟨((7175, 4100, 140), (3812,
    -6559,
    -3280), (-1516, 2912, -7585)), 1, 1, 6, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0032 : BasePool := (.leaf ⟨((5249, -232, 6380), (-2360,
    -7745, 1660), (5932, -2876, -4985)), 1, 4, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0033 : BasePool := (.node gPool6p40_pool40Part0031
    gPool6p40_pool40Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0034 : BasePool := (.leaf ⟨((-7127, 736, 4120), (-4064,
    727,
    -7160), (-1000, -8200, -265)), 1, 4, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0035 : BasePool := (.leaf ⟨((-1705, 3760, 7160), (7888,
    -841, 2320), (1784, 7312, -3415)), 3, 1, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0036 : BasePool := (.node gPool6p40_pool40Part0034
    gPool6p40_pool40Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0037 : BasePool := (.node gPool6p40_pool40Part0033
    gPool6p40_pool40Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0038 : BasePool := (.leaf ⟨((-319, 7192, -4060), (4840,
    3455, 5740), (6692, -2156, -4345)), 3, 4, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0039 : BasePool := (.leaf ⟨((-7519, 592, 3380), (-2720,
    3935, -6740), (-2092, -7244, -3385)), 3, 4, 16, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0040 : BasePool := (.node gPool6p40_pool40Part0038
    gPool6p40_pool40Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0041 : BasePool := (.leaf ⟨((1235, -190, -8170), (-7714,
    -2755, -1102), (-2698, 7790, -589)), 1, 2, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0042 : BasePool := (.leaf ⟨((-4345, -1540, -6860),
    (-6860,
    2695, 3740), (1540, 7660, -2695)), 2, 0, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0043 : BasePool := (.node gPool6p40_pool40Part0041
    gPool6p40_pool40Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0044 : BasePool := (.node gPool6p40_pool40Part0040
    gPool6p40_pool40Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0045 : BasePool := (.node gPool6p40_pool40Part0037
    gPool6p40_pool40Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0046 : BasePool := (.leaf ⟨((3625, -4640, 5800), (-4640,
    3625, 5800), (-5800, -5800,
    -1015)), 1, 0, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0047 : BasePool := (.leaf ⟨((-2465, -6380, -4640),
    (-7540,
    3335, -580), (2320, 4060,
    -6815)), 1, 0, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0048 : BasePool := (.node gPool6p40_pool40Part0046
    gPool6p40_pool40Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0049 : BasePool := (.leaf ⟨((3625, 4640, -5800), (4640,
    3625, 5800), (5800, -5800,
    -1015)), 4, 0, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0050 : BasePool := (.leaf ⟨((-2465, 6380, 4640), (7540,
    3335, -580), (-2320, 4060, -6815)),
    4, 0, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0051 : BasePool := (.node gPool6p40_pool40Part0049
    gPool6p40_pool40Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0052 : BasePool := (.node gPool6p40_pool40Part0048
    gPool6p40_pool40Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0053 : BasePool := (.leaf ⟨((5985, 0, 5700), (4560,
    -4959,
    -4788), (3420, 6612,
    -3591)), 0, 6, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0054 : BasePool := (.leaf ⟨((-1805, 5890, -5510), (-2090,
    -5795, -5510), (-7790, 190,
    2755)), 1, 0, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0055 : BasePool := (.node gPool6p40_pool40Part0053
    gPool6p40_pool40Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0056 : BasePool := (.leaf ⟨((7315, 1330, 3610), (-2090,
    7885, 1330), (-3230, -2090,
    7315)), 1, 0, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0057 : BasePool := (.leaf ⟨((3335, -6380, -4060), (4988,
    5191, -4060), (5684, -812, 5945)),
    3, 4, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0058 : BasePool := (.node gPool6p40_pool40Part0056
    gPool6p40_pool40Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0059 : BasePool := (.node gPool6p40_pool40Part0055
    gPool6p40_pool40Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0060 : BasePool := (.node gPool6p40_pool40Part0052
    gPool6p40_pool40Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0061 : BasePool := (.node gPool6p40_pool40Part0045
    gPool6p40_pool40Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0062 : BasePool := (.node gPool6p40_pool40Part0030
    gPool6p40_pool40Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0063 : BasePool := (.leaf ⟨((3335, 7076, 2668), (7540,
    -3335, -580), (580, 2668, -7801)), 2, 5, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0064 : BasePool := (.leaf ⟨((2465, -2320, 7540), (-2320,
    7337,
    3016), (-7540, -3016, 1537)), 2, 5, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0065 : BasePool := (.node gPool6p40_pool40Part0063
    gPool6p40_pool40Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0066 : BasePool := (.leaf ⟨((3335, -4060, -6380), (6380,
    -2233, 4756), (-4060, -6844, 2233)), 2, 5, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0067 : BasePool := (.leaf ⟨((-4553, 4640, 5104), (-4640,
    2465,
    -6380), (-5104, -6380, 1247)), 3, 3, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0068 : BasePool := (.node gPool6p40_pool40Part0066
    gPool6p40_pool40Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0069 : BasePool := (.node gPool6p40_pool40Part0065
    gPool6p40_pool40Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0070 : BasePool := (.leaf ⟨((1015, 1160, -8120),
    (3944, 7105, 1508), (7192, -4060, 319)), 3, 3, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0071 : BasePool := (.leaf ⟨((8033, -580, 1856), (-580,
    6815, 4640), (-1856, -4640, 6583)), 1, 3, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0072 : BasePool := (.node gPool6p40_pool40Part0070
    gPool6p40_pool40Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0073 : BasePool := (.leaf ⟨((2465, 2320, -7540), (2320,
    7337, 3016), (7540, -3016, 1537)), 3, 5, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0074 : BasePool := (.leaf ⟨((-3335, 6380, 4060), (-4060,
    2233,
    -6844), (-6380, -4756, 2233)), 3, 6, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0075 : BasePool := (.node gPool6p40_pool40Part0073
    gPool6p40_pool40Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0076 : BasePool := (.node gPool6p40_pool40Part0072
    gPool6p40_pool40Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0077 : BasePool := (.node gPool6p40_pool40Part0069
    gPool6p40_pool40Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0078 : BasePool := (.leaf ⟨((6061, 1102,
    5510), (-3230, 7315, 2090), (-4598, -3686, 5795)), 2, 4, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0079 : BasePool := (.leaf ⟨((-2755, -7714,
    -1102), (-190, 1235, -8170), (7790, -2698, -589)), 1, 5, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0080 : BasePool := (.node gPool6p40_pool40Part0078
    gPool6p40_pool40Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0081 : BasePool := (.leaf ⟨((1805, -1406,
    -7942), (-7790, 1805, -2090), (2090, 7942, -931)), 3, 6, 0, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0082 : BasePool := (.leaf ⟨((-1805, -6346,
    -4978), (-5510, -2755, 5510), (-5890, 4522, -3629)), 4, 5, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0083 : BasePool := (.node gPool6p40_pool40Part0081
    gPool6p40_pool40Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0084 : BasePool := (.node gPool6p40_pool40Part0080
    gPool6p40_pool40Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0085 : BasePool := (.leaf ⟨((-1805, 4978, 6346), (5890,
    -3629, 4522), (5510, 5510, -2755)), 1, 6, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0086 : BasePool := (.leaf ⟨((-4579, 4750, -4978), (6878,
    3325, -3154), (190, -5890, -5795)), 3, 3, 0, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0087 : BasePool := (.node gPool6p40_pool40Part0085
    gPool6p40_pool40Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0088 : BasePool := (.leaf ⟨((-3325, 4750, -5890), (-1102,
    6061, 5510), (7486, 3002, -1805)), 3, 4, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0089 : BasePool := (.leaf ⟨((-4579, -2470, 6422), (6422,
    1235, 5054), (-2470, 7790, 1235)), 1, 3, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0090 : BasePool := (.node gPool6p40_pool40Part0088
    gPool6p40_pool40Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0091 : BasePool := (.node gPool6p40_pool40Part0087
    gPool6p40_pool40Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0092 : BasePool := (.node gPool6p40_pool40Part0084
    gPool6p40_pool40Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0093 : BasePool := (.node gPool6p40_pool40Part0077
    gPool6p40_pool40Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0094 : BasePool := (.leaf ⟨((-2755, -190, 7790), (7714,
    -1235, 2698), (1102, 8170, 589)), 1,
    3, 0, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0095 : BasePool := (.leaf ⟨((1805, 8018, 874), (7790,
    -1501,
    -2318), (-2090, 1330, -7885)), 2, 5, 0,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0096 : BasePool := (.node gPool6p40_pool40Part0094
    gPool6p40_pool40Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0097 : BasePool := (.leaf ⟨((-2925, -7650, -1110), (6390,
    -1725, -4950), (4350, -2610, 6525)), 0, 0,
    20, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0098 : BasePool := (.leaf ⟨((435, 2610, -7830), (-7290,
    -3555, -1590), (-3870, 6990, 2115)), 0, 0, 5,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0099 : BasePool := (.node gPool6p40_pool40Part0097
    gPool6p40_pool40Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0100 : BasePool := (.node gPool6p40_pool40Part0096
    gPool6p40_pool40Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0101 : BasePool := (.leaf ⟨((-7155, -2190, -3510),
    (-3210,
    -1485, 7470), (-2610, 7830,
    435)), 0, 0, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0102 : BasePool := (.leaf ⟨((-5085, -5970, -2610),
    (-5370,
    5715, -2610), (3690, 90,
    -7395)), 0, 0, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0103 : BasePool := (.node gPool6p40_pool40Part0101
    gPool6p40_pool40Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0104 : BasePool := (.leaf ⟨((-6525, -4350, -2610), (4890,
    -6525, -1350), (-1350,
    -2610, 7725)), 0, 0, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0105 : BasePool := (.leaf ⟨((7725, -1350, 2610), (2610,
    6525, -4350), (-1350, 4890,
    6525)), 0, 0, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0106 : BasePool := (.node gPool6p40_pool40Part0104
    gPool6p40_pool40Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0107 : BasePool := (.node gPool6p40_pool40Part0103
    gPool6p40_pool40Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0108 : BasePool := (.node gPool6p40_pool40Part0100
    gPool6p40_pool40Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0109 : BasePool := (.leaf ⟨((-2925, 7650, 1110), (-6390,
    -1725,
    -4950), (-4350, -2610, 6525)), 0, 0, 17, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0110 : BasePool := (.leaf ⟨((4995, -4410, -4890), (-990,
    5565,
    -6030), (6510, 4230, 2835)), 0, 0, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0111 : BasePool := (.node gPool6p40_pool40Part0109
    gPool6p40_pool40Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0112 : BasePool := (.leaf ⟨((2345, -3640, 7040), (1160,
    -7105,
    -4060), (7840, 2140, -1505)), 1, 0, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0113 : BasePool := (.leaf ⟨((-3455, -6440, -3860), (7160,
    -4105,
    440), (-2260, -3160, 7295)), 1, 0, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0114 : BasePool := (.node gPool6p40_pool40Part0112
    gPool6p40_pool40Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0115 : BasePool := (.node gPool6p40_pool40Part0111
    gPool6p40_pool40Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0116 : BasePool := (.leaf ⟨((-2615, -80, 7840), (-3760,
    7265, -1180), (-6880, -3940, -2335)), 1, 0, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0117 : BasePool := (.leaf ⟨((2695, -3740, -6860), (-7660,
    -2695, -1540), (-1540, 6860, -4345)), 1, 0, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0118 : BasePool := (.node gPool6p40_pool40Part0116
    gPool6p40_pool40Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0119 : BasePool := (.leaf ⟨((6665, 2360, 4280), (680,
    -7615, 3140), (4840, -2180, -6335)), 1, 0, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0120 : BasePool := (.leaf ⟨((-6905, -860, -4460), (-4340,
    -1145, 6940), (-1340, 8140, 505)), 1, 0, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0121 : BasePool := (.node gPool6p40_pool40Part0119
    gPool6p40_pool40Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0122 : BasePool := (.node gPool6p40_pool40Part0118
    gPool6p40_pool40Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0123 : BasePool := (.node gPool6p40_pool40Part0115
    gPool6p40_pool40Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0124 : BasePool := (.node gPool6p40_pool40Part0108
    gPool6p40_pool40Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0125 : BasePool := (.node gPool6p40_pool40Part0093
    gPool6p40_pool40Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0126 : BasePool := (.node gPool6p40_pool40Part0062
    gPool6p40_pool40Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0127 : BasePool := (.leaf ⟨((-2135, 4720, -6440), (6160,
    5215, 1780), (5080, -4340, -4865)), 1, 0, 13,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0128 : BasePool := (.leaf ⟨((-1735, -580, 8060), (7340,
    3335, 1820), (-3380, 7540, -185)), 1, 0, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0129 : BasePool := (.node gPool6p40_pool40Part0127
    gPool6p40_pool40Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0130 : BasePool := (.leaf ⟨((3935, 1460, -7120), (-6220,
    4865, -2440), (3760, 6520, 3415)), 1, 0, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0131 : BasePool := (.leaf ⟨((5335, 5240, 3520), (-4280,
    -385, 7060), (4640, -6380, 2465)), 3, 0, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0132 : BasePool := (.node gPool6p40_pool40Part0130
    gPool6p40_pool40Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0133 : BasePool := (.node gPool6p40_pool40Part0129
    gPool6p40_pool40Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0134 : BasePool := (.leaf ⟨((7865, -20, 2540), (1540,
    -6535,
    -4820), (2020, 5060, -6215)), 3, 0, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0135 : BasePool := (.leaf ⟨((-3625, 5800, 4640), (1000,
    -4735, 6700), (7360, 3500, 1375)), 3, 0, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0136 : BasePool := (.node gPool6p40_pool40Part0134
    gPool6p40_pool40Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0137 : BasePool := (.leaf ⟨((6985, -2320, 3760), (-3760,
    -6815, 2780), (2320, -4060, -6815)), 3, 0, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0138 : BasePool := (.leaf ⟨((-3935, -5440, -4820), (2720,
    -6185, 4760), (-6740, 680, 4735)), 3, 0, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0139 : BasePool := (.node gPool6p40_pool40Part0137
    gPool6p40_pool40Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0140 : BasePool := (.node gPool6p40_pool40Part0136
    gPool6p40_pool40Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0141 : BasePool := (.node gPool6p40_pool40Part0133
    gPool6p40_pool40Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0142 : BasePool := (.leaf ⟨((6335, -3140, 4280), (-2180,
    -7615, -2360), (4840, 680, -6665)), 3, 0,
    11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0143 : BasePool := (.leaf ⟨((-1705, 6160, 5240), (3760,
    5345, -5060), (-7160, 1340, -3905)), 3, 0, 11,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0144 : BasePool := (.node gPool6p40_pool40Part0142
    gPool6p40_pool40Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0145 : BasePool := (.leaf ⟨((-7155, 162, -4134), (-2190,
    -7155, 3510), (-3510, 4134, 6237)), 0, 5,
    5, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0146 : BasePool := (.leaf ⟨((6525, -1914, 4698), (1350,
    -6723, -4614), (4890, 4410, -4995)), 0, 5, 9,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0147 : BasePool := (.node gPool6p40_pool40Part0145
    gPool6p40_pool40Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0148 : BasePool := (.node gPool6p40_pool40Part0144
    gPool6p40_pool40Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0149 : BasePool := (.leaf ⟨((435, 1278, 8154), (2610,
    7725,
    -1350), (-7830, 2646, 3)), 0, 5,
    13, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0150 : BasePool := (.leaf ⟨((5715, 3654, 4722), (5370,
    -6003, -1854), (2610, 4350, -6525)), 0, 5, 18,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0151 : BasePool := (.node gPool6p40_pool40Part0149
    gPool6p40_pool40Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0152 : BasePool := (.leaf ⟨((-435, -8082, -1674), (-2610,
    1725, -7650), (7830, 126, -2643)), 0, 6, 6,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0153 : BasePool := (.leaf ⟨((-4995, 4698, -4614), (4890,
    6525, 1350), (4410, -1914, -6723)), 0, 6, 16,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0154 : BasePool := (.node gPool6p40_pool40Part0152
    gPool6p40_pool40Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0155 : BasePool := (.node gPool6p40_pool40Part0151
    gPool6p40_pool40Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0156 : BasePool := (.node gPool6p40_pool40Part0148
    gPool6p40_pool40Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0157 : BasePool := (.node gPool6p40_pool40Part0141
    gPool6p40_pool40Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0158 : BasePool := (.leaf ⟨((-2835, 294, 7758), (-4230,
    6867, -1806), (-6510,
    -4590, -2205)), 0, 6, 17, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0159 : BasePool := (.leaf ⟨((-3265, 440, 7580), (3080,
    -7465, 1760), (6940, 3520,
    2785)), 1, 0, 2, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0160 : BasePool := (.node gPool6p40_pool40Part0158
    gPool6p40_pool40Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0161 : BasePool := (.leaf ⟨((-2815, 3020, 7160), (5260,
    -4865, 4120), (5720, 5960,
    -265)), 1, 0, 3, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0162 : BasePool := (.leaf ⟨((-7255, 3440, -1960), (3760,
    4705, -5660), (-1240, -5860,
    -5695)), 1, 0, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0163 : BasePool := (.node gPool6p40_pool40Part0161
    gPool6p40_pool40Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0164 : BasePool := (.node gPool6p40_pool40Part0160
    gPool6p40_pool40Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0165 : BasePool := (.leaf ⟨((-2335, -7840, -1180), (6880,
    -2615, 3760),
    (-3940, 80, 7265)), 1, 0, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0166 : BasePool := (.leaf ⟨((5215, -3860, -5120), (-6380,
    -2465, -4640), (640,
    6880, -4535)), 1, 0, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0167 : BasePool := (.node gPool6p40_pool40Part0165
    gPool6p40_pool40Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0168 : BasePool := (.leaf ⟨((185, 8060, 1820), (3380,
    -1735,
    7340), (7540,
    580, -3335)), 1, 0, 10, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0169 : BasePool := (.leaf ⟨((6215, 4820, 2540), (5060,
    -6535, 20), (2020, 1540,
    -7865)), 1, 0, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0170 : BasePool := (.node gPool6p40_pool40Part0168
    gPool6p40_pool40Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0171 : BasePool := (.node gPool6p40_pool40Part0167
    gPool6p40_pool40Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0172 : BasePool := (.node gPool6p40_pool40Part0164
    gPool6p40_pool40Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0173 : BasePool := (.leaf ⟨((-2335, 3140, 7280), (6980,
    -2785,
    3440), (3760, 7120, -1865)), 1, 0, 16, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0174 : BasePool := (.leaf ⟨((-2815, -1420, 7640), (7540,
    -2465,
    2320), (1880, 7760, 2135)), 1, 0, 19, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0175 : BasePool := (.node gPool6p40_pool40Part0173
    gPool6p40_pool40Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0176 : BasePool := (.leaf ⟨((1985, -4060, 6920), (-3620,
    -6815,
    -2960), (7160, -2320, -3415)), 1, 0, 20, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0177 : BasePool := (.leaf ⟨((-6535, -1540, -4820), (-20,
    -7865,
    2540), (-5060, 2020, 6215)), 2, 0, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0178 : BasePool := (.node gPool6p40_pool40Part0176
    gPool6p40_pool40Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0179 : BasePool := (.node gPool6p40_pool40Part0175
    gPool6p40_pool40Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0180 : BasePool := (.leaf ⟨((-385, 3080, 7660), (1960,
    -7415, 3080), (8020, 1960, -385)), 2, 0, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0181 : BasePool := (.leaf ⟨((3335, 6380, 4060), (-5860,
    4985,
    -3020), (-4780, -1660, 6535)), 2, 0, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0182 : BasePool := (.node gPool6p40_pool40Part0180
    gPool6p40_pool40Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0183 : BasePool := (.leaf ⟨((6815, 4640, 580), (-4480,
    6185, 3160), (1340, -2920, 7615)), 2, 0, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0184 : BasePool := (.leaf ⟨((4865, 1780, 6440), (-4340,
    -5215,
    4720), (5080, -6160, -2135)), 3, 0, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0185 : BasePool := (.node gPool6p40_pool40Part0183
    gPool6p40_pool40Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0186 : BasePool := (.node gPool6p40_pool40Part0182
    gPool6p40_pool40Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0187 : BasePool := (.node gPool6p40_pool40Part0179
    gPool6p40_pool40Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0188 : BasePool := (.node gPool6p40_pool40Part0172
    gPool6p40_pool40Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0189 : BasePool := (.node gPool6p40_pool40Part0157
    gPool6p40_pool40Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0190 : BasePool := (.leaf ⟨((-1985, -5860, -5480),
    (-7780,
    2785, -160), (1960, 5120, -6185)), 3, 0, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0191 : BasePool := (.leaf ⟨((4735, -3220, -5960), (-2540,
    -7585, 2080), (-6280, 640, -5335)), 3, 0, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0192 : BasePool := (.node gPool6p40_pool40Part0190
    gPool6p40_pool40Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0193 : BasePool := (.leaf ⟨((-3625, -7400, -640), (-5800,
    3265, -4900), (4640, -1700, -6625)), 3, 0, 16, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0194 : BasePool := (.leaf ⟨((2345, 7840, 1160), (7040,
    -1505, -4060), (-3640, 2140, -7105)), 3, 0, 19, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0195 : BasePool := (.node gPool6p40_pool40Part0193
    gPool6p40_pool40Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0196 : BasePool := (.node gPool6p40_pool40Part0192
    gPool6p40_pool40Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0197 : BasePool := (.leaf ⟨((6815, 4060, 2320), (-2780,
    6815, -3760), (-3760, 2320, 6985)), 4, 0,
    2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0198 : BasePool := (.leaf ⟨((65, 7420, 3640), (-8260,
    -65,
    280), (280, -3640, 7415)), 4, 0, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0199 : BasePool := (.node gPool6p40_pool40Part0197
    gPool6p40_pool40Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0200 : BasePool := (.leaf ⟨((-6535, -20, -5060), (-1540,
    -7865, 2020), (-4820, 2540, 6215)), 4, 0, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0201 : BasePool := (.leaf ⟨((-55, 3760, 7360), (8240,
    -545,
    340), (640, 7340, -3745)), 4, 0, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0202 : BasePool := (.node gPool6p40_pool40Part0200
    gPool6p40_pool40Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0203 : BasePool := (.node gPool6p40_pool40Part0199
    gPool6p40_pool40Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0204 : BasePool := (.node gPool6p40_pool40Part0196
    gPool6p40_pool40Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0205 : BasePool := (.leaf ⟨((-1985, 1400, -7900), (-7400,
    2825, 2360), (3100, 7640, 575)), 4, 0,
    13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0206 : BasePool := (.leaf ⟨((-6185, 680, -5440), (-4760,
    -4735, 4820), (-2720, 6740, 3935)), 4, 0, 14,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0207 : BasePool := (.node gPool6p40_pool40Part0205
    gPool6p40_pool40Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0208 : BasePool := (.leaf ⟨((4535, -4640, -5120), (-6880,
    -2465, -3860), (640, 6380, -5215)), 4, 0,
    20, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0209 : BasePool := (.leaf ⟨((-7735, -1040, -2720),
    (-2320,
    -2465, 7540), (-1760, 7820, 2015)), 4, 0, 20,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0210 : BasePool := (.node gPool6p40_pool40Part0208
    gPool6p40_pool40Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0211 : BasePool := (.node gPool6p40_pool40Part0207
    gPool6p40_pool40Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0212 : BasePool := (.leaf ⟨((-1827, 4350, 6786), (4014,
    6525, -3102), (-6990, 2610, -3555)),
    0, 3, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0213 : BasePool := (.leaf ⟨((-3507, -1530, 7326), (5274,
    5235, 3618), (-5310, 6210, -1245)), 0, 3,
    4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0214 : BasePool := (.node gPool6p40_pool40Part0212
    gPool6p40_pool40Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0215 : BasePool := (.leaf ⟨((3507, 5310, 5274), (7326,
    -1245, -3618), (-1530, 6210, -5235)), 0,
    3, 5, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0216 : BasePool := (.leaf ⟨((3123, 7650, 186), (-7314,
    2925,
    2502), (2250, -1110, 7875)), 0, 3, 7,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0217 : BasePool := (.node gPool6p40_pool40Part0215
    gPool6p40_pool40Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0218 : BasePool := (.node gPool6p40_pool40Part0214
    gPool6p40_pool40Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0219 : BasePool := (.node gPool6p40_pool40Part0211
    gPool6p40_pool40Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0220 : BasePool := (.node gPool6p40_pool40Part0204
    gPool6p40_pool40Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0221 : BasePool := (.leaf ⟨((-435, 3510, -7470), (4698,
    -6045, -3114),
    (-6786, -4410, -1677)), 0, 3, 13, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0222 : BasePool := (.leaf ⟨((-1245, 3690, -7290), (-522,
    -7395, -3654),
    (-8154, -90, 1347)), 0, 3, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0223 : BasePool := (.node gPool6p40_pool40Part0221
    gPool6p40_pool40Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0224 : BasePool := (.leaf ⟨((-1683, 6510, -4806), (-594,
    -4995,
    -6558), (-8070, -990, 1485)), 0, 3, 19, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0225 : BasePool := (.leaf ⟨((1341, -5370, -6138), (5670,
    5085,
    -3210), (5862, -3690, 4509)), 0, 3, 19, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0226 : BasePool := (.node gPool6p40_pool40Part0224
    gPool6p40_pool40Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0227 : BasePool := (.node gPool6p40_pool40Part0223
    gPool6p40_pool40Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0228 : BasePool := (.leaf ⟨((-3507, 4230, -6174),
    (2826, -5565, -5418), (-6930, -4410, 915)), 0, 3, 19, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0229 : BasePool := (.leaf ⟨((-2211, -5202, -6030),
    (-7902, 2211, 990), (990, 6030, -5565)), 0, 4, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0230 : BasePool := (.node gPool6p40_pool40Part0228
    gPool6p40_pool40Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0231 : BasePool := (.leaf ⟨((3069, 4158, -6450),
    (1758, 6381, 4950), (7470, -3210, 1485)), 0, 4, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0232 : BasePool := (.leaf ⟨((-3123, -5886, -4890),
    (-6990, 45, 4410), (-3114, 5802, -4995)), 0, 4, 3, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0233 : BasePool := (.node gPool6p40_pool40Part0231
    gPool6p40_pool40Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0234 : BasePool := (.node gPool6p40_pool40Part0230
    gPool6p40_pool40Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0235 : BasePool := (.node gPool6p40_pool40Part0227
    gPool6p40_pool40Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0236 : BasePool := (.leaf ⟨((2349, -6282, 4830), (-7482,
    -99, 3510), (-2610, -5370, -5715)), 0, 4, 7, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0237 : BasePool := (.leaf ⟨((3501, 2682, -6990), (-4182,
    7101, 630), (6210, 3270, 4365)), 0, 4, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0238 : BasePool := (.node gPool6p40_pool40Part0236
    gPool6p40_pool40Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0239 : BasePool := (.leaf ⟨((-2115, -7830, -1590),
    (-3270,
    2349, -7218), (7290, -1218, -3699)), 0, 5, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0240 : BasePool := (.leaf ⟨((-435, -2610, -7830), (-7470,
    3459, -738), (3510, 7038, -2541)), 0, 5, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0241 : BasePool := (.node gPool6p40_pool40Part0239
    gPool6p40_pool40Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0242 : BasePool := (.node gPool6p40_pool40Part0238
    gPool6p40_pool40Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0243 : BasePool := (.leaf ⟨((-2835, 6030, 4890), (2670,
    -4131, 6642), (7290, 3858, -531)), 0, 5, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0244 : BasePool := (.leaf ⟨((4365, 6342, 3006), (3690,
    -5085, 5370), (5970, -1494, -5517)), 0, 5, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0245 : BasePool := (.node gPool6p40_pool40Part0243
    gPool6p40_pool40Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0246 : BasePool := (.leaf ⟨((-1725, 6678, 4554), (-6390,
    1725, -4950), (-4950, -4554, 4803)), 0, 5, 13,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0247 : BasePool := (.leaf ⟨((-4995, 594, -6558), (-6510,
    -1683, 4806), (-990, 8070, 1485)), 0, 5, 17,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0248 : BasePool := (.node gPool6p40_pool40Part0246
    gPool6p40_pool40Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0249 : BasePool := (.node gPool6p40_pool40Part0245
    gPool6p40_pool40Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0250 : BasePool := (.node gPool6p40_pool40Part0242
    gPool6p40_pool40Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0251 : BasePool := (.node gPool6p40_pool40Part0235
    gPool6p40_pool40Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0252 : BasePool := (.node gPool6p40_pool40Part0220
    gPool6p40_pool40Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0253 : BasePool := (.node gPool6p40_pool40Part0189
    gPool6p40_pool40Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0254 : BasePool := (.node gPool6p40_pool40Part0126
    gPool6p40_pool40Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0255 : BasePool := (.leaf ⟨((-5085, -6510, -270),
    (-2610, 2349, -7482), (5970, -4518, -3501)), 0, 6, 1, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0256 : BasePool := (.leaf ⟨((5715, -3510, 4830),
    (-5370, -99, 6282), (-2610, -7482, -2349)), 0, 6, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0257 : BasePool := (.node gPool6p40_pool40Part0255
    gPool6p40_pool40Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0258 : BasePool := (.leaf ⟨((-2115, -7218,
    -3426), (6990, 45, -4410), (3870, -4026, 6093)), 0, 6, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0259 : BasePool := (.leaf ⟨((-5085, 2082, 6174),
    (-2610, 6525, -4350), (-5970, -4626, -3357)), 0, 6, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0260 : BasePool := (.node gPool6p40_pool40Part0258
    gPool6p40_pool40Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0261 : BasePool := (.node gPool6p40_pool40Part0257
    gPool6p40_pool40Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0262 : BasePool := (.leaf ⟨((2205,
    -3906, -6942), (6510, -3267, 3906), (-4590, -6510, 2205)), 0, 6, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0263 : BasePool := (.leaf ⟨((-2835,
    2670, 7290), (-6030, 4131, -3858), (-4890, -6642, 531)), 0, 6, 20, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0264 : BasePool := (.node gPool6p40_pool40Part0262
    gPool6p40_pool40Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0265 : BasePool := (.leaf ⟨((7265, 3200, 2300), (-3200,
    1975, 7360), (2300, -7360, 2975)), 1, 0, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0266 : BasePool := (.leaf ⟨((185,
    6740, 4780), (6020, -3385, 4540), (5660, 3380, -4985)), 2, 0, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0267 : BasePool := (.node gPool6p40_pool40Part0265
    gPool6p40_pool40Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0268 : BasePool := (.node gPool6p40_pool40Part0264
    gPool6p40_pool40Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0269 : BasePool := (.node gPool6p40_pool40Part0261
    gPool6p40_pool40Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0270 : BasePool := (.leaf ⟨((7735, 2320, 1760), (-1040,
    -2465, 7820), (2720, -7540, -2015)), 2, 0, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0271 : BasePool := (.leaf ⟨((-265, 5720, -5960), (7160,
    -2815, -3020), (-4120, -5260, -4865)), 2, 0, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0272 : BasePool := (.node gPool6p40_pool40Part0270
    gPool6p40_pool40Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0273 : BasePool := (.leaf ⟨((-7745, -2360, -1660),
    (-2440,
    7895, 160), (1540, 640, -8095)), 2, 0, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0274 : BasePool := (.leaf ⟨((-5825, -860, -5800), (5860,
    -575, -5800), (200, -8200, 1015)), 2, 0, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0275 : BasePool := (.node gPool6p40_pool40Part0273
    gPool6p40_pool40Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0276 : BasePool := (.node gPool6p40_pool40Part0272
    gPool6p40_pool40Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0277 : BasePool := (.leaf ⟨((265, -7160, -4120), (5720,
    -2815, 5260), (-5960, -3020, 4865)), 2, 0, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0278 : BasePool := (.leaf ⟨((-1985, 5860, 5480), (7780,
    2785, -160), (-1960, 5120, -6185)), 2, 0, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0279 : BasePool := (.node gPool6p40_pool40Part0277
    gPool6p40_pool40Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0280 : BasePool := (.leaf ⟨((-2015, -1760, 7820), (-2720,
    7735, 1040), (-7540, -2320, -2465)), 2, 0, 17,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0281 : BasePool := (.leaf ⟨((2345, -7840, -1160), (-7040,
    -1505, -4060), (3640, 2140, -7105)), 2, 0, 18,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0282 : BasePool := (.node gPool6p40_pool40Part0280
    gPool6p40_pool40Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0283 : BasePool := (.node gPool6p40_pool40Part0279
    gPool6p40_pool40Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0284 : BasePool := (.node gPool6p40_pool40Part0276
    gPool6p40_pool40Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0285 : BasePool := (.node gPool6p40_pool40Part0269
    gPool6p40_pool40Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0286 : BasePool := (.leaf ⟨((6185, 1960, 5120), (-5480,
    1985, 5860), (160,
    -7780, 2785)), 3, 0, 6, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0287 : BasePool := (.leaf ⟨((265, -1000, 8200), (-8200,
    -1025, 140), (1000, -8140,
    -1025)), 3, 0, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0288 : BasePool := (.node gPool6p40_pool40Part0286
    gPool6p40_pool40Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0289 : BasePool := (.leaf ⟨((2015, -4400, -6700), (-5200,
    -5975, 2360), (-6100,
    3640, -4225)), 3, 0, 18, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0290 : BasePool := (.leaf ⟨((-2015, 1760, -7820), (2720,
    7735, 1040), (7540, -2320,
    -2465)), 3, 0, 20, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0291 : BasePool := (.node gPool6p40_pool40Part0289
    gPool6p40_pool40Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0292 : BasePool := (.node gPool6p40_pool40Part0288
    gPool6p40_pool40Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0293 : BasePool := (.leaf ⟨((3455, -3860, -6440), (-2260,
    -7295, 3160),
    (-7160, 440, -4105)), 4, 0, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0294 : BasePool := (.leaf ⟨((-1735, -7340, -3380), (-580,
    -3335, 7540),
    (-8060, 1820, 185)), 4, 0, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0295 : BasePool := (.node gPool6p40_pool40Part0293
    gPool6p40_pool40Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0296 : BasePool := (.leaf ⟨((1015, 8120, 1160), (6440,
    -65,
    -5180),
    (-5080, 1540, -6335)), 4, 0, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0297 : BasePool := (.leaf ⟨((-7225, -3860, -1100), (3140,
    -4025, -6500),
    (2500, -6100, 4985)), 4, 0, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0298 : BasePool := (.node gPool6p40_pool40Part0296
    gPool6p40_pool40Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0299 : BasePool := (.node gPool6p40_pool40Part0295
    gPool6p40_pool40Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0300 : BasePool := (.node gPool6p40_pool40Part0292
    gPool6p40_pool40Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0301 : BasePool := (.leaf ⟨((-4865, 140, 6680),
    (6580, 1535, 4760), (-1160, 8120, -1015)), 4, 0, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0302 : BasePool := (.leaf ⟨((-2135, 7760, 1880),
    (-2320, -2465, 7540), (7640, 1420, 2815)), 4, 0, 20, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0303 : BasePool := (.node gPool6p40_pool40Part0301
    gPool6p40_pool40Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0304 : BasePool := (.leaf ⟨((-99, 3510, 7482),
    (5370, 5715, -2610), (-6282, 4830, -2349)), 0, 3, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0305 : BasePool := (.leaf ⟨((2349, 2610, -7482), (6510,
    -5085, 270), (-4518, -5970, -3501)), 0, 3, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0306 : BasePool := (.node gPool6p40_pool40Part0304
    gPool6p40_pool40Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0307 : BasePool := (.node gPool6p40_pool40Part0303
    gPool6p40_pool40Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0308 : BasePool := (.leaf ⟨((-4995, 1590,
    -6390), (-6282, -3555, 4026), (-1974, 7290, 3357)), 0, 3, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0309 : BasePool := (.leaf ⟨((-4221, 5310,
    -4722), (-6990, -2115, 3870), (1278, 5970, 5571)), 0, 3, 12, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0310 : BasePool := (.node gPool6p40_pool40Part0308
    gPool6p40_pool40Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0311 : BasePool := (.leaf ⟨((2157,
    -270, 7974), (-7074, -3885, 1782), (3690, -7290, -1245)), 0, 3, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0312 : BasePool := (.leaf ⟨((6867, 294,
    4590), (4230, 2835, -6510), (-1806, 7758, 2205)), 0, 4, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0313 : BasePool := (.node gPool6p40_pool40Part0311
    gPool6p40_pool40Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0314 : BasePool := (.node gPool6p40_pool40Part0310
    gPool6p40_pool40Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0315 : BasePool := (.node gPool6p40_pool40Part0307
    gPool6p40_pool40Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0316 : BasePool := (.node gPool6p40_pool40Part0300
    gPool6p40_pool40Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0317 : BasePool := (.node gPool6p40_pool40Part0285
    gPool6p40_pool40Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0318 : BasePool := (.leaf ⟨((-7395, 2610, -2610), (2286,
    7827, 1350), (2898, 486, -7725)), 0, 4,
    10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0319 : BasePool := (.leaf ⟨((-3027, 5886, -4950), (-270,
    5235, 6390), (7686, 2502, -1725)), 0, 4, 13,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0320 : BasePool := (.node gPool6p40_pool40Part0318
    gPool6p40_pool40Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0321 : BasePool := (.leaf ⟨((-6003, -5046, -2610),
    (-5670,
    5085, 3210), (-354, 4122, -7155)), 0, 4,
    14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0322 : BasePool := (.leaf ⟨((-1053, -2946, 7650), (8190,
    -45, 1110), (-354, 7722, 2925)), 0, 4, 17,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0323 : BasePool := (.node gPool6p40_pool40Part0321
    gPool6p40_pool40Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0324 : BasePool := (.node gPool6p40_pool40Part0320
    gPool6p40_pool40Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0325 : BasePool := (.leaf ⟨((915, 630, 8190), (630, 8211,
    -702), (-8190, 702, 861)), 0, 5,
    1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0326 : BasePool := (.leaf ⟨((-5235, -3618, -5274),
    (-6210,
    1245, 5310), (-1530, 7326, -3507)), 0, 5, 11,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0327 : BasePool := (.node gPool6p40_pool40Part0325
    gPool6p40_pool40Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0328 : BasePool := (.leaf ⟨((2835, -4230, 6510), (7530,
    -189, -3402), (1890, 7098, 3789)), 0, 5, 11,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0329 : BasePool := (.leaf ⟨((6045, 5634, 162), (5310,
    -5613,
    -2934), (-1890, 2250, -7725)), 0, 5, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0330 : BasePool := (.node gPool6p40_pool40Part0328
    gPool6p40_pool40Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0331 : BasePool := (.node gPool6p40_pool40Part0327
    gPool6p40_pool40Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0332 : BasePool := (.node gPool6p40_pool40Part0324
    gPool6p40_pool40Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0333 : BasePool := (.leaf ⟨((-2835, -6030, -4890),
    (-2670,
    -4131, 6642), (-7290, 3858,
    -531)), 0, 5, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0334 : BasePool := (.leaf ⟨((7155, -1002, 4014), (3510,
    5715, -4830), (-2190, 5886,
    5373)), 0, 5, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0335 : BasePool := (.node gPool6p40_pool40Part0333
    gPool6p40_pool40Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0336 : BasePool := (.leaf ⟨((-7725, -2646, -1278),
    (-1350,
    3, 8154), (-2610, 7830,
    -435)), 0, 5, 12, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0337 : BasePool := (.leaf ⟨((1485, 990, 8070), (-6450,
    -4851, 1782), (4950, -6618, -99)),
    0, 5, 20, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0338 : BasePool := (.node gPool6p40_pool40Part0336
    gPool6p40_pool40Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0339 : BasePool := (.node gPool6p40_pool40Part0335
    gPool6p40_pool40Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0340 : BasePool := (.leaf ⟨((-4995, -594, 6558), (6510,
    -1683, 4806), (990, 8070,
    1485)), 0, 5, 20, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0341 : BasePool := (.leaf ⟨((2115, -1098, -7914), (-1590,
    7965, -1530), (7830, 1914,
    1827)), 0, 5, 20, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0342 : BasePool := (.node gPool6p40_pool40Part0340
    gPool6p40_pool40Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0343 : BasePool := (.leaf ⟨((-3555, 4026, 6282), (-7290,
    -3357, -1974), (1590,
    -6390, 4995)), 0, 6, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0344 : BasePool := (.leaf ⟨((2925, -2502, -7314), (-1110,
    -7875, 2250), (-7650, 186,
    -3123)), 0, 6, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0345 : BasePool := (.node gPool6p40_pool40Part0343
    gPool6p40_pool40Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0346 : BasePool := (.node gPool6p40_pool40Part0342
    gPool6p40_pool40Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0347 : BasePool := (.node gPool6p40_pool40Part0339
    gPool6p40_pool40Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0348 : BasePool := (.node gPool6p40_pool40Part0332
    gPool6p40_pool40Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0349 : BasePool := (.leaf ⟨((-1485, 4950, 6450), (3210,
    6381, -4158), (-7470, 1758, -3069)), 0, 6, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0350 : BasePool := (.leaf ⟨((-1725, -7686, -2502), (4950,
    -3027, 5886), (-6390, -270, 5235)), 0, 6, 20, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0351 : BasePool := (.node gPool6p40_pool40Part0349
    gPool6p40_pool40Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0352 : BasePool := (.leaf ⟨((1145, 860, 8140), (-4340,
    -6905, 1340), (6940, -4460, -505)), 2, 0, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0353 : BasePool := (.leaf ⟨((-4985, -1100, 6500), (2500,
    7225,
    3140), (-6100, 3860, -4025)), 2, 0, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0354 : BasePool := (.node gPool6p40_pool40Part0352
    gPool6p40_pool40Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0355 : BasePool := (.node gPool6p40_pool40Part0351
    gPool6p40_pool40Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0356 : BasePool := (.leaf ⟨((2785, -6320, -4540),
    (7760, 2615, 1120), (580, -4640, 6815)), 2, 0, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0357 : BasePool := (.leaf ⟨((265, 1000, -8200), (8200,
    -1025, 140), (-1000, -8140, -1025)), 2, 0, 20, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0358 : BasePool := (.node gPool6p40_pool40Part0356
    gPool6p40_pool40Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0359 : BasePool := (.leaf ⟨((2785, 6320, 4540),
    (-7760, 2615, 1120), (-580, -4640, 6815)), 3, 0, 14, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0360 : BasePool := (.leaf ⟨((-4025, 3140, 6500),
    (-3860, -7225, 1100), (6100, -2500, 4985)), 4, 0, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0361 : BasePool := (.node gPool6p40_pool40Part0359
    gPool6p40_pool40Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0362 : BasePool := (.node gPool6p40_pool40Part0358
    gPool6p40_pool40Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0363 : BasePool := (.node gPool6p40_pool40Part0355
    gPool6p40_pool40Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0364 : BasePool := (.leaf ⟨((-435, -2610, 7830), (-8082,
    1725, 126), (-1674, -7650, -2643)), 0, 3, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0365 : BasePool := (.leaf ⟨((5517, 5970, 1494), (-3006,
    4365, -6342), (-5370, 3690, 5085)), 0, 3, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0366 : BasePool := (.node gPool6p40_pool40Part0364
    gPool6p40_pool40Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0367 : BasePool := (.leaf ⟨((-867, 7650, 3006), (7794,
    1725,
    -2142), (-2610, 2610, -7395)), 0, 3, 8, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0368 : BasePool := (.leaf ⟨((-1347, -7290, -3654), (8154,
    -1245, -522), (-90, -3690, 7395)), 0, 3, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0369 : BasePool := (.node gPool6p40_pool40Part0367
    gPool6p40_pool40Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0370 : BasePool := (.node gPool6p40_pool40Part0366
    gPool6p40_pool40Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0371 : BasePool := (.leaf ⟨((45, 1110, 8190), (-7722,
    2925,
    -354), (-2946, -7650, 1053)), 0, 3, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0372 : BasePool := (.leaf ⟨((99, 4950, 6618), (-8070,
    1485,
    -990), (-1782, -6450, 4851)), 0, 3, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0373 : BasePool := (.node gPool6p40_pool40Part0371
    gPool6p40_pool40Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0374 : BasePool := (.leaf ⟨((333, 2730, -7794), (5706,
    -5715, -1758), (-5970, -5310, -2115)), 0, 3, 20, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0375 : BasePool := (.leaf ⟨((1827, -6786, -4350), (6990,
    3555, -2610), (4014, -3102, 6525)), 0, 4, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0376 : BasePool := (.node gPool6p40_pool40Part0374
    gPool6p40_pool40Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0377 : BasePool := (.node gPool6p40_pool40Part0373
    gPool6p40_pool40Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0378 : BasePool := (.node gPool6p40_pool40Part0370
    gPool6p40_pool40Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0379 : BasePool := (.node gPool6p40_pool40Part0363
    gPool6p40_pool40Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0380 : BasePool := (.node gPool6p40_pool40Part0348
    gPool6p40_pool40Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0381 : BasePool := (.node gPool6p40_pool40Part0317
    gPool6p40_pool40Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0382 : BasePool := (.leaf ⟨((2349, 1218, 7830), (3618,
    7101,
    -2190),
    (-7050, 4050, 1485)), 0, 4, 12, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0383 : BasePool := (.leaf ⟨((-4563, -6066, -3270), (2190,
    -4995, 6210),
    (-6534, 2562, 4365)), 0, 4, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0384 : BasePool := (.node gPool6p40_pool40Part0382
    gPool6p40_pool40Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0385 : BasePool := (.leaf ⟨((-4995, 1974, 6282), (-6390,
    -3357,
    -4026), (1590, -7290, 3555)), 0, 5, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0386 : BasePool := (.leaf ⟨((-6435, 2730, -4410), (-4410,
    819, 6942),
    (2730, 7758, 819)), 0, 5, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0387 : BasePool := (.node gPool6p40_pool40Part0385
    gPool6p40_pool40Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0388 : BasePool := (.node gPool6p40_pool40Part0384
    gPool6p40_pool40Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0389 : BasePool := (.leaf ⟨((4345, 4060, 5740), (-196,
    6815,
    -4672), (-7028, 2320, 3679)), 1, 3, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0390 : BasePool := (.leaf ⟨((-97, -1660, 8096), (-6500,
    -4985, -1100),
    (5104, -6380, -1247)), 1, 3, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0391 : BasePool := (.node gPool6p40_pool40Part0389
    gPool6p40_pool40Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0392 : BasePool := (.leaf ⟨((-3455, 2260, -7160), (-2836,
    6905,
    3548), (6952, 3940, -2111)), 1, 3, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0393 : BasePool := (.leaf ⟨((-2551, -3640, 6968), (6968,
    2345, 3776),
    (-3640, 7040, 2345)), 1, 3, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0394 : BasePool := (.node gPool6p40_pool40Part0392
    gPool6p40_pool40Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0395 : BasePool := (.node gPool6p40_pool40Part0391
    gPool6p40_pool40Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0396 : BasePool := (.node gPool6p40_pool40Part0388
    gPool6p40_pool40Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0397 : BasePool := (.leaf ⟨((-1975, -640, 8000),
    (6016, 5335, 1912), (-5312, 6280, -809)), 1, 3, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0398 : BasePool := (.leaf ⟨((-1351, -2140, 7868), (8068,
    -1505, 976), (1180, 7840, 2335)), 1, 3, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0399 : BasePool := (.node gPool6p40_pool40Part0397
    gPool6p40_pool40Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0400 : BasePool := (.leaf ⟨((-4039, -3220, 6452), (6548,
    -4735, 1736), (3020, 5960, 4865)), 1, 3, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0401 : BasePool := (.leaf ⟨((1985, 7160, 3620), (-904,
    3905,
    -7228), (-7972, 1340, 1721)), 1, 3, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0402 : BasePool := (.node gPool6p40_pool40Part0400
    gPool6p40_pool40Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0403 : BasePool := (.node gPool6p40_pool40Part0399
    gPool6p40_pool40Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0404 : BasePool := (.leaf ⟨((2465, 4640, 6380),
    (-7216, -1375, 3788), (3188, -6700, 3641)), 1, 3, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0405 : BasePool := (.leaf ⟨((-1505, 2140, 7840),
    (-3196, 7175, -2572), (-7472, -3500, -479)), 1, 3, 12, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0406 : BasePool := (.node gPool6p40_pool40Part0404
    gPool6p40_pool40Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0407 : BasePool := (.leaf ⟨((-7255, -1240,
    -3760), (1576, -8105, -368), (-3632, -1040, 7351)), 1, 3, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0408 : BasePool := (.leaf ⟨((-5191, 500,
    -6412), (-812, -8225, 16), (-6380, 640, 5215)), 1, 3, 18, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0409 : BasePool := (.node gPool6p40_pool40Part0407
    gPool6p40_pool40Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0410 : BasePool := (.node gPool6p40_pool40Part0406
    gPool6p40_pool40Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0411 : BasePool := (.node gPool6p40_pool40Part0403
    gPool6p40_pool40Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0412 : BasePool := (.node gPool6p40_pool40Part0396
    gPool6p40_pool40Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0413 : BasePool := (.leaf ⟨((967, 7540, 3244), (-3860,
    -2465, 6880), (7244, -2320, 3233)), 1, 3, 19, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0414 : BasePool := (.leaf ⟨((-4127, -764, 7120), (-6236,
    4423, -3140), (-3520, -6940, -2785)), 1, 4, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0415 : BasePool := (.node gPool6p40_pool40Part0413
    gPool6p40_pool40Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0416 : BasePool := (.leaf ⟨((-2111, 4648, -6500), (4280,
    6335, 3140), (6748, -2564, -4025)), 1, 4, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0417 : BasePool := (.leaf ⟨((2681, -5308, -5740), (2180,
    6335, -4840), (7508, 56, 3455)), 1, 4, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0418 : BasePool := (.node gPool6p40_pool40Part0416
    gPool6p40_pool40Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0419 : BasePool := (.node gPool6p40_pool40Part0415
    gPool6p40_pool40Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0420 : BasePool := (.leaf ⟨((4553, -5104, 4640), (-6896,
    -3497, 2920), (160, -5480, -6185)), 1, 4, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0421 : BasePool := (.leaf ⟨((1705, -5240, 6160), (-1288,
    -6391, -5080), (7984, 88, -2135)), 1, 4, 9, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0422 : BasePool := (.node gPool6p40_pool40Part0420
    gPool6p40_pool40Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0423 : BasePool := (.leaf ⟨((5945, -4060, -4060), (4508,
    -319, 6920), (-3556, -7192, 1985)), 1, 4, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0424 : BasePool := (.leaf ⟨((833, -3544, -7420), (6856,
    4417, -1340), (4540, -6020, 3385)), 1, 4, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0425 : BasePool := (.node gPool6p40_pool40Part0423
    gPool6p40_pool40Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0426 : BasePool := (.node gPool6p40_pool40Part0422
    gPool6p40_pool40Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0427 : BasePool := (.node gPool6p40_pool40Part0419
    gPool6p40_pool40Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0428 : BasePool := (.leaf ⟨((-3655, -7060, -2260),
    (-7148,
    2689, 3160), (-1964, 3352, -7295)), 1,
    4, 13, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0429 : BasePool := (.leaf ⟨((-5191, -6412, 500), (-6380,
    5215, 640), (-812, 16, -8225)), 1, 4, 13,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0430 : BasePool := (.node gPool6p40_pool40Part0428
    gPool6p40_pool40Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0431 : BasePool := (.leaf ⟨((3905, 5060, 5240), (6532,
    199,
    -5060), (-3224, 6532, -3905)), 1, 4, 16,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0432 : BasePool := (.leaf ⟨((1415, 6380, 5060), (-2068,
    5249, -6040), (-7876, -232, 2495)), 1, 4, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0433 : BasePool := (.node gPool6p40_pool40Part0431
    gPool6p40_pool40Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0434 : BasePool := (.node gPool6p40_pool40Part0430
    gPool6p40_pool40Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0435 : BasePool := (.leaf ⟨((-5887, 116, -5800), (4916,
    4487, -4900), (3080, -6940, -3265)), 1, 4,
    20, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0436 : BasePool := (.leaf ⟨((7295, 3704, 1172), (440,
    -3265,
    7580), (3860, -6628, -3079)), 1, 5, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0437 : BasePool := (.node gPool6p40_pool40Part0435
    gPool6p40_pool40Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0438 : BasePool := (.leaf ⟨((4735, 6712, 916), (680, 641,
    -8212), (-6740, 4780, -185)), 1, 5, 5, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0439 : BasePool := (.leaf ⟨((265, 8152, 1336), (-4120,
    1289,
    -7048), (-7160, -440, 4105)), 1, 5, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0440 : BasePool := (.node gPool6p40_pool40Part0438
    gPool6p40_pool40Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0441 : BasePool := (.node gPool6p40_pool40Part0437
    gPool6p40_pool40Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0442 : BasePool := (.node gPool6p40_pool40Part0434
    gPool6p40_pool40Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0443 : BasePool := (.node gPool6p40_pool40Part0427
    gPool6p40_pool40Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0444 : BasePool := (.node gPool6p40_pool40Part0412
    gPool6p40_pool40Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0445 : BasePool := (.leaf ⟨((-7735, 800, -2800), (2720,
    4823, -6136), (1040,
    -6664, -4777)), 1, 5, 7, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0446 : BasePool := (.leaf ⟨((-4735, -6700, -1000),
    (-6740,
    4537, 1516), (-680,
    1684, -8063)), 1, 5, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0447 : BasePool := (.node gPool6p40_pool40Part0445
    gPool6p40_pool40Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0448 : BasePool := (.leaf ⟨((-3335, 2668, -7076), (4780,
    -5249, -4232),
    (-5860, -5800, 575)), 1, 5, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0449 : BasePool := (.leaf ⟨((385, -2132, -7976), (8020,
    -1799, 868), (-1960,
    -7780, 1985)), 1, 5, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0450 : BasePool := (.node gPool6p40_pool40Part0448
    gPool6p40_pool40Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0451 : BasePool := (.node gPool6p40_pool40Part0447
    gPool6p40_pool40Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0452 : BasePool := (.leaf ⟨((-1375, -7636, -2848), (8140,
    -1145,
    -860), (400, -2948, 7711)), 1, 5, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0453 : BasePool := (.leaf ⟨((-6815, 3364, -3248), (-1340,
    -6905,
    -4340), (-4480, -3052, 6239)), 1, 5, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0454 : BasePool := (.node gPool6p40_pool40Part0452
    gPool6p40_pool40Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0455 : BasePool := (.leaf ⟨((-1495, 104, -8128), (6040,
    5545, -1040), (5440, -6128, -1079)), 1, 5, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0456 : BasePool := (.leaf ⟨((-1015, 8120, 1160), (-8200,
    -1033, 56), (200, -1144, 8183)), 1, 5, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0457 : BasePool := (.node gPool6p40_pool40Part0455
    gPool6p40_pool40Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0458 : BasePool := (.node gPool6p40_pool40Part0454
    gPool6p40_pool40Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0459 : BasePool := (.node gPool6p40_pool40Part0451
    gPool6p40_pool40Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0460 : BasePool := (.leaf ⟨((4985, -4780,
    -4540), (-6100, -5503, -904), (-2500, 3896, -6847)), 1, 5, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0461 : BasePool := (.leaf ⟨((1985, 1400,
    -7900), (-1960, -7807, -1876), (-7780, 2324, -1543)), 1, 5, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0462 : BasePool := (.node gPool6p40_pool40Part0460
    gPool6p40_pool40Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0463 : BasePool := (.leaf ⟨((-265,
    -3256, 7592), (-5960, 5335, 2080), (-5720, -5408, -2519)), 1, 5, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0464 : BasePool := (.leaf ⟨((5825,
    2792, 5156), (200, 7169, -4108), (-5860, 3020, 4985)), 1, 5, 16, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0465 : BasePool := (.node gPool6p40_pool40Part0463
    gPool6p40_pool40Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0466 : BasePool := (.node gPool6p40_pool40Part0462
    gPool6p40_pool40Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0467 : BasePool := (.leaf ⟨((5975, -1336, 5552), (2360,
    7895, -640), (-5200, 2048, 6089)), 1, 5, 16, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0468 : BasePool := (.leaf ⟨((6535, 1660, 4780), (-5060,
    2113, 6184), (20, -7816, 2687)), 1, 5, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0469 : BasePool := (.node gPool6p40_pool40Part0467
    gPool6p40_pool40Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0470 : BasePool := (.leaf ⟨((7745, -892, 2744), (1540,
    -5369, -6092), (2440, 6220, -4865)), 1, 5, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0471 : BasePool := (.leaf ⟨((-185, 2524, -7868), (5660,
    -5695, -1960), (-6020, -5432, -1601)), 1, 5, 20, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0472 : BasePool := (.node gPool6p40_pool40Part0470
    gPool6p40_pool40Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0473 : BasePool := (.node gPool6p40_pool40Part0469
    gPool6p40_pool40Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0474 : BasePool := (.node gPool6p40_pool40Part0466
    gPool6p40_pool40Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0475 : BasePool := (.node gPool6p40_pool40Part0459
    gPool6p40_pool40Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0476 : BasePool := (.leaf ⟨((3935, -3760, -6220), (5440,
    -3167, 5356), (-4820, -6644, 967)),
    1, 6, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0477 : BasePool := (.leaf ⟨((-3415, -7120, -2440),
    (-2960,
    -1193, 7624), (-6920, 4024, -2057)), 1,
    6, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0478 : BasePool := (.node gPool6p40_pool40Part0476
    gPool6p40_pool40Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0479 : BasePool := (.leaf ⟨((-575, 7972, 2104), (-7900,
    71,
    -2428), (-2360, -2180, 7615)), 1,
    6, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0480 : BasePool := (.leaf ⟨((2465, 7820, 1040), (-6380,
    2617, -4556), (-4640, 556, 6817)), 1, 6, 3,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0481 : BasePool := (.node gPool6p40_pool40Part0479
    gPool6p40_pool40Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0482 : BasePool := (.node gPool6p40_pool40Part0478
    gPool6p40_pool40Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0483 : BasePool := (.leaf ⟨((-185, 916, 8212), (-6740,
    4735,
    -680), (-4780, -6712, 641)), 1,
    6, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0484 : BasePool := (.leaf ⟨((-2615, 2272, 7504), (-1120,
    7721, -2728), (-7760, -1880, -2135)), 1, 6,
    13, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0485 : BasePool := (.node gPool6p40_pool40Part0483
    gPool6p40_pool40Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0486 : BasePool := (.leaf ⟨((-3335, 5620, -5060), (-7540,
    -2047, 2696), (580, 5704, 5953)), 1,
    6, 14, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0487 : BasePool := (.leaf ⟨((7615, -1340, 2920), (-2180,
    -7673, 2164), (2360, -2764, -7423)), 1, 6,
    16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0488 : BasePool := (.node gPool6p40_pool40Part0486
    gPool6p40_pool40Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0489 : BasePool := (.node gPool6p40_pool40Part0485
    gPool6p40_pool40Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0490 : BasePool := (.node gPool6p40_pool40Part0482
    gPool6p40_pool40Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0491 : BasePool := (.leaf ⟨((4985, -2500, -6100), (4540,
    6847, 904), (4780,
    -3896, 5503)), 1, 6, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0492 : BasePool := (.leaf ⟨((2015, 7664, 2348), (1760,
    -2785, 7580), (7820, -1348,
    -2311)), 1, 6, 20, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0493 : BasePool := (.node gPool6p40_pool40Part0491
    gPool6p40_pool40Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0494 : BasePool := (.leaf ⟨((-2551, 6968, 3640), (-3640,
    2345, -7040), (-6968,
    -3776, 2345)), 2, 4, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0495 : BasePool := (.leaf ⟨((4105, -6440, -3160), (4648,
    5161, -4480), (5464, 448,
    6185)), 2, 4, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0496 : BasePool := (.node gPool6p40_pool40Part0494
    gPool6p40_pool40Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0497 : BasePool := (.node gPool6p40_pool40Part0493
    gPool6p40_pool40Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0498 : BasePool := (.leaf ⟨((-1345, 8060, 1240), (5828,
    71,
    5860), (5704,
    1828, -5695)), 2, 4, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0499 : BasePool := (.leaf ⟨((-2815, 5720, 5260), (-6712,
    -4609, 1420), (3916, -3788,
    6215)), 2, 4, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0500 : BasePool := (.node gPool6p40_pool40Part0498
    gPool6p40_pool40Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0501 : BasePool := (.leaf ⟨((385, -4280, -7060), (8248,
    511,
    140), (364, -7052,
    4295)), 2, 4, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0502 : BasePool := (.leaf ⟨((2785, 7120, 3140), (7648,
    -1889, -2500), (-1436, 3748,
    -7225)), 2, 4, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0503 : BasePool := (.node gPool6p40_pool40Part0501
    gPool6p40_pool40Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0504 : BasePool := (.node gPool6p40_pool40Part0500
    gPool6p40_pool40Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0505 : BasePool := (.node gPool6p40_pool40Part0497
    gPool6p40_pool40Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0506 : BasePool := (.node gPool6p40_pool40Part0490
    gPool6p40_pool40Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0507 : BasePool := (.node gPool6p40_pool40Part0475
    gPool6p40_pool40Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0508 : BasePool := (.node gPool6p40_pool40Part0444
    gPool6p40_pool40Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0509 : BasePool := (.node gPool6p40_pool40Part0381
    gPool6p40_pool40Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p40_pool40Part0510 : BasePool := (.node gPool6p40_pool40Part0254
    gPool6p40_pool40Part0509)

/-- Generated certificate root. -/
noncomputable def pool40 : BasePool := gPool6p40_pool40Part0510

theorem pool40_ok : poolValid 19 29 dirs19 dirs29 pool40 = true := by
  decide +kernel

end Sun273568.Quad.Geo6
