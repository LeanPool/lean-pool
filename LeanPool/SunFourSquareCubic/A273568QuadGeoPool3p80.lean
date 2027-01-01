/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable3

/-! # Quad Geo Pool3p80 -/

@[expose] public section

namespace Sun273568.Quad.Geo3
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool80` for the quad geo pool3p80 case. -/
noncomputable abbrev gPool3p80_pool80_part_0000 : BasePool := (.leaf ⟨((-2095, 2570, -6610), (-694,
    6785, 2858), (7058, 1430, -1681)), 1, 2, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0001 : BasePool := (.leaf ⟨((-6145, 3470, 2210), (-4114,
    -5185,
    -3298), (2, -3970, 6239)), 1, 3, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0002 : BasePool := (.node gPool3p80_pool80_part_0000
    gPool3p80_pool80_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0003 : BasePool := (.leaf ⟨((2465, -5626, 4118), (170,
    4415,
    5930), (-6970, -1882, 1601)), 1, 6, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0004 : BasePool := (.leaf ⟨((5375, -4270, -2750), (4894,
    5425,
    1142), (1358, -2650, 6769)), 2, 2, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0005 : BasePool := (.node gPool3p80_pool80_part_0003
    gPool3p80_pool80_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0006 : BasePool := (.node gPool3p80_pool80_part_0002
    gPool3p80_pool80_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0007 : BasePool := (.leaf ⟨((-6545, -470, -3410),
    (3434, -385, -6538), (238, -7370, 559)), 1, 2, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0008 : BasePool := (.leaf ⟨((2735, 3470, 5930), (478,
    6271, -3890), (-6854, 1822, 2095)), 1, 4, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0009 : BasePool := (.node gPool3p80_pool80_part_0007
    gPool3p80_pool80_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0010 : BasePool := (.leaf ⟨((-2737, -5410, -4234),
    (5950, -4145, 1450), (-3434, -2870, 5887)), 1, 3, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0011 : BasePool := (.leaf ⟨((-5089, -5198, -1330),
    (5230, -5215, 370), (-1198, -686, 7265)), 3, 4, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0012 : BasePool := (.node gPool3p80_pool80_part_0010
    gPool3p80_pool80_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0013 : BasePool := (.node gPool3p80_pool80_part_0009
    gPool3p80_pool80_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0014 : BasePool := (.node gPool3p80_pool80_part_0006
    gPool3p80_pool80_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0015 : BasePool := (.leaf ⟨((5713,
    -4130, -2234), (-2030, -5345, 4690), (-4234, -3010, -5263)), 1, 3, 11, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0016 : BasePool := (.leaf ⟨((-1105,
    7190, -1330), (-4522, -1729, -5590), (-5746, -22, 4655)), 1, 4, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0017 : BasePool := (.node gPool3p80_pool80_part_0015
    gPool3p80_pool80_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0018 : BasePool := (.leaf ⟨((2927, -5714, -3670), (-4814,
    1073, -5510), (4790, 4570, -3295)), 3, 1, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0019 : BasePool := (.leaf ⟨((3631, -5042, -4010), (-50,
    -4625, 5770), (-6442, -2806, -2305)), 1, 1, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0020 : BasePool := (.node gPool3p80_pool80_part_0018
    gPool3p80_pool80_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0021 : BasePool := (.node gPool3p80_pool80_part_0017
    gPool3p80_pool80_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0022 : BasePool := (.leaf ⟨((4145, 4730, -3890), (6074,
    -3775, 1882), (-782, -4250, -6001)), 2, 2, 10,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0023 : BasePool := (.leaf ⟨((-2735, -782, -6826), (-3730,
    -6001, 2182), (-5770, 4250, 1825)), 2, 5, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0024 : BasePool := (.node gPool3p80_pool80_part_0022
    gPool3p80_pool80_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0025 : BasePool := (.leaf ⟨((6433, 3410, 1294), (-3230,
    6545, -1190), (-1694, 470, 7183)), 3, 2, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0026 : BasePool := (.leaf ⟨((-4145, -274, -6118), (-4270,
    5425, 2650), (4390, 5018, -3199)), 4, 6, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0027 : BasePool := (.node gPool3p80_pool80_part_0025
    gPool3p80_pool80_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0028 : BasePool := (.node gPool3p80_pool80_part_0024
    gPool3p80_pool80_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0029 : BasePool := (.node gPool3p80_pool80_part_0021
    gPool3p80_pool80_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0030 : BasePool := (.node gPool3p80_pool80_part_0014
    gPool3p80_pool80_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0031 : BasePool := (.leaf ⟨((2737, -6530, 2134), (-5950,
    -1105, 4250), (-3434, -3290,
    -5663)), 1, 3, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0032 : BasePool := (.leaf ⟨((-5185, -4730, 2330), (2822,
    271, 6830), (-4454, 5678,
    1615)), 3, 1, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0033 : BasePool := (.node gPool3p80_pool80_part_0031
    gPool3p80_pool80_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0034 : BasePool := (.leaf ⟨((4945, -4690, -2870), (-1442,
    -4831, 5410), (-5306,
    -3058, -4145)), 3, 1, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0035 : BasePool := (.leaf ⟨((-5425, 274, -5018), (-4270,
    -4145, 4390), (-2650,
    6118, 3199)), 4, 5, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0036 : BasePool := (.node gPool3p80_pool80_part_0034
    gPool3p80_pool80_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0037 : BasePool := (.node gPool3p80_pool80_part_0033
    gPool3p80_pool80_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0038 : BasePool := (.leaf ⟨((-1073, 4570, 5714), (-5510,
    3295,
    -3670), (-4814, -4790, 2927)), 2, 3, 10, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0039 : BasePool := (.leaf ⟨((-145, -7030, 2290), (7366,
    -335,
    -562), (638, 2270, 7009)), 2, 2, 11, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0040 : BasePool := (.node gPool3p80_pool80_part_0038
    gPool3p80_pool80_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0041 : BasePool := (.leaf ⟨((-6607, 3190, 926), (1370,
    4495,
    -5710), (-3026, -4930, -4607)), 3, 3, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0042 : BasePool := (.leaf ⟨((145, -2386, -6998), (-4930,
    5185,
    -1870), (5510, 4702, -1489)), 3, 5, 7, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0043 : BasePool := (.node gPool3p80_pool80_part_0041
    gPool3p80_pool80_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0044 : BasePool := (.node gPool3p80_pool80_part_0040
    gPool3p80_pool80_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0045 : BasePool := (.node gPool3p80_pool80_part_0037
    gPool3p80_pool80_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0046 : BasePool := (.leaf ⟨((-2767, 6770,
    -1094), (1490, 1745, 7030), (6694, 2410, -2017)), 2, 3, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0047 : BasePool := (.leaf ⟨((-4223, -6070, -86),
    (1370, -1055, 7190), (-5914, 4090, 1727)), 3, 3, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0048 : BasePool := (.node gPool3p80_pool80_part_0046
    gPool3p80_pool80_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0049 : BasePool := (.leaf ⟨((625, -394, 7358),
    (-5270, -5185, 170), (5150, -5258, -719)), 4, 5, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0050 : BasePool := (.leaf ⟨((-2095, 4390, 5570), (2410,
    5903, -3746), (-6670, 754, -3103)), 3, 5, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0051 : BasePool := (.node gPool3p80_pool80_part_0049
    gPool3p80_pool80_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0052 : BasePool := (.node gPool3p80_pool80_part_0048
    gPool3p80_pool80_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0053 : BasePool := (.leaf ⟨((5423, 614, -4990),
    (986, -7327, 170), (-4930, -790, -5455)), 1, 1, 18, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0054 : BasePool := (.leaf ⟨((2305, 5042, 4894), (2210,
    4369, -5542), (-6670, 3190, -145)), 3, 6, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0055 : BasePool := (.node gPool3p80_pool80_part_0053
    gPool3p80_pool80_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0056 : BasePool := (.leaf ⟨((-1199, -7282, 470), (5650,
    -625, 4730), (-4618, 1126, 5665)), 4, 1, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0057 : BasePool := (.leaf ⟨((-4145, -5950, -1450),
    (-4270,
    4063,
    -4466), (4390, -1666, -5713)), 4, 5, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0058 : BasePool := (.node gPool3p80_pool80_part_0056
    gPool3p80_pool80_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0059 : BasePool := (.node gPool3p80_pool80_part_0055
    gPool3p80_pool80_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0060 : BasePool := (.node gPool3p80_pool80_part_0052
    gPool3p80_pool80_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0061 : BasePool := (.node gPool3p80_pool80_part_0045
    gPool3p80_pool80_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0062 : BasePool := (.node gPool3p80_pool80_part_0030
    gPool3p80_pool80_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0063 : BasePool := (.leaf ⟨((5423, 1450, 4814), (2890,
    4895,
    -4730), (-4114, 5350, 3023)), 3, 2, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0064 : BasePool := (.leaf ⟨((-2639, -4798, -4970),
    (-6670,
    385, 3170), (-1798, 5614, -4465)), 3, 4, 11, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0065 : BasePool := (.node gPool3p80_pool80_part_0063
    gPool3p80_pool80_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0066 : BasePool := (.leaf ⟨((1615, 6970, 1870), (-4454,
    -545, 5878), (5678, -2410, 4079)), 1, 2, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0067 : BasePool := (.leaf ⟨((1343, -7174, 1190), (5174,
    1793, 4970), (-5110, -70, 5345)), 1, 4, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0068 : BasePool := (.node gPool3p80_pool80_part_0066
    gPool3p80_pool80_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0069 : BasePool := (.node gPool3p80_pool80_part_0065
    gPool3p80_pool80_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0070 : BasePool := (.leaf ⟨((-4495, -5510, -2030),
    (-3962,
    959, 6170), (-4334, 4838, -3535)), 4, 1, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0071 : BasePool := (.leaf ⟨((-145, 7030, 2290), (-7366,
    -335, 562), (638, -2270, 7009)), 4, 2, 13, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0072 : BasePool := (.node gPool3p80_pool80_part_0070
    gPool3p80_pool80_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0073 : BasePool := (.leaf ⟨((3905, 4930, -3890), (3106,
    2465, 6242), (5458, -4930, -769)), 4, 3, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0074 : BasePool := (.leaf ⟨((-6001, 1310, -4118), (-4318,
    -2095, 5626), (-170, 6970, 2465)), 2, 2, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0075 : BasePool := (.node gPool3p80_pool80_part_0073
    gPool3p80_pool80_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0076 : BasePool := (.node gPool3p80_pool80_part_0072
    gPool3p80_pool80_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0077 : BasePool := (.node gPool3p80_pool80_part_0069
    gPool3p80_pool80_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0078 : BasePool := (.leaf ⟨((4223, 2050, -5714), (-5150,
    4895, -2050), (3214, 5150, 4223)), 4, 3,
    14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0079 : BasePool := (.leaf ⟨((2609, -638, -6890), (6910,
    -145, 2630), (-362, -7366, 545)), 4, 1, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0080 : BasePool := (.node gPool3p80_pool80_part_0078
    gPool3p80_pool80_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0081 : BasePool := (.leaf ⟨((-2095, 1910, 6830), (-6362,
    2641, -2690), (-3134, -6638, 895)), 1, 4, 15,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0082 : BasePool := (.leaf ⟨((-3505, -922, -6446), (-5510,
    4321, 2378), (3470, 5930, -2735)), 2, 5, 15,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0083 : BasePool := (.node gPool3p80_pool80_part_0081
    gPool3p80_pool80_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0084 : BasePool := (.node gPool3p80_pool80_part_0080
    gPool3p80_pool80_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0085 : BasePool := (.leaf ⟨((-6593, 1330, -3074), (1630,
    -4655, -5510), (-2926, -5590,
    3857)), 1, 2, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0086 : BasePool := (.leaf ⟨((2255, 5570, -4310), (1010,
    4223, 5986), (6970, -2414, 527)),
    2, 6, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0087 : BasePool := (.node gPool3p80_pool80_part_0085
    gPool3p80_pool80_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0088 : BasePool := (.leaf ⟨((-4847, -3850, 4046), (-5110,
    895, -5270), (2254, -6250,
    -3247)), 4, 3, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0089 : BasePool := (.leaf ⟨((5615, -4030, -2630), (1822,
    5521, -4570), (4454, 2822,
    5185)), 2, 1, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0090 : BasePool := (.node gPool3p80_pool80_part_0088
    gPool3p80_pool80_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0091 : BasePool := (.node gPool3p80_pool80_part_0087
    gPool3p80_pool80_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0092 : BasePool := (.node gPool3p80_pool80_part_0084
    gPool3p80_pool80_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0093 : BasePool := (.node gPool3p80_pool80_part_0077
    gPool3p80_pool80_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0094 : BasePool := (.leaf ⟨((-2273, -7030, -314), (1450,
    -145, -7250), (6886, -2290, 1423)), 3, 2, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0095 : BasePool := (.leaf ⟨((4879, -722, 5510), (-3230,
    -6335,
    2030), (4522, -3746, -4495)), 2, 4, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0096 : BasePool := (.node gPool3p80_pool80_part_0094
    gPool3p80_pool80_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0097 : BasePool := (.leaf ⟨((-4369, -5042, 3190), (-2210,
    -2305, -6670), (5542, -4894, -145)), 4, 1, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0098 : BasePool := (.leaf ⟨((3775, -1882, -6074), (-4250,
    -6001, -782), (-4730, 3890, -4145)), 3, 6, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0099 : BasePool := (.node gPool3p80_pool80_part_0097
    gPool3p80_pool80_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0100 : BasePool := (.node gPool3p80_pool80_part_0096
    gPool3p80_pool80_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0101 : BasePool := (.leaf ⟨((-2255, 6974,
    -982), (-5570, -1135, 4730), (4310, 2182, 5599)), 4, 6, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0102 : BasePool := (.leaf ⟨((-673, 2330, 6986),
    (5510, -4495, 2030), (4886, 5390, -1327)), 1, 2, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0103 : BasePool := (.node gPool3p80_pool80_part_0101
    gPool3p80_pool80_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0104 : BasePool := (.leaf ⟨((2255, 6554, -2578),
    (-6970, 2465, 170), (1010, 2378, 6929)), 1, 5, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0105 : BasePool := (.leaf ⟨((-4321, 922, -5930), (5510,
    3505, -3470), (2378, -6446, -2735)), 4, 1, 10, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0106 : BasePool := (.node gPool3p80_pool80_part_0104
    gPool3p80_pool80_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0107 : BasePool := (.node gPool3p80_pool80_part_0103
    gPool3p80_pool80_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0108 : BasePool := (.node gPool3p80_pool80_part_0100
    gPool3p80_pool80_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0109 : BasePool := (.leaf ⟨((1745,
    -6862, -2134), (-5410, 191, -5038), (4730, 2750, -4975)), 1, 6, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0110 : BasePool := (.leaf ⟨((-3983, 94,
    6230), (1406, 7217, 790), (-6070, 1610, -3905)), 2, 4, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0111 : BasePool := (.node gPool3p80_pool80_part_0109
    gPool3p80_pool80_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0112 : BasePool := (.leaf ⟨((5903, 4454,
    -50), (3046, -4097, -5350), (-3250, 4250, -5105)), 2, 1, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0113 : BasePool := (.leaf ⟨((-5425, 4682,
    -1826), (-3850, -5599, -2918), (-3230, -1190, 6545)), 2, 6, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0114 : BasePool := (.node gPool3p80_pool80_part_0112
    gPool3p80_pool80_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0115 : BasePool := (.node gPool3p80_pool80_part_0111
    gPool3p80_pool80_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0116 : BasePool := (.leaf ⟨((-4159, 3430, -5062), (3562,
    6335, 1366), (4970, -1670, -5215)), 3, 2, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0117 : BasePool := (.leaf ⟨((-7201, 50, 1682), (1282,
    -4625,
    5626), (1090, 5770, 4495)), 1, 2, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0118 : BasePool := (.node gPool3p80_pool80_part_0116
    gPool3p80_pool80_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0119 : BasePool := (.leaf ⟨((7295, -554, -1078), (-230,
    5825, -4550), (1190, 4522, 5729)), 3, 6, 6, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0120 : BasePool := (.leaf ⟨((4705,
    -5390, 1870), (-5698, -4561, 1190), (286, -2198, -7055)), 1, 4, 1, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0121 : BasePool := (.node gPool3p80_pool80_part_0119
    gPool3p80_pool80_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0122 : BasePool := (.node gPool3p80_pool80_part_0118
    gPool3p80_pool80_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0123 : BasePool := (.node gPool3p80_pool80_part_0115
    gPool3p80_pool80_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0124 : BasePool := (.node gPool3p80_pool80_part_0108
    gPool3p80_pool80_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0125 : BasePool := (.node gPool3p80_pool80_part_0093
    gPool3p80_pool80_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0126 : BasePool := (.node gPool3p80_pool80_part_0062
    gPool3p80_pool80_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0127 : BasePool := (.leaf ⟨((4321, 2078, 5630), (-4930,
    5185, 1870), (-3422, -4846,
    4415)), 4, 1, 15, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0128 : BasePool := (.leaf ⟨((6545, -1826, -2918), (-3230,
    -5425, -3850), (-1190, 4682,
    -5599)), 4, 5, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0129 : BasePool := (.node gPool3p80_pool80_part_0127
    gPool3p80_pool80_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0130 : BasePool := (.leaf ⟨((-5425, 5018, -274), (2650,
    3199, 6118), (4270, 4390,
    -4145)), 1, 6, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0131 : BasePool := (.leaf ⟨((-4945, -5474, -518), (-2030,
    2465, -6670), (5110, -4318,
    -3151)), 4, 6, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0132 : BasePool := (.node gPool3p80_pool80_part_0130
    gPool3p80_pool80_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0133 : BasePool := (.node gPool3p80_pool80_part_0129
    gPool3p80_pool80_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0134 : BasePool := (.leaf ⟨((-6895, -2330, 1310), (2650,
    -6433, 2506),
    (350, 2806, 6833)), 3, 5, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0135 : BasePool := (.leaf ⟨((7055, 170, 2210), (2074,
    2095,
    -6782), (-782,
    7090, 1951)), 1, 3, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0136 : BasePool := (.node gPool3p80_pool80_part_0134
    gPool3p80_pool80_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0137 : BasePool := (.leaf ⟨((6385, -3502, 1286), (-3470,
    -6511, -502), (1370,
    -170, -7265)), 4, 6, 2, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0138 : BasePool := (.leaf ⟨((6671, 2822, 1490), (-2650,
    2975, 6230), (1778, -6154,
    3695)), 1, 4, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0139 : BasePool := (.node gPool3p80_pool80_part_0137
    gPool3p80_pool80_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0140 : BasePool := (.node gPool3p80_pool80_part_0136
    gPool3p80_pool80_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0141 : BasePool := (.node gPool3p80_pool80_part_0133
    gPool3p80_pool80_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0142 : BasePool := (.leaf ⟨((-385, -4798, -5614), (6670,
    -2639,
    1798), (-3170, -4970, 4465)), 1, 5, 8, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0143 : BasePool := (.leaf ⟨((4705, -1870, 5390), (-286,
    -7055,
    -2198), (5698, 1190, -4561)), 4, 2, 3, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0144 : BasePool := (.node gPool3p80_pool80_part_0142
    gPool3p80_pool80_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0145 : BasePool := (.leaf ⟨((-4367, 3670, 4706), (-1430,
    -6305, 3590), (5794, 1210, 4433)), 2, 3, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0146 : BasePool := (.leaf ⟨((-2927, -6286, 2570), (6686,
    -2177,
    2290), (-1190, 3230, 6545)), 4, 1, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0147 : BasePool := (.node gPool3p80_pool80_part_0145
    gPool3p80_pool80_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0148 : BasePool := (.node gPool3p80_pool80_part_0144
    gPool3p80_pool80_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0149 : BasePool := (.leaf ⟨((-2849, 682, 6790),
    (-2890, 6545, -1870), (-6182, -3374, -2255)), 1, 4, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0150 : BasePool := (.leaf ⟨((-3247, 2746, 6050),
    (-4454, 4097, -4250), (-4930, -5510, -145)), 3, 4, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0151 : BasePool := (.node gPool3p80_pool80_part_0149
    gPool3p80_pool80_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0152 : BasePool := (.leaf ⟨((6385, -1370,
    3470), (1286, 7265, 502), (-3502, 170, 6511)), 2, 3, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0153 : BasePool := (.leaf ⟨((-2273, 2414, -6610),
    (-6914, 527, 2570), (1310, 6970, 2095)), 4, 4, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0154 : BasePool := (.node gPool3p80_pool80_part_0152
    gPool3p80_pool80_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0155 : BasePool := (.node gPool3p80_pool80_part_0151
    gPool3p80_pool80_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0156 : BasePool := (.node gPool3p80_pool80_part_0148
    gPool3p80_pool80_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0157 : BasePool := (.node gPool3p80_pool80_part_0141
    gPool3p80_pool80_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0158 : BasePool := (.leaf ⟨((6145, -1150, -3950), (-3470,
    -5263, -3866), (-2210, 5066, -4913)), 3, 6, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0159 : BasePool := (.leaf ⟨((49, -4418, -5930), (-4610,
    -4655, 3430), (-5782, 3674, -2785)), 1, 1, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0160 : BasePool := (.node gPool3p80_pool80_part_0158
    gPool3p80_pool80_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0161 : BasePool := (.leaf ⟨((7055, -2210, -170), (782,
    1951,
    7090), (-2074, -6782, 2095)), 4, 1, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0162 : BasePool := (.leaf ⟨((3313, 3466, 5630), (2666,
    -6463, 2410), (6050, 950, -4145)), 2, 4, 12, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0163 : BasePool := (.node gPool3p80_pool80_part_0161
    gPool3p80_pool80_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0164 : BasePool := (.node gPool3p80_pool80_part_0160
    gPool3p80_pool80_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0165 : BasePool := (.leaf ⟨((-6593, -3074, 1330), (2926,
    -3857, 5590), (-1630, 5510, 4655)), 1, 1, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0166 : BasePool := (.leaf ⟨((2639, -6070, -3298), (6902,
    2465, 986), (290, -3430, 6545)), 1, 2, 4, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0167 : BasePool := (.node gPool3p80_pool80_part_0165
    gPool3p80_pool80_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0168 : BasePool := (.leaf ⟨((6511, -1798, 3010), (1190,
    7105, 1670), (-3298, -986, 6545)), 3, 4, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0169 : BasePool := (.leaf ⟨((-6001, -4118, 1310), (-170,
    2465, 6970), (-4318, 5626, -2095)), 3, 1, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0170 : BasePool := (.node gPool3p80_pool80_part_0168
    gPool3p80_pool80_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0171 : BasePool := (.node gPool3p80_pool80_part_0167
    gPool3p80_pool80_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0172 : BasePool := (.node gPool3p80_pool80_part_0164
    gPool3p80_pool80_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0173 : BasePool := (.leaf ⟨((3631, -4010, 5042), (6442,
    2305, -2806), (-50, 5770, 4625)), 2, 3, 15,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0174 : BasePool := (.leaf ⟨((4145, 1450, -5950), (-2870,
    -5887, -3434), (-5410, 4234, -2737)), 3, 6, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0175 : BasePool := (.node gPool3p80_pool80_part_0173
    gPool3p80_pool80_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0176 : BasePool := (.leaf ⟨((-161, -3130, -6698), (-6902,
    2465, -986), (2650, 6230, -2975)), 3, 2, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0177 : BasePool := (.leaf ⟨((-6257, 1274, -3730), (3926,
    1393, -6110), (-350, -7150, -1855)), 4, 1, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0178 : BasePool := (.node gPool3p80_pool80_part_0176
    gPool3p80_pool80_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0179 : BasePool := (.node gPool3p80_pool80_part_0175
    gPool3p80_pool80_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0180 : BasePool := (.leaf ⟨((895, -6830, -2690), (-7250,
    -1247, 754), (-1150, 2546, -6847)), 1, 5,
    7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0181 : BasePool := (.leaf ⟨((3505, -5710, 3130), (530,
    3793,
    6326), (-6490, -2774, 2207)), 3, 6, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0182 : BasePool := (.node gPool3p80_pool80_part_0180
    gPool3p80_pool80_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0183 : BasePool := (.leaf ⟨((-2095, 4790, -5230), (1910,
    5633, 4394), (6830, -106, -2833)), 1, 5, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0184 : BasePool := (.leaf ⟨((-5857, -4010, 2074), (-890,
    -2305, -6970), (4426, -5770, 1343)), 4, 2, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0185 : BasePool := (.node gPool3p80_pool80_part_0183
    gPool3p80_pool80_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0186 : BasePool := (.node gPool3p80_pool80_part_0182
    gPool3p80_pool80_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0187 : BasePool := (.node gPool3p80_pool80_part_0179
    gPool3p80_pool80_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0188 : BasePool := (.node gPool3p80_pool80_part_0172
    gPool3p80_pool80_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0189 : BasePool := (.node gPool3p80_pool80_part_0157
    gPool3p80_pool80_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0190 : BasePool := (.leaf ⟨((625, -394, -7358), (-5270,
    -5185, -170), (-5150,
    5258, -719)), 3, 6, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0191 : BasePool := (.leaf ⟨((-3745, 5270, -3590), (-1610,
    3247, 6446), (6170, 4046,
    -497)), 2, 5, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0192 : BasePool := (.node gPool3p80_pool80_part_0190
    gPool3p80_pool80_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0193 : BasePool := (.leaf ⟨((1729, -4522, -5590), (7190,
    1105, 1330), (22, -5746,
    4655)), 4, 4, 2, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0194 : BasePool := (.leaf ⟨((6767, -1406, 2630), (2606,
    -383, -6910), (1450, 7250, 145)),
    3, 4, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0195 : BasePool := (.node gPool3p80_pool80_part_0193
    gPool3p80_pool80_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0196 : BasePool := (.node gPool3p80_pool80_part_0192
    gPool3p80_pool80_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0197 : BasePool := (.leaf ⟨((5903, -50, 4454), (3250,
    5105,
    -4250), (-3046, 5350,
    4097)), 3, 2, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0198 : BasePool := (.leaf ⟨((-2849, -682, 6790), (2890,
    6545, 1870), (-6182, 3374, -2255)),
    3, 1, 15, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0199 : BasePool := (.node gPool3p80_pool80_part_0197
    gPool3p80_pool80_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0200 : BasePool := (.leaf ⟨((-1745, -3970, 5990), (-3026,
    -5185, -4318), (6518, -3470,
    -401)), 4, 2, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0201 : BasePool := (.leaf ⟨((847, 70, -7346), (1210,
    -7295,
    70), (-7246, -1210, -847)), 1,
    3, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0202 : BasePool := (.node gPool3p80_pool80_part_0200
    gPool3p80_pool80_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0203 : BasePool := (.node gPool3p80_pool80_part_0199
    gPool3p80_pool80_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0204 : BasePool := (.node gPool3p80_pool80_part_0196
    gPool3p80_pool80_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0205 : BasePool := (.leaf ⟨((785, -6358, -3694), (4730,
    3281, -4642), (5630,
    -1870, 4415)), 1, 5, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0206 : BasePool := (.leaf ⟨((-5425, 5006, 442), (-3230,
    -2975, -5950), (-3850,
    -4558, 4369)), 2, 6, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0207 : BasePool := (.node gPool3p80_pool80_part_0205
    gPool3p80_pool80_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0208 : BasePool := (.leaf ⟨((3313, 134, 6610), (-1034,
    7313,
    370), (-6530,
    -1090, 3295)), 3, 1, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0209 : BasePool := (.leaf ⟨((-911, -7198, -1430), (-2210,
    -1105, 6970), (-6998,
    1286, -2015)), 3, 1, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0210 : BasePool := (.node gPool3p80_pool80_part_0208
    gPool3p80_pool80_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0211 : BasePool := (.node gPool3p80_pool80_part_0207
    gPool3p80_pool80_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0212 : BasePool := (.leaf ⟨((3103, 5350, 4054), (1450,
    -4895, 5350),
    (6554, -1450, -3103)), 1, 2, 16, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0213 : BasePool := (.leaf ⟨((-1457, 7250, 26), (-590,
    -145,
    7370), (7226,
    1450, 607)), 4, 3, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0214 : BasePool := (.node gPool3p80_pool80_part_0212
    gPool3p80_pool80_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0215 : BasePool := (.leaf ⟨((5423, -614, 4990), (-986,
    -7327, 170), (4930,
    -790, -5455)), 4, 4, 18, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0216 : BasePool := (.leaf ⟨((4847, -2254, 5110), (4046,
    -3247, -5270), (3850, 6250,
    -895)), 2, 1, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0217 : BasePool := (.node gPool3p80_pool80_part_0215
    gPool3p80_pool80_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0218 : BasePool := (.node gPool3p80_pool80_part_0214
    gPool3p80_pool80_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0219 : BasePool := (.node gPool3p80_pool80_part_0211
    gPool3p80_pool80_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0220 : BasePool := (.node gPool3p80_pool80_part_0204
    gPool3p80_pool80_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0221 : BasePool := (.leaf ⟨((1135, 5930, 4270), (-442,
    4369, -5950), (-7294, 658, 1025)), 3, 1, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0222 : BasePool := (.leaf ⟨((3775, 1882, 6074), (4250,
    -6001,
    -782), (4730, 3890, -4145)), 2, 6, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0223 : BasePool := (.node gPool3p80_pool80_part_0221
    gPool3p80_pool80_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0224 : BasePool := (.leaf ⟨((-5215, -3230, 4130), (-2974,
    -2975, -6082), (4318, -5950, 799)), 3, 2, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0225 : BasePool := (.leaf ⟨((-1457, -26, -7250), (7226,
    -607,
    -1450), (-590, -7370, 145)), 1, 1, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0226 : BasePool := (.node gPool3p80_pool80_part_0224
    gPool3p80_pool80_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0227 : BasePool := (.node gPool3p80_pool80_part_0223
    gPool3p80_pool80_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0228 : BasePool := (.leaf ⟨((7055, -170, -2210),
    (-2074, 2095, -6782), (782, 7090, 1951)), 4, 2, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0229 : BasePool := (.leaf ⟨((6895, -1078, -2446), (1910,
    6721, 2422), (1870, -2890, 6545)), 4, 6, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0230 : BasePool := (.node gPool3p80_pool80_part_0228
    gPool3p80_pool80_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0231 : BasePool := (.leaf ⟨((6929, 2578, -170), (1010,
    -2255, 6970), (2378, -6554, -2465)), 4, 4, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0232 : BasePool := (.leaf ⟨((5903, 50, -4454), (-3250,
    5105,
    -4250), (3046, 5350, 4097)), 2, 3, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0233 : BasePool := (.node gPool3p80_pool80_part_0231
    gPool3p80_pool80_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0234 : BasePool := (.node gPool3p80_pool80_part_0230
    gPool3p80_pool80_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0235 : BasePool := (.node gPool3p80_pool80_part_0227
    gPool3p80_pool80_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0236 : BasePool := (.leaf ⟨((-1073, 314, 7310),
    (-986, -7327, 170), (7250, -950, 1105)), 4, 4, 1, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0237 : BasePool := (.leaf ⟨((-911, 1430, -7198), (6998,
    -2015, -1286), (-2210, -6970, -1105)), 4, 2, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0238 : BasePool := (.node gPool3p80_pool80_part_0236
    gPool3p80_pool80_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0239 : BasePool := (.leaf ⟨((143, -2926, 6790),
    (-5474, -4607, -1870), (4970, -4990, -2255)), 2, 1, 15, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0240 : BasePool := (.leaf ⟨((65, -2206, -7058),
    (-6530, 3295, -1090), (3470, 6242, -1919)), 2, 5, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0241 : BasePool := (.node gPool3p80_pool80_part_0239
    gPool3p80_pool80_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0242 : BasePool := (.node gPool3p80_pool80_part_0238
    gPool3p80_pool80_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0243 : BasePool := (.leaf ⟨((-2975,
    -6770, -50), (1666, -785, 7162), (-6562, 2870, 1841)), 1, 3, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0244 : BasePool := (.leaf ⟨((-7327, 950,
    314), (-170, 1105, -7310), (-986, -7250, -1073)), 1, 2, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0245 : BasePool := (.node gPool3p80_pool80_part_0243
    gPool3p80_pool80_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0246 : BasePool := (.leaf ⟨((-911, -1430,
    7198), (-6998, -2015, -1286), (2210, -6970, -1105)), 1, 3, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0247 : BasePool := (.leaf ⟨((6511, 502, 3470),
    (-170, -7265, 1370), (3502, -1286, -6385)), 2, 4, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0248 : BasePool := (.node gPool3p80_pool80_part_0246
    gPool3p80_pool80_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0249 : BasePool := (.node gPool3p80_pool80_part_0245
    gPool3p80_pool80_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0250 : BasePool := (.node gPool3p80_pool80_part_0242
    gPool3p80_pool80_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0251 : BasePool := (.node gPool3p80_pool80_part_0235
    gPool3p80_pool80_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0252 : BasePool := (.node gPool3p80_pool80_part_0220
    gPool3p80_pool80_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0253 : BasePool := (.node gPool3p80_pool80_part_0189
    gPool3p80_pool80_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0254 : BasePool := (.node gPool3p80_pool80_part_0126
    gPool3p80_pool80_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0255 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930,
    -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0256 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930,
    -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0257 : BasePool := (.node gPool3p80_pool80_part_0255
    gPool3p80_pool80_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0258 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930,
    4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0259 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930,
    4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0260 : BasePool := (.node gPool3p80_pool80_part_0258
    gPool3p80_pool80_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0261 : BasePool := (.node gPool3p80_pool80_part_0257
    gPool3p80_pool80_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0262 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465,
    4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0263 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465,
    4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0264 : BasePool := (.node gPool3p80_pool80_part_0262
    gPool3p80_pool80_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0265 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0266 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0267 : BasePool := (.node gPool3p80_pool80_part_0265
    gPool3p80_pool80_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0268 : BasePool := (.node gPool3p80_pool80_part_0264
    gPool3p80_pool80_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0269 : BasePool := (.node gPool3p80_pool80_part_0261
    gPool3p80_pool80_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0270 : BasePool := (.leaf ⟨((-2465,
    -4930, -4930), (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0271 : BasePool := (.leaf ⟨((-2465,
    -4930, -4930), (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0272 : BasePool := (.node gPool3p80_pool80_part_0270
    gPool3p80_pool80_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0273 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0274 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0275 : BasePool := (.node gPool3p80_pool80_part_0273
    gPool3p80_pool80_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0276 : BasePool := (.node gPool3p80_pool80_part_0272
    gPool3p80_pool80_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0277 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0278 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0279 : BasePool := (.node gPool3p80_pool80_part_0277
    gPool3p80_pool80_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0280 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0281 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0282 : BasePool := (.node gPool3p80_pool80_part_0280
    gPool3p80_pool80_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0283 : BasePool := (.node gPool3p80_pool80_part_0279
    gPool3p80_pool80_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0284 : BasePool := (.node gPool3p80_pool80_part_0276
    gPool3p80_pool80_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0285 : BasePool := (.node gPool3p80_pool80_part_0269
    gPool3p80_pool80_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0286 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930),
    (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0287 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930),
    (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0288 : BasePool := (.node gPool3p80_pool80_part_0286
    gPool3p80_pool80_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0289 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465,
    4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0290 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465,
    4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0291 : BasePool := (.node gPool3p80_pool80_part_0289
    gPool3p80_pool80_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0292 : BasePool := (.node gPool3p80_pool80_part_0288
    gPool3p80_pool80_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0293 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0294 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0295 : BasePool := (.node gPool3p80_pool80_part_0293
    gPool3p80_pool80_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0296 : BasePool := (.leaf ⟨((-2465, -4930,
    -4930), (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0297 : BasePool := (.leaf ⟨((-2465, -4930,
    -4930), (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0298 : BasePool := (.node gPool3p80_pool80_part_0296
    gPool3p80_pool80_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0299 : BasePool := (.node gPool3p80_pool80_part_0295
    gPool3p80_pool80_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0300 : BasePool := (.node gPool3p80_pool80_part_0292
    gPool3p80_pool80_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0301 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0302 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0303 : BasePool := (.node gPool3p80_pool80_part_0301
    gPool3p80_pool80_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0304 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0305 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0306 : BasePool := (.node gPool3p80_pool80_part_0304
    gPool3p80_pool80_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0307 : BasePool := (.node gPool3p80_pool80_part_0303
    gPool3p80_pool80_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0308 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930,
    -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0309 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930,
    -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0310 : BasePool := (.node gPool3p80_pool80_part_0308
    gPool3p80_pool80_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0311 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930,
    4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0312 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930,
    4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0313 : BasePool := (.node gPool3p80_pool80_part_0311
    gPool3p80_pool80_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0314 : BasePool := (.node gPool3p80_pool80_part_0310
    gPool3p80_pool80_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0315 : BasePool := (.node gPool3p80_pool80_part_0307
    gPool3p80_pool80_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0316 : BasePool := (.node gPool3p80_pool80_part_0300
    gPool3p80_pool80_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0317 : BasePool := (.node gPool3p80_pool80_part_0285
    gPool3p80_pool80_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0318 : BasePool := (.leaf ⟨((-2465, -4930,
    -4930), (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0319 : BasePool := (.leaf ⟨((-2465, -4930,
    -4930), (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0320 : BasePool := (.node gPool3p80_pool80_part_0318
    gPool3p80_pool80_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0321 : BasePool := (.leaf ⟨((-2465,
    -4930, -4930), (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0322 : BasePool := (.leaf ⟨((-2465,
    -4930, -4930), (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0323 : BasePool := (.node gPool3p80_pool80_part_0321
    gPool3p80_pool80_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0324 : BasePool := (.node gPool3p80_pool80_part_0320
    gPool3p80_pool80_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0325 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0326 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0327 : BasePool := (.node gPool3p80_pool80_part_0325
    gPool3p80_pool80_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0328 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0329 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0330 : BasePool := (.node gPool3p80_pool80_part_0328
    gPool3p80_pool80_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0331 : BasePool := (.node gPool3p80_pool80_part_0327
    gPool3p80_pool80_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0332 : BasePool := (.node gPool3p80_pool80_part_0324
    gPool3p80_pool80_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0333 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930,
    4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0334 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930,
    4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0335 : BasePool := (.node gPool3p80_pool80_part_0333
    gPool3p80_pool80_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0336 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930),
    (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0337 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930),
    (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0338 : BasePool := (.node gPool3p80_pool80_part_0336
    gPool3p80_pool80_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0339 : BasePool := (.node gPool3p80_pool80_part_0335
    gPool3p80_pool80_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0340 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0341 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0342 : BasePool := (.node gPool3p80_pool80_part_0340
    gPool3p80_pool80_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0343 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0344 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0345 : BasePool := (.node gPool3p80_pool80_part_0343
    gPool3p80_pool80_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0346 : BasePool := (.node gPool3p80_pool80_part_0342
    gPool3p80_pool80_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0347 : BasePool := (.node gPool3p80_pool80_part_0339
    gPool3p80_pool80_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0348 : BasePool := (.node gPool3p80_pool80_part_0332
    gPool3p80_pool80_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0349 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0350 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0351 : BasePool := (.node gPool3p80_pool80_part_0349
    gPool3p80_pool80_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0352 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0353 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0354 : BasePool := (.node gPool3p80_pool80_part_0352
    gPool3p80_pool80_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0355 : BasePool := (.node gPool3p80_pool80_part_0351
    gPool3p80_pool80_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0356 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930,
    -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0357 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930,
    -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0358 : BasePool := (.node gPool3p80_pool80_part_0356
    gPool3p80_pool80_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0359 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930,
    4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0360 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930,
    4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0361 : BasePool := (.node gPool3p80_pool80_part_0359
    gPool3p80_pool80_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0362 : BasePool := (.node gPool3p80_pool80_part_0358
    gPool3p80_pool80_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0363 : BasePool := (.node gPool3p80_pool80_part_0355
    gPool3p80_pool80_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0364 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0365 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0366 : BasePool := (.node gPool3p80_pool80_part_0364
    gPool3p80_pool80_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0367 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0368 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0369 : BasePool := (.node gPool3p80_pool80_part_0367
    gPool3p80_pool80_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0370 : BasePool := (.node gPool3p80_pool80_part_0366
    gPool3p80_pool80_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0371 : BasePool := (.leaf ⟨((-2465,
    -4930, -4930), (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0372 : BasePool := (.leaf ⟨((-2465,
    -4930, -4930), (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0373 : BasePool := (.node gPool3p80_pool80_part_0371
    gPool3p80_pool80_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0374 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0375 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0376 : BasePool := (.node gPool3p80_pool80_part_0374
    gPool3p80_pool80_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0377 : BasePool := (.node gPool3p80_pool80_part_0373
    gPool3p80_pool80_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0378 : BasePool := (.node gPool3p80_pool80_part_0370
    gPool3p80_pool80_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0379 : BasePool := (.node gPool3p80_pool80_part_0363
    gPool3p80_pool80_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0380 : BasePool := (.node gPool3p80_pool80_part_0348
    gPool3p80_pool80_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0381 : BasePool := (.node gPool3p80_pool80_part_0317
    gPool3p80_pool80_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0382 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465,
    4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0383 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465,
    4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0384 : BasePool := (.node gPool3p80_pool80_part_0382
    gPool3p80_pool80_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0385 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0386 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0387 : BasePool := (.node gPool3p80_pool80_part_0385
    gPool3p80_pool80_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0388 : BasePool := (.node gPool3p80_pool80_part_0384
    gPool3p80_pool80_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0389 : BasePool := (.leaf ⟨((-2465, -4930,
    -4930), (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0390 : BasePool := (.leaf ⟨((-2465, -4930,
    -4930), (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0391 : BasePool := (.node gPool3p80_pool80_part_0389
    gPool3p80_pool80_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0392 : BasePool := (.leaf ⟨((-2465,
    -4930, -4930), (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0393 : BasePool := (.leaf ⟨((-2465,
    -4930, -4930), (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0394 : BasePool := (.node gPool3p80_pool80_part_0392
    gPool3p80_pool80_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0395 : BasePool := (.node gPool3p80_pool80_part_0391
    gPool3p80_pool80_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0396 : BasePool := (.node gPool3p80_pool80_part_0388
    gPool3p80_pool80_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0397 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0398 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0399 : BasePool := (.node gPool3p80_pool80_part_0397
    gPool3p80_pool80_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0400 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0401 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0402 : BasePool := (.node gPool3p80_pool80_part_0400
    gPool3p80_pool80_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0403 : BasePool := (.node gPool3p80_pool80_part_0399
    gPool3p80_pool80_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0404 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930,
    -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0405 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930,
    -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0406 : BasePool := (.node gPool3p80_pool80_part_0404
    gPool3p80_pool80_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0407 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930,
    4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0408 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930,
    4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0409 : BasePool := (.node gPool3p80_pool80_part_0407
    gPool3p80_pool80_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0410 : BasePool := (.node gPool3p80_pool80_part_0406
    gPool3p80_pool80_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0411 : BasePool := (.node gPool3p80_pool80_part_0403
    gPool3p80_pool80_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0412 : BasePool := (.node gPool3p80_pool80_part_0396
    gPool3p80_pool80_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0413 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0414 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0415 : BasePool := (.node gPool3p80_pool80_part_0413
    gPool3p80_pool80_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0416 : BasePool := (.leaf ⟨((-2465, -4930,
    -4930), (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0417 : BasePool := (.leaf ⟨((-2465, -4930,
    -4930), (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0418 : BasePool := (.node gPool3p80_pool80_part_0416
    gPool3p80_pool80_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0419 : BasePool := (.node gPool3p80_pool80_part_0415
    gPool3p80_pool80_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0420 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0421 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0422 : BasePool := (.node gPool3p80_pool80_part_0420
    gPool3p80_pool80_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0423 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0424 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0425 : BasePool := (.node gPool3p80_pool80_part_0423
    gPool3p80_pool80_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0426 : BasePool := (.node gPool3p80_pool80_part_0422
    gPool3p80_pool80_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0427 : BasePool := (.node gPool3p80_pool80_part_0419
    gPool3p80_pool80_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0428 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930,
    -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0429 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930,
    -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0430 : BasePool := (.node gPool3p80_pool80_part_0428
    gPool3p80_pool80_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0431 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930,
    4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0432 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930,
    4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0433 : BasePool := (.node gPool3p80_pool80_part_0431
    gPool3p80_pool80_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0434 : BasePool := (.node gPool3p80_pool80_part_0430
    gPool3p80_pool80_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0435 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465,
    4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0436 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465,
    4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0437 : BasePool := (.node gPool3p80_pool80_part_0435
    gPool3p80_pool80_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0438 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0439 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0440 : BasePool := (.node gPool3p80_pool80_part_0438
    gPool3p80_pool80_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0441 : BasePool := (.node gPool3p80_pool80_part_0437
    gPool3p80_pool80_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0442 : BasePool := (.node gPool3p80_pool80_part_0434
    gPool3p80_pool80_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0443 : BasePool := (.node gPool3p80_pool80_part_0427
    gPool3p80_pool80_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0444 : BasePool := (.node gPool3p80_pool80_part_0412
    gPool3p80_pool80_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0445 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0446 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0447 : BasePool := (.node gPool3p80_pool80_part_0445
    gPool3p80_pool80_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0448 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0449 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0450 : BasePool := (.node gPool3p80_pool80_part_0448
    gPool3p80_pool80_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0451 : BasePool := (.node gPool3p80_pool80_part_0447
    gPool3p80_pool80_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0452 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930,
    -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0453 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930,
    -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0454 : BasePool := (.node gPool3p80_pool80_part_0452
    gPool3p80_pool80_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0455 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930,
    4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0456 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930,
    4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0457 : BasePool := (.node gPool3p80_pool80_part_0455
    gPool3p80_pool80_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0458 : BasePool := (.node gPool3p80_pool80_part_0454
    gPool3p80_pool80_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0459 : BasePool := (.node gPool3p80_pool80_part_0451
    gPool3p80_pool80_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0460 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0461 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0462 : BasePool := (.node gPool3p80_pool80_part_0460
    gPool3p80_pool80_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0463 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0464 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0465 : BasePool := (.node gPool3p80_pool80_part_0463
    gPool3p80_pool80_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0466 : BasePool := (.node gPool3p80_pool80_part_0462
    gPool3p80_pool80_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0467 : BasePool := (.leaf ⟨((-2465,
    -4930, -4930), (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0468 : BasePool := (.leaf ⟨((-2465,
    -4930, -4930), (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0469 : BasePool := (.node gPool3p80_pool80_part_0467
    gPool3p80_pool80_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0470 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0471 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0472 : BasePool := (.node gPool3p80_pool80_part_0470
    gPool3p80_pool80_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0473 : BasePool := (.node gPool3p80_pool80_part_0469
    gPool3p80_pool80_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0474 : BasePool := (.node gPool3p80_pool80_part_0466
    gPool3p80_pool80_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0475 : BasePool := (.node gPool3p80_pool80_part_0459
    gPool3p80_pool80_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0476 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930,
    -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0477 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930,
    -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0478 : BasePool := (.node gPool3p80_pool80_part_0476
    gPool3p80_pool80_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0479 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930,
    4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0480 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930,
    4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0481 : BasePool := (.node gPool3p80_pool80_part_0479
    gPool3p80_pool80_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0482 : BasePool := (.node gPool3p80_pool80_part_0478
    gPool3p80_pool80_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0483 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465,
    4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0484 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465,
    4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0485 : BasePool := (.node gPool3p80_pool80_part_0483
    gPool3p80_pool80_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0486 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0487 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0488 : BasePool := (.node gPool3p80_pool80_part_0486
    gPool3p80_pool80_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0489 : BasePool := (.node gPool3p80_pool80_part_0485
    gPool3p80_pool80_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0490 : BasePool := (.node gPool3p80_pool80_part_0482
    gPool3p80_pool80_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0491 : BasePool := (.leaf ⟨((-2465,
    -4930, -4930), (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0492 : BasePool := (.leaf ⟨((-2465,
    -4930, -4930), (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0493 : BasePool := (.node gPool3p80_pool80_part_0491
    gPool3p80_pool80_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0494 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0495 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0496 : BasePool := (.node gPool3p80_pool80_part_0494
    gPool3p80_pool80_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0497 : BasePool := (.node gPool3p80_pool80_part_0493
    gPool3p80_pool80_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0498 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0499 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0500 : BasePool := (.node gPool3p80_pool80_part_0498
    gPool3p80_pool80_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0501 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0502 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0503 : BasePool := (.node gPool3p80_pool80_part_0501
    gPool3p80_pool80_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0504 : BasePool := (.node gPool3p80_pool80_part_0500
    gPool3p80_pool80_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0505 : BasePool := (.node gPool3p80_pool80_part_0497
    gPool3p80_pool80_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0506 : BasePool := (.node gPool3p80_pool80_part_0490
    gPool3p80_pool80_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0507 : BasePool := (.node gPool3p80_pool80_part_0475
    gPool3p80_pool80_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0508 : BasePool := (.node gPool3p80_pool80_part_0444
    gPool3p80_pool80_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0509 : BasePool := (.node gPool3p80_pool80_part_0381
    gPool3p80_pool80_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p80_pool80_part_0510 : BasePool := (.node gPool3p80_pool80_part_0254
    gPool3p80_pool80_part_0509)

/-- Generated certificate root. -/
noncomputable def pool80 : BasePool := gPool3p80_pool80_part_0510

theorem pool80_ok : poolValid 17 29 dirs17 dirs29 pool80 = true := by
  decide +kernel

end Sun273568.Quad.Geo3
