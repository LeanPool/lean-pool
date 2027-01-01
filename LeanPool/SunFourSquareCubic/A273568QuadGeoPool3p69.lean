/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable3

/-! # Quad Geo Pool3p69 -/

@[expose] public section

namespace Sun273568.Quad.Geo3
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool69` for the quad geo pool3p69 case. -/
noncomputable abbrev gPool3p69_pool69_part_0000 : BasePool := (.leaf ⟨((-1199, 7282, -470), (-5650,
    -625, 4730), (4618, 1126, 5665)), 1, 4, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0001 : BasePool := (.leaf ⟨((2737, -6866, -230), (-6766,
    -2737,
    1190), (-1190, -230, -7295)), 1, 4, 18, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0002 : BasePool := (.node gPool3p69_pool69_part_0000
    gPool3p69_pool69_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0003 : BasePool := (.leaf ⟨((1855, -6110, -3730), (-2338,
    -4159, 5650), (-6766, -238, -2975)), 2, 1, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0004 : BasePool := (.leaf ⟨((4223, 5714, 2050), (3214,
    -4223,
    5150), (5150, -2050, -4895)), 2, 1, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0005 : BasePool := (.node gPool3p69_pool69_part_0003
    gPool3p69_pool69_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0006 : BasePool := (.node gPool3p69_pool69_part_0002
    gPool3p69_pool69_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0007 : BasePool := (.leaf ⟨((3647, -5230, -3746),
    (-5950, -1105, -4250), (2446, 5110, -4753)), 2, 3, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0008 : BasePool := (.leaf ⟨((-145, 7370, -590),
    (-6554, 145, 3422), (3422, 590, 6529)), 2, 3, 14, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0009 : BasePool := (.node gPool3p69_pool69_part_0007
    gPool3p69_pool69_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0010 : BasePool := (.leaf ⟨((5105, -4310, 3170),
    (4538, 5809, 590), (-2834, 1538, 6655)), 3, 1, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0011 : BasePool := (.leaf ⟨((-527, 1150, 7286), (7310,
    -895, 670), (986, 7250, -1073)), 2, 3, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0012 : BasePool := (.node gPool3p69_pool69_part_0010
    gPool3p69_pool69_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0013 : BasePool := (.node gPool3p69_pool69_part_0009
    gPool3p69_pool69_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0014 : BasePool := (.node gPool3p69_pool69_part_0006
    gPool3p69_pool69_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0015 : BasePool := (.leaf ⟨((-1245,
    -2520, -6840), (-2088, -6525, 2784), (-6984, 2400, 387)), 0, 3, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0016 : BasePool := (.leaf ⟨((3213, 5916,
    3060), (-6180, 3915, -1080), (-2484, -2088, 6645)), 0, 4, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0017 : BasePool := (.node gPool3p69_pool69_part_0015
    gPool3p69_pool69_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0018 : BasePool := (.leaf ⟨((-4961,
    5410, 898), (-2402, -1055, -6914), (-4930, -4930, 2465)), 1, 3, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0019 : BasePool := (.leaf ⟨((-6463,
    2834, 2210), (-1534, 1937, -6970), (-3250, -6550, -1105)), 1, 4, 1, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0020 : BasePool := (.node gPool3p69_pool69_part_0018
    gPool3p69_pool69_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0021 : BasePool := (.node gPool3p69_pool69_part_0017
    gPool3p69_pool69_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0022 : BasePool := (.leaf ⟨((1135, -5570, 4730), (6974,
    2255, 982), (-2182, 4310, 5599)), 2, 2, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0023 : BasePool := (.leaf ⟨((7055, 1870, 1190), (1930,
    -7135, -230), (1090, 530, -7295)), 3, 0, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0024 : BasePool := (.node gPool3p69_pool69_part_0022
    gPool3p69_pool69_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0025 : BasePool := (.leaf ⟨((-2805, 5364, -4248), (3060,
    -3123, -5964), (-6120, -4020, -1035)), 0, 5, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0026 : BasePool := (.leaf ⟨((-5665, 4730, 470), (-1126,
    -625, -7282), (-4618, -5650, 1199)), 1, 3, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0027 : BasePool := (.node gPool3p69_pool69_part_0025
    gPool3p69_pool69_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0028 : BasePool := (.node gPool3p69_pool69_part_0024
    gPool3p69_pool69_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0029 : BasePool := (.node gPool3p69_pool69_part_0021
    gPool3p69_pool69_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0030 : BasePool := (.node gPool3p69_pool69_part_0014
    gPool3p69_pool69_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0031 : BasePool := (.leaf ⟨((-4577, 5410, -2114), (-1490,
    -3695, -6230), (-5614, -3430,
    3377)), 1, 3, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0032 : BasePool := (.leaf ⟨((7105, -2030, -290), (-526,
    -2815, 6818), (-1982, -6530,
    -2849)), 1, 3, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0033 : BasePool := (.node gPool3p69_pool69_part_0031
    gPool3p69_pool69_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0034 : BasePool := (.leaf ⟨((-2737, -4234, -5410),
    (-3434,
    5887, -2870), (5950,
    1450, -4145)), 1, 4, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0035 : BasePool := (.leaf ⟨((-5345, 1498, -4886), (-1190,
    6511, 3298), (4970, 3170,
    -4465)), 1, 5, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0036 : BasePool := (.node gPool3p69_pool69_part_0034
    gPool3p69_pool69_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0037 : BasePool := (.node gPool3p69_pool69_part_0033
    gPool3p69_pool69_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0038 : BasePool := (.leaf ⟨((6545, 1826, 2918), (3230,
    -5425, -3850),
    (1190, 4682, -5599)), 1, 5, 18, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0039 : BasePool := (.leaf ⟨((-6127, -3886, -1430),
    (-4114,
    5423, 2890),
    (-470, 3190, -6655)), 2, 1, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0040 : BasePool := (.node gPool3p69_pool69_part_0038
    gPool3p69_pool69_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0041 : BasePool := (.leaf ⟨((4097, -5350, 3046), (-4250,
    -5105,
    -3250), (4454, 50, -5903)), 2, 2, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0042 : BasePool := (.leaf ⟨((-6655, 2270, 2290), (1454,
    -2575, 6778),
    (2878, 6550, 1871)), 2, 3, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0043 : BasePool := (.node gPool3p69_pool69_part_0041
    gPool3p69_pool69_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0044 : BasePool := (.node gPool3p69_pool69_part_0040
    gPool3p69_pool69_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0045 : BasePool := (.node gPool3p69_pool69_part_0037
    gPool3p69_pool69_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0046 : BasePool := (.leaf ⟨((4321, 2378, -5510),
    (-1210, -6305, -3670), (-5878, 3046, -3295)), 3, 1, 8, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0047 : BasePool := (.leaf ⟨((3983, -1406, -6070),
    (-94, -7217, 1610), (-6230, -790, -3905)), 3, 1, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0048 : BasePool := (.node gPool3p69_pool69_part_0046
    gPool3p69_pool69_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0049 : BasePool := (.leaf ⟨((-7217, 1610, 94),
    (790, 3905, -6230), (-1406, -6070, -3983)), 3, 2, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0050 : BasePool := (.leaf ⟨((-3905, 4370, 4510),
    (-2354, 3905, -5822), (-5822, -4510, -671)), 3, 2, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0051 : BasePool := (.node gPool3p69_pool69_part_0049
    gPool3p69_pool69_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0052 : BasePool := (.node gPool3p69_pool69_part_0048
    gPool3p69_pool69_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0053 : BasePool := (.leaf ⟨((4321,
    5510, -2378), (-5878, 3295, -3046), (-1210, 3670, 6305)), 3, 3, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0054 : BasePool := (.leaf ⟨((-4223, 5150,
    3214), (2050, 4895, -5150), (-5714, -2050, -4223)), 3, 3, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0055 : BasePool := (.node gPool3p69_pool69_part_0053
    gPool3p69_pool69_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0056 : BasePool := (.leaf ⟨((671, 5678,
    -4690), (6670, -2465, -2030), (-3122, -4046, -5345)), 1, 1, 2, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0057 : BasePool := (.leaf ⟨((5105, 2834,
    -4538), (-3170, 6655, 590), (4310, 1538, 5809)), 2, 5, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0058 : BasePool := (.node gPool3p69_pool69_part_0056
    gPool3p69_pool69_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0059 : BasePool := (.node gPool3p69_pool69_part_0055
    gPool3p69_pool69_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0060 : BasePool := (.node gPool3p69_pool69_part_0052
    gPool3p69_pool69_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0061 : BasePool := (.node gPool3p69_pool69_part_0045
    gPool3p69_pool69_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0062 : BasePool := (.node gPool3p69_pool69_part_0030
    gPool3p69_pool69_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0063 : BasePool := (.leaf ⟨((-2465, -5474, 4318), (4930,
    -4607, -3026), (4930, 1870, 5185)), 1, 5,
    0, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0064 : BasePool := (.leaf ⟨((-7135, -1546, -1178),
    (-1930,
    5105, 4990), (-230, 5122, -5329)), 2, 5, 16,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0065 : BasePool := (.node gPool3p69_pool69_part_0063
    gPool3p69_pool69_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0066 : BasePool := (.leaf ⟨((-7055, 2074, 782), (-170,
    2095,
    -7090), (-2210, -6782, -1951)), 2, 5,
    18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0067 : BasePool := (.leaf ⟨((-3295, 4790, -4570), (-4262,
    -5441, -2630), (-5066, 1462, 5185)), 1, 1, 9,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0068 : BasePool := (.node gPool3p69_pool69_part_0066
    gPool3p69_pool69_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0069 : BasePool := (.node gPool3p69_pool69_part_0065
    gPool3p69_pool69_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0070 : BasePool := (.leaf ⟨((-3617, -3190, -5606),
    (-6250,
    145, 3950), (-1594, 6670,
    -2767)), 3, 2, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0071 : BasePool := (.leaf ⟨((1105, -7310, -170), (2414,
    527,
    -6970), (6902, 986, 2465)), 1,
    1, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0072 : BasePool := (.node gPool3p69_pool69_part_0070
    gPool3p69_pool69_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0073 : BasePool := (.leaf ⟨((1485, 2676, -6732), (-4620,
    5643, 1224), (5580, 3960, 2805)), 0,
    5, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0074 : BasePool := (.leaf ⟨((1135, 4270, -5930), (7294,
    -1025, 658), (-442, -5950, -4369)), 1, 3, 5,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0075 : BasePool := (.node gPool3p69_pool69_part_0073
    gPool3p69_pool69_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0076 : BasePool := (.node gPool3p69_pool69_part_0072
    gPool3p69_pool69_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0077 : BasePool := (.node gPool3p69_pool69_part_0069
    gPool3p69_pool69_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0078 : BasePool := (.leaf ⟨((3905, 3890, -4930), (4510,
    -5777, -986), (-4370, -2486,
    -5423)), 1, 5, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0079 : BasePool := (.leaf ⟨((-5713, -4234, -2030),
    (-2234,
    5263, -4690), (4130, -3010,
    -5345)), 2, 1, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0080 : BasePool := (.node gPool3p69_pool69_part_0078
    gPool3p69_pool69_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0081 : BasePool := (.leaf ⟨((6895, 1310, -2330), (-2642,
    4319, -5390), (406, 5858,
    4495)), 3, 1, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0082 : BasePool := (.leaf ⟨((5825, 1798, -4186), (-4550,
    2639, -5198), (230, 6670, 3185)),
    3, 5, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0083 : BasePool := (.node gPool3p69_pool69_part_0081
    gPool3p69_pool69_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0084 : BasePool := (.node gPool3p69_pool69_part_0080
    gPool3p69_pool69_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0085 : BasePool := (.leaf ⟨((385, 7238, -1466), (-470,
    -1441, -7238), (-7370, 470,
    385)), 3, 5, 5, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0086 : BasePool := (.leaf ⟨((-7105, -290, 2030), (2050,
    -1183, 7006), (50, 7294, 1217)), 3,
    5, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0087 : BasePool := (.node gPool3p69_pool69_part_0085
    gPool3p69_pool69_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0088 : BasePool := (.leaf ⟨((2465, 170, -6970), (4118,
    -6001, 1310), (-5626, -4318, -2095)),
    1, 1, 2, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0089 : BasePool := (.leaf ⟨((-3425, 5230, -3950), (-4114,
    -5185, -3298), (-5102, 670, 5311)), 1, 3,
    8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0090 : BasePool := (.node gPool3p69_pool69_part_0088
    gPool3p69_pool69_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0091 : BasePool := (.node gPool3p69_pool69_part_0087
    gPool3p69_pool69_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0092 : BasePool := (.node gPool3p69_pool69_part_0084
    gPool3p69_pool69_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0093 : BasePool := (.node gPool3p69_pool69_part_0077
    gPool3p69_pool69_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0094 : BasePool := (.leaf ⟨((-175, -3230, 6650), (-1406,
    6545, 3142),
    (-7258, -1190, -769)), 3, 2, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0095 : BasePool := (.leaf ⟨((1327, -6370, 3514), (5950,
    -1105, -4250),
    (4186, 3590, 4927)), 3, 3, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0096 : BasePool := (.node gPool3p69_pool69_part_0094
    gPool3p69_pool69_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0097 : BasePool := (.leaf ⟨((-1441, -470, 7238), (7238,
    385,
    1466),
    (-470, 7370, 385)), 3, 3, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0098 : BasePool := (.leaf ⟨((3247, -4930, -4454), (4046,
    -2465, 5678), (-5270,
    -4930, 1615)), 3, 2, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0099 : BasePool := (.node gPool3p69_pool69_part_0097
    gPool3p69_pool69_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0100 : BasePool := (.node gPool3p69_pool69_part_0096
    gPool3p69_pool69_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0101 : BasePool := (.leaf ⟨((7105, -1270, -1610), (986,
    -2975, 6698),
    (-1798, -6650, -2689)), 3, 2, 5, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0102 : BasePool := (.leaf ⟨((-2161, 2270, 6698), (1198,
    -6785, 2686),
    (6970, 1870, 1615)), 1, 3, 4, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0103 : BasePool := (.node gPool3p69_pool69_part_0101
    gPool3p69_pool69_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0104 : BasePool := (.leaf ⟨((-1327, -2030, 6986), (-5390,
    -4495,
    -2330), (4886, -5510, -673)), 3, 3, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0105 : BasePool := (.leaf ⟨((-6815, -2842, 406), (-2030,
    4031,
    -5858), (2030, -5510, -4495)), 3, 6, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0106 : BasePool := (.node gPool3p69_pool69_part_0104
    gPool3p69_pool69_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0107 : BasePool := (.node gPool3p69_pool69_part_0103
    gPool3p69_pool69_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0108 : BasePool := (.node gPool3p69_pool69_part_0100
    gPool3p69_pool69_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0109 : BasePool := (.leaf ⟨((-6655, -2290,
    2270), (-2890, 6545, -1870), (-1430, -2570, -6785)), 1, 0, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0110 : BasePool := (.leaf ⟨((-4365, 5964,
    252), (-4620, -3573, 4536), (3780, 2520, 5835)), 0, 5, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0111 : BasePool := (.node gPool3p69_pool69_part_0109
    gPool3p69_pool69_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0112 : BasePool := (.leaf ⟨((5777, 4586,
    530), (4486, -5777, 1090), (1090, -530, -7295)), 1, 1, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0113 : BasePool := (.leaf ⟨((-5137, 4730, -2434),
    (-950, -4145, -6050), (-5234, -3890, 3487)), 1, 3, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0114 : BasePool := (.node gPool3p69_pool69_part_0112
    gPool3p69_pool69_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0115 : BasePool := (.node gPool3p69_pool69_part_0111
    gPool3p69_pool69_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0116 : BasePool := (.leaf ⟨((-6847,
    -754, 2690), (-2546, -1247, -6830), (1150, -7250, 895)), 1, 4, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0117 : BasePool := (.leaf ⟨((4495, -2330,
    -5390), (5510, -673, 4886), (-2030, -6986, 1327)), 1, 5, 5, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0118 : BasePool := (.node gPool3p69_pool69_part_0116
    gPool3p69_pool69_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0119 : BasePool := (.leaf ⟨((-5425,
    -274, 5018), (4270, -4145, 4390), (2650, 6118, 3199)), 1, 5, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0120 : BasePool := (.leaf ⟨((5615, -4522,
    1646), (2470, 4879, 4978), (-4130, -3230, 5215)), 1, 6, 2, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0121 : BasePool := (.node gPool3p69_pool69_part_0119
    gPool3p69_pool69_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0122 : BasePool := (.node gPool3p69_pool69_part_0118
    gPool3p69_pool69_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0123 : BasePool := (.node gPool3p69_pool69_part_0115
    gPool3p69_pool69_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0124 : BasePool := (.node gPool3p69_pool69_part_0108
    gPool3p69_pool69_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0125 : BasePool := (.node gPool3p69_pool69_part_0093
    gPool3p69_pool69_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0126 : BasePool := (.node gPool3p69_pool69_part_0062
    gPool3p69_pool69_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0127 : BasePool := (.leaf ⟨((-6545, -1190, -3230), (-470,
    7183, -1694), (3410, -1294,
    -6433)), 1, 6, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0128 : BasePool := (.leaf ⟨((4625, -2350, -5270), (3502,
    6511, 170), (4586, -2602, 5185)),
    2, 1, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0129 : BasePool := (.node gPool3p69_pool69_part_0127
    gPool3p69_pool69_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0130 : BasePool := (.leaf ⟨((-5599, -2182, -4310), (4730,
    -1135, -5570), (982, -6974,
    2255)), 2, 1, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0131 : BasePool := (.leaf ⟨((2975, -2650, -6230), (2822,
    6671, -1490), (6154, -1778,
    3695)), 2, 1, 17, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0132 : BasePool := (.node gPool3p69_pool69_part_0130
    gPool3p69_pool69_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0133 : BasePool := (.node gPool3p69_pool69_part_0129
    gPool3p69_pool69_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0134 : BasePool := (.leaf ⟨((-6847, -1150, -2546),
    (-2690,
    895, 6830),
    (-754, 7250, -1247)), 2, 2, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0135 : BasePool := (.leaf ⟨((5423, -2890, 4114), (-3190,
    -6655, -470), (3886,
    -1430, -6127)), 2, 2, 9, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0136 : BasePool := (.node gPool3p69_pool69_part_0134
    gPool3p69_pool69_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0137 : BasePool := (.leaf ⟨((-1825, 6770, 2350), (-2066,
    1825, -6862),
    (-6862, -2350, 1441)), 2, 3, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0138 : BasePool := (.leaf ⟨((-6767, 670, 2906), (-1010,
    -7295, -670), (2806,
    -1010, 6767)), 2, 3, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0139 : BasePool := (.node gPool3p69_pool69_part_0137
    gPool3p69_pool69_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0140 : BasePool := (.node gPool3p69_pool69_part_0136
    gPool3p69_pool69_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0141 : BasePool := (.node gPool3p69_pool69_part_0133
    gPool3p69_pool69_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0142 : BasePool := (.leaf ⟨((-5425, 1826, -4682), (-3230,
    -6545, 1190), (-3850, 2918, 5599)), 2, 5, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0143 : BasePool := (.leaf ⟨((-145, 3950, 6250), (4930,
    -4607,
    3026), (5510, 4226, -2543)), 2, 6, 7, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0144 : BasePool := (.node gPool3p69_pool69_part_0142
    gPool3p69_pool69_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0145 : BasePool := (.leaf ⟨((6785, 134, 2938), (1430,
    6305,
    -3590), (-2570, 3862, 5759)), 2, 6, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0146 : BasePool := (.leaf ⟨((-7055, -782, -2074), (2210,
    -1951,
    -6782), (170, -7090, 2095)), 2, 6, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0147 : BasePool := (.node gPool3p69_pool69_part_0145
    gPool3p69_pool69_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0148 : BasePool := (.node gPool3p69_pool69_part_0144
    gPool3p69_pool69_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0149 : BasePool := (.leaf ⟨((-3199, 6118, -2650),
    (-4390, -4145, -4270), (-5018, -274, 5425)), 3, 1, 6, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0150 : BasePool := (.leaf ⟨((5537, -4334, -2290),
    (-1666, -4913, 5270), (-4610, -3430, -4655)), 3, 1, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0151 : BasePool := (.node gPool3p69_pool69_part_0149
    gPool3p69_pool69_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0152 : BasePool := (.leaf ⟨((-2161, -2270,
    6698), (-1198, -6785, -2686), (6970, -1870, 1615)), 3, 3, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0153 : BasePool := (.leaf ⟨((6127, 470, 4114),
    (1430, 6655, -2890), (-3886, 3190, 5423)), 3, 3, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0154 : BasePool := (.node gPool3p69_pool69_part_0152
    gPool3p69_pool69_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0155 : BasePool := (.node gPool3p69_pool69_part_0151
    gPool3p69_pool69_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0156 : BasePool := (.node gPool3p69_pool69_part_0148
    gPool3p69_pool69_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0157 : BasePool := (.node gPool3p69_pool69_part_0141
    gPool3p69_pool69_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0158 : BasePool := (.leaf ⟨((-3953, -1090, 6154), (-2210,
    7055, -170), (-5846, -1930, -4097)), 3, 3, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0159 : BasePool := (.leaf ⟨((-5441, 2630, -4262), (1462,
    -5185, -5066), (-4790, -4570, 3295)), 3, 3, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0160 : BasePool := (.node gPool3p69_pool69_part_0158
    gPool3p69_pool69_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0161 : BasePool := (.leaf ⟨((1135, -4270, -5930), (-7294,
    -1025, -658), (-442, 5950, -4369)), 3, 3, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0162 : BasePool := (.leaf ⟨((6415, -1330, 3430), (994,
    7265,
    958), (-3542, -370, 6481)), 3, 3, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0163 : BasePool := (.node gPool3p69_pool69_part_0161
    gPool3p69_pool69_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0164 : BasePool := (.node gPool3p69_pool69_part_0160
    gPool3p69_pool69_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0165 : BasePool := (.leaf ⟨((-2927, 2570, 6286), (-1190,
    6545, -3230), (-6686, -2290, -2177)), 3, 3, 14,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0166 : BasePool := (.leaf ⟨((5423, 2890, -4114), (3190,
    -6655, -470), (-3886, -1430, -6127)), 3, 3, 16,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0167 : BasePool := (.node gPool3p69_pool69_part_0165
    gPool3p69_pool69_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0168 : BasePool := (.leaf ⟨((-6001, -3890, -1882), (782,
    -4145, 6074), (-4250, 4730, 3775)), 3, 3,
    17, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0169 : BasePool := (.leaf ⟨((2737, -6766, -1190), (3634,
    2513, -5930), (5830, 1610, 4255)), 3, 4, 7,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0170 : BasePool := (.node gPool3p69_pool69_part_0168
    gPool3p69_pool69_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0171 : BasePool := (.node gPool3p69_pool69_part_0167
    gPool3p69_pool69_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0172 : BasePool := (.node gPool3p69_pool69_part_0164
    gPool3p69_pool69_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0173 : BasePool := (.leaf ⟨((-3089, 6302, -2330), (-530,
    -2785, -6830), (-6698,
    -2686, 1615)), 3, 4, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0174 : BasePool := (.leaf ⟨((-527, 7286, 1150), (-986,
    1073,
    -7250), (-7310, -670,
    895)), 3, 4, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0175 : BasePool := (.node gPool3p69_pool69_part_0173
    gPool3p69_pool69_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0176 : BasePool := (.leaf ⟨((2975, -4022, -5446), (4250,
    -3521, 4922), (-5270,
    -5110, 895)), 3, 5, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0177 : BasePool := (.leaf ⟨((3505, -6358, -1406), (6490,
    3281, 1342), (-530, -1870,
    7135)), 3, 6, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0178 : BasePool := (.node gPool3p69_pool69_part_0176
    gPool3p69_pool69_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0179 : BasePool := (.node gPool3p69_pool69_part_0175
    gPool3p69_pool69_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0180 : BasePool := (.leaf ⟨((5729, -1190, 4522), (-1078,
    -7295, -554),
    (4550, -230, -5825)), 4, 2, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0181 : BasePool := (.leaf ⟨((-7201, -1490, -782), (418,
    1745, -7174), (1630,
    -7030, -1615)), 4, 3, 1, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0182 : BasePool := (.node gPool3p69_pool69_part_0180
    gPool3p69_pool69_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0183 : BasePool := (.leaf ⟨((-7201, -50, -1682), (-1282,
    -4625, 5626),
    (-1090, 5770, 4495)), 4, 3, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0184 : BasePool := (.leaf ⟨((3905, -3890, 4930), (-5458,
    769, 4930), (-3106,
    -6242, -2465)), 4, 4, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0185 : BasePool := (.node gPool3p69_pool69_part_0183
    gPool3p69_pool69_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0186 : BasePool := (.node gPool3p69_pool69_part_0182
    gPool3p69_pool69_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0187 : BasePool := (.node gPool3p69_pool69_part_0179
    gPool3p69_pool69_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0188 : BasePool := (.node gPool3p69_pool69_part_0172
    gPool3p69_pool69_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0189 : BasePool := (.node gPool3p69_pool69_part_0157
    gPool3p69_pool69_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0190 : BasePool := (.leaf ⟨((4625, 2350,
    -5270), (-3502, 6511, -170), (4586, 2602, 5185)), 4, 4, 4, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0191 : BasePool := (.leaf ⟨((3887, 5434, -3170),
    (-5066, 4913, 2210), (3730, 1010, 6305)), 4, 4, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0192 : BasePool := (.node gPool3p69_pool69_part_0190
    gPool3p69_pool69_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0193 : BasePool := (.leaf ⟨((-5473, 2914, 4030),
    (-2914, 2977, -6110), (-4030, -6110, -1055)), 4, 4, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0194 : BasePool := (.leaf ⟨((-1457, 7226, 590),
    (-26, -607, 7370), (7250, 1450, 145)), 4, 4, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0195 : BasePool := (.node gPool3p69_pool69_part_0193
    gPool3p69_pool69_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0196 : BasePool := (.node gPool3p69_pool69_part_0192
    gPool3p69_pool69_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0197 : BasePool := (.leaf ⟨((7105, -1798,
    986), (-1610, -2689, 6698), (-1270, -6650, -2975)), 4, 5, 1, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0198 : BasePool := (.leaf ⟨((-5375, -4894,
    1358), (4270, -5425, -2650), (2750, -1142, 6769)), 4, 5, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0199 : BasePool := (.node gPool3p69_pool69_part_0197
    gPool3p69_pool69_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0200 : BasePool := (.leaf ⟨((6385, 1370,
    3470), (2030, 4495, -5510), (-3130, 5710, 3505)), 4, 0, 12, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0201 : BasePool := (.leaf ⟨((6545, -2890,
    -1870), (682, -2849, 6790), (-3374, -6182, -2255)), 1, 1, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0202 : BasePool := (.node gPool3p69_pool69_part_0200
    gPool3p69_pool69_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0203 : BasePool := (.node gPool3p69_pool69_part_0199
    gPool3p69_pool69_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0204 : BasePool := (.node gPool3p69_pool69_part_0196
    gPool3p69_pool69_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0205 : BasePool := (.leaf ⟨((-5423, 3886, 3190), (-2686,
    1727, -6670), (-4250, -6050, 145)), 1, 1, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0206 : BasePool := (.leaf ⟨((4415, -1870, 5630), (-4846,
    -5185, 2078), (3422, -4930, -4321)), 1, 3, 2, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0207 : BasePool := (.node gPool3p69_pool69_part_0205
    gPool3p69_pool69_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0208 : BasePool := (.leaf ⟨((-5567, -2270, 4306), (-3170,
    6655, -590), (-3694, -2290, -5983)), 1, 3, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0209 : BasePool := (.leaf ⟨((-5215, 1670, 4970), (-5242,
    -1519, -4990), (-106, -7042, 2255)), 1, 4, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0210 : BasePool := (.node gPool3p69_pool69_part_0208
    gPool3p69_pool69_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0211 : BasePool := (.node gPool3p69_pool69_part_0207
    gPool3p69_pool69_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0212 : BasePool := (.leaf ⟨((-2095, -2074, 6782), (-170,
    -7055, -2210), (7090, -782, 1951)), 1, 6,
    2, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0213 : BasePool := (.leaf ⟨((-6385, -2182, 3026), (-3670,
    4751, -4318), (-670, -5230, -5185)), 1, 6, 4,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0214 : BasePool := (.node gPool3p69_pool69_part_0212
    gPool3p69_pool69_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0215 : BasePool := (.leaf ⟨((-4159, 6110, 238), (-2338,
    -1855, 6766), (5650, 3730, 2975)), 2, 2, 4,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0216 : BasePool := (.leaf ⟨((5809, -590, 4538), (-1538,
    6655, 2834), (-4310, -3170, 5105)), 2, 3, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0217 : BasePool := (.node gPool3p69_pool69_part_0215
    gPool3p69_pool69_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0218 : BasePool := (.node gPool3p69_pool69_part_0214
    gPool3p69_pool69_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0219 : BasePool := (.node gPool3p69_pool69_part_0211
    gPool3p69_pool69_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0220 : BasePool := (.node gPool3p69_pool69_part_0204
    gPool3p69_pool69_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0221 : BasePool := (.leaf ⟨((7265, 1094, -842), (-170,
    5185,
    5270), (1370, -5158,
    5119)), 2, 6, 12, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0222 : BasePool := (.leaf ⟨((2305, -5042, -4894), (-2210,
    4369, -5542), (6670, 3190,
    -145)), 2, 6, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0223 : BasePool := (.node gPool3p69_pool69_part_0221
    gPool3p69_pool69_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0224 : BasePool := (.leaf ⟨((-3745, 6374, -182), (-5270,
    -2975, 4250), (3590,
    2282, 6049)), 2, 6, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0225 : BasePool := (.leaf ⟨((6001, -3382, -2690), (-170,
    4415, -5930), (4318, 4874,
    3505)), 3, 1, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0226 : BasePool := (.node gPool3p69_pool69_part_0224
    gPool3p69_pool69_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0227 : BasePool := (.node gPool3p69_pool69_part_0223
    gPool3p69_pool69_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0228 : BasePool := (.leaf ⟨((4369, -5950, 442), (-4558,
    -2975, 5006),
    (-3850, -3230, -5425)), 3, 2, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0229 : BasePool := (.leaf ⟨((-5215, -2570, -4570), (3434,
    -6545, -238),
    (-3962, -2290, 5809)), 3, 2, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0230 : BasePool := (.node gPool3p69_pool69_part_0228
    gPool3p69_pool69_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0231 : BasePool := (.leaf ⟨((-5425, 274, 5018), (-4270,
    -4145,
    -4390), (2650, -6118, 3199)), 3, 6, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0232 : BasePool := (.leaf ⟨((4913, -1010, 5434), (2210,
    -6305,
    -3170), (5066, 3730, -3887)), 4, 2, 17, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0233 : BasePool := (.node gPool3p69_pool69_part_0231
    gPool3p69_pool69_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0234 : BasePool := (.node gPool3p69_pool69_part_0230
    gPool3p69_pool69_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0235 : BasePool := (.node gPool3p69_pool69_part_0227
    gPool3p69_pool69_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0236 : BasePool := (.leaf ⟨((-4031, 5858,
    2030), (5950, 2975, 3230), (1742, 3394, -6335)), 4, 4, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0237 : BasePool := (.leaf ⟨((-4577, -5614, 1490),
    (2114, -3377, -6230), (5410, -3430, 3695)), 4, 4, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0238 : BasePool := (.node gPool3p69_pool69_part_0236
    gPool3p69_pool69_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0239 : BasePool := (.leaf ⟨((2465, 5626,
    -4118), (-170, 4415, 5930), (6970, -1882, 1601)), 4, 6, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0240 : BasePool := (.leaf ⟨((5185, -2822,
    -4454), (4570, 5521, 1822), (2630, -4030, 5615)), 1, 6, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0241 : BasePool := (.node gPool3p69_pool69_part_0239
    gPool3p69_pool69_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0242 : BasePool := (.node gPool3p69_pool69_part_0238
    gPool3p69_pool69_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0243 : BasePool := (.leaf ⟨((-1855, -7150, 350), (6650,
    -1855, -2650), (2650, -350, 6895)), 1, 0, 7, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0244 : BasePool := (.leaf ⟨((-799, 6818, 2750), (5950,
    -1025, 4270), (4318, 2674, -5375)), 1, 1, 17, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0245 : BasePool := (.node gPool3p69_pool69_part_0243
    gPool3p69_pool69_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0246 : BasePool := (.leaf ⟨((7217, -1450, 706), (-1270,
    -7105, -1610), (994, 1450, -7183)), 2, 2, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0247 : BasePool := (.leaf ⟨((6305, 3170, -2210), (-3730,
    3887, -5066), (-1010, 5434, 4913)), 2, 6, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0248 : BasePool := (.node gPool3p69_pool69_part_0246
    gPool3p69_pool69_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0249 : BasePool := (.node gPool3p69_pool69_part_0245
    gPool3p69_pool69_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0250 : BasePool := (.node gPool3p69_pool69_part_0242
    gPool3p69_pool69_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0251 : BasePool := (.node gPool3p69_pool69_part_0235
    gPool3p69_pool69_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0252 : BasePool := (.node gPool3p69_pool69_part_0220
    gPool3p69_pool69_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0253 : BasePool := (.node gPool3p69_pool69_part_0189
    gPool3p69_pool69_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0254 : BasePool := (.node gPool3p69_pool69_part_0126
    gPool3p69_pool69_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0255 : BasePool := (.leaf ⟨((-1105, -4522, 5746), (-5110,
    -3679,
    -3878), (5230, -4550, -2575)), 2, 6, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0256 : BasePool := (.leaf ⟨((1135, 4730, -5570), (-2182,
    5599,
    4310), (6974, 982, 2255)), 3, 1, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0257 : BasePool := (.node gPool3p69_pool69_part_0255
    gPool3p69_pool69_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0258 : BasePool := (.leaf ⟨((-7391, 50, -238), (-238,
    -2975,
    6766), (-50, 6770, 2975)), 4, 2, 4, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0259 : BasePool := (.leaf ⟨((2305, 6442, -2806), (-4010,
    3631, 5042),
    (5770, -50, 4625)), 2, 6, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0260 : BasePool := (.node gPool3p69_pool69_part_0258
    gPool3p69_pool69_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0261 : BasePool := (.node gPool3p69_pool69_part_0257
    gPool3p69_pool69_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0262 : BasePool := (.leaf ⟨((-1055, -6110, 4030), (-6110,
    2977,
    2914), (-4030, -2914, -5473)), 1, 6, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0263 : BasePool := (.leaf ⟨((3295, 5878, 3046), (-5510,
    4321,
    -2378), (-3670, -1210, 6305)), 1, 6, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0264 : BasePool := (.node gPool3p69_pool69_part_0262
    gPool3p69_pool69_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0265 : BasePool := (.leaf ⟨((-5887, 1450, -4234), (2870,
    -4145, -5410), (-3434, -5950, 2737)), 3, 3, 14, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0266 : BasePool := (.leaf ⟨((-2465, 4930, -4930), (6070,
    -1055, -4090), (-3430, -5410, -3695)), 2, 0, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0267 : BasePool := (.node gPool3p69_pool69_part_0265
    gPool3p69_pool69_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0268 : BasePool := (.node gPool3p69_pool69_part_0264
    gPool3p69_pool69_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0269 : BasePool := (.node gPool3p69_pool69_part_0261
    gPool3p69_pool69_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0270 : BasePool := (.leaf ⟨((1485,
    -2676, 6732), (4620, 5643, 1224), (-5580, 3960, 2805)), 0, 5, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0271 : BasePool := (.leaf ⟨((2609, 890,
    -6862), (-6662, 2305, -2234), (1870, 6970, 1615)), 1, 3, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0272 : BasePool := (.node gPool3p69_pool69_part_0270
    gPool3p69_pool69_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0273 : BasePool := (.leaf ⟨((2465, 6902,
    986), (-6070, 2639, -3298), (-3430, 290, 6545)), 1, 5, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0274 : BasePool := (.leaf ⟨((7055, -1462, -1666),
    (890, 6959, -2338), (2030, 2030, 6815)), 1, 5, 12, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0275 : BasePool := (.node gPool3p69_pool69_part_0273
    gPool3p69_pool69_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0276 : BasePool := (.node gPool3p69_pool69_part_0272
    gPool3p69_pool69_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0277 : BasePool := (.leaf ⟨((-2095, 4118,
    5774), (-2410, 5249, -4618), (-6670, -3190, -145)), 1, 5, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0278 : BasePool := (.leaf ⟨((-145, 638, -7366),
    (-2290, -7009, -562), (-7030, 2270, 335)), 1, 5, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0279 : BasePool := (.node gPool3p69_pool69_part_0277
    gPool3p69_pool69_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0280 : BasePool := (.leaf ⟨((1343, 5174, 5110),
    (-7174, 1793, 70), (-1190, -4970, 5345)), 2, 1, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0281 : BasePool := (.leaf ⟨((-6001, 3890, 1882), (-782,
    -4145, 6074), (4250, 4730, 3775)), 2, 2, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0282 : BasePool := (.node gPool3p69_pool69_part_0280
    gPool3p69_pool69_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0283 : BasePool := (.node gPool3p69_pool69_part_0279
    gPool3p69_pool69_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0284 : BasePool := (.node gPool3p69_pool69_part_0276
    gPool3p69_pool69_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0285 : BasePool := (.node gPool3p69_pool69_part_0269
    gPool3p69_pool69_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0286 : BasePool := (.leaf ⟨((5345, -2030, -4690), (-4046,
    2465, -5678), (3122, 6670, 671)), 3, 2, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0287 : BasePool := (.leaf ⟨((-6161, -4030, 698), (2,
    -1265,
    -7286), (4090, -6070, 1055)), 4, 3, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0288 : BasePool := (.node gPool3p69_pool69_part_0286
    gPool3p69_pool69_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0289 : BasePool := (.leaf ⟨((4945, 2030, -5110), (5474,
    -2465, 4318), (-518, -6670, -3151)), 4, 3, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0290 : BasePool := (.leaf ⟨((-1457, 590, 7226), (-7250,
    -145, -1450), (26, -7370, 607)), 4, 3, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0291 : BasePool := (.node gPool3p69_pool69_part_0289
    gPool3p69_pool69_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0292 : BasePool := (.node gPool3p69_pool69_part_0288
    gPool3p69_pool69_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0293 : BasePool := (.leaf ⟨((-5105, 3170, 4310), (5150,
    1297, 5146), (1450, 6554, -3103)), 4, 5, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0294 : BasePool := (.leaf ⟨((2975, -6374, -2282), (5270,
    3745, -3590), (4250, -182, 6049)), 4, 5, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0295 : BasePool := (.node gPool3p69_pool69_part_0293
    gPool3p69_pool69_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0296 : BasePool := (.leaf ⟨((-5215, -5242, 106), (1670,
    -1519, 7042), (-4970, 4990, 2255)), 2, 6, 15, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0297 : BasePool := (.leaf ⟨((-1055, -4930, 5410), (370,
    5423, 5014), (-7310, 986, -527)), 3, 5, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0298 : BasePool := (.node gPool3p69_pool69_part_0296
    gPool3p69_pool69_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0299 : BasePool := (.node gPool3p69_pool69_part_0295
    gPool3p69_pool69_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0300 : BasePool := (.node gPool3p69_pool69_part_0292
    gPool3p69_pool69_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0301 : BasePool := (.leaf ⟨((-2975, 3230, -5950), (-5006,
    -5425, -442), (-4558, 3850, 4369)), 4, 3, 1,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0302 : BasePool := (.leaf ⟨((545, 2410, -6970), (-2630,
    6593, 2074), (6890, 2326, 1343)), 3, 5, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0303 : BasePool := (.node gPool3p69_pool69_part_0301
    gPool3p69_pool69_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0304 : BasePool := (.leaf ⟨((5345, 5110, -70), (4690,
    -4945,
    -2870), (-2030, 2030, -6815)), 3, 0, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0305 : BasePool := (.leaf ⟨((5185, 3026, 4318), (3970,
    1745,
    -5990), (-3470, 6518, -401)), 3, 5, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0306 : BasePool := (.node gPool3p69_pool69_part_0304
    gPool3p69_pool69_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0307 : BasePool := (.node gPool3p69_pool69_part_0303
    gPool3p69_pool69_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0308 : BasePool := (.leaf ⟨((6767, -2630, -1406), (1450,
    -145, 7250), (-2606, -6910, 383)), 4, 3, 8, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0309 : BasePool := (.leaf ⟨((-4607, -4930, 3026), (-3950,
    -145, -6250), (4226, -5510, -2543)), 4, 3, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0310 : BasePool := (.node gPool3p69_pool69_part_0308
    gPool3p69_pool69_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0311 : BasePool := (.leaf ⟨((-145, -638, 7366), (2290,
    -7009, -562), (7030, 2270, 335)), 4, 5, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0312 : BasePool := (.leaf ⟨((-5355, -4500, -2400),
    (-3060,
    51, 6732), (-4080, 5868, -1899)), 0, 6, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0313 : BasePool := (.node gPool3p69_pool69_part_0311
    gPool3p69_pool69_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0314 : BasePool := (.node gPool3p69_pool69_part_0310
    gPool3p69_pool69_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0315 : BasePool := (.node gPool3p69_pool69_part_0307
    gPool3p69_pool69_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0316 : BasePool := (.node gPool3p69_pool69_part_0300
    gPool3p69_pool69_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0317 : BasePool := (.node gPool3p69_pool69_part_0285
    gPool3p69_pool69_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0318 : BasePool := (.leaf ⟨((-5105, -3250, 4250), (5150,
    -4577, 2686), (1450,
    4814, 5423)), 4, 6, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0319 : BasePool := (.leaf ⟨((2785, -3674, 5782), (-3430,
    4655, 4610), (-5930, -4418,
    49)), 1, 6, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0320 : BasePool := (.node gPool3p69_pool69_part_0318
    gPool3p69_pool69_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0321 : BasePool := (.leaf ⟨((49, 5782, 4610), (5930,
    -2785,
    3430), (4418, 3674,
    -4655)), 2, 1, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0322 : BasePool := (.leaf ⟨((895, 7310, 670), (1150, 527,
    -7286), (-7250, 986, -1073)),
    3, 6, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0323 : BasePool := (.node gPool3p69_pool69_part_0321
    gPool3p69_pool69_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0324 : BasePool := (.node gPool3p69_pool69_part_0320
    gPool3p69_pool69_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0325 : BasePool := (.leaf ⟨((6385, -3670, -670), (2294,
    2815, 6442), (-2942, -5770,
    3569)), 4, 2, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0326 : BasePool := (.leaf ⟨((-3535, 2078, -6154), (-6370,
    -2479, 2822), (-1270, 6650,
    2975)), 1, 6, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0327 : BasePool := (.node gPool3p69_pool69_part_0325
    gPool3p69_pool69_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0328 : BasePool := (.leaf ⟨((145, -5510, -4930), (2290,
    -4655, 5270), (-7030,
    -1630, 1615)), 2, 0, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0329 : BasePool := (.leaf ⟨((-545, -6110, 4130), (2030,
    3857, 5974), (-7090, 1574,
    1393)), 2, 6, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0330 : BasePool := (.node gPool3p69_pool69_part_0328
    gPool3p69_pool69_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0331 : BasePool := (.node gPool3p69_pool69_part_0327
    gPool3p69_pool69_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0332 : BasePool := (.node gPool3p69_pool69_part_0324
    gPool3p69_pool69_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0333 : BasePool := (.leaf ⟨((3915, -1380, -6120), (348,
    -7155,
    1836), (-6264, -1260, -3723)), 0, 3, 1, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0334 : BasePool := (.leaf ⟨((463, 6034, -4250), (1666,
    4063,
    5950),
    (7190, -1330, -1105)), 1, 1, 4, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0335 : BasePool := (.node gPool3p69_pool69_part_0333
    gPool3p69_pool69_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0336 : BasePool := (.leaf ⟨((-4415, -5630, 1870), (3694,
    -785,
    6358), (-4642, 4730, 3281)), 1, 3, 1, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0337 : BasePool := (.leaf ⟨((-3953, -2210, -5846),
    (-1090,
    7055,
    -1930), (6154, -170, -4097)), 1, 3, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0338 : BasePool := (.node gPool3p69_pool69_part_0336
    gPool3p69_pool69_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0339 : BasePool := (.node gPool3p69_pool69_part_0335
    gPool3p69_pool69_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0340 : BasePool := (.leaf ⟨((-6895, 350, -2650),
    (1310, 6833, -2506), (2330, -2806, -6433)), 1, 5, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0341 : BasePool := (.leaf ⟨((-2255, 106, 7042),
    (-4970, 5215, -1670), (-4990, -5242, -1519)), 1, 6, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0342 : BasePool := (.node gPool3p69_pool69_part_0340
    gPool3p69_pool69_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0343 : BasePool := (.leaf ⟨((5455, -4838,
    1234), (790, 2641, 6862), (-4930, -4930, 2465)), 1, 6, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0344 : BasePool := (.leaf ⟨((-3617, -5606, -3190),
    (1594, 2767, -6670), (6250, -3950, -145)), 2, 1, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0345 : BasePool := (.node gPool3p69_pool69_part_0343
    gPool3p69_pool69_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0346 : BasePool := (.node gPool3p69_pool69_part_0342
    gPool3p69_pool69_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0347 : BasePool := (.node gPool3p69_pool69_part_0339
    gPool3p69_pool69_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0348 : BasePool := (.node gPool3p69_pool69_part_0332
    gPool3p69_pool69_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0349 : BasePool := (.leaf ⟨((3311, 6398, -1670), (5410,
    -3695, -3430), (-3802, 314, -6335)), 2, 1, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0350 : BasePool := (.leaf ⟨((1615, 6970, -1870), (6698,
    -2161, -2270), (-2686, -1198, -6785)), 2, 1, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0351 : BasePool := (.node gPool3p69_pool69_part_0349
    gPool3p69_pool69_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0352 : BasePool := (.leaf ⟨((-5759, -2570, -3862), (2938,
    -6785, 134), (-3590, -1430, 6305)), 2, 2, 5,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0353 : BasePool := (.leaf ⟨((4369, 5950, -442), (4558,
    -2975, 5006), (3850, -3230, -5425)), 2, 3, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0354 : BasePool := (.node gPool3p69_pool69_part_0352
    gPool3p69_pool69_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0355 : BasePool := (.node gPool3p69_pool69_part_0351
    gPool3p69_pool69_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0356 : BasePool := (.leaf ⟨((-5215, 2570, 4570), (-3434,
    -6545, -238), (3962, -2290, 5809)), 2, 3,
    7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0357 : BasePool := (.leaf ⟨((5345, 2030, 4690), (4046,
    2465,
    -5678), (-3122, 6670, 671)), 2, 3, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0358 : BasePool := (.node gPool3p69_pool69_part_0356
    gPool3p69_pool69_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0359 : BasePool := (.leaf ⟨((5185, 4114, -3298), (-3470,
    6145, 2210), (3970, -2, 6239)), 2, 5, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0360 : BasePool := (.leaf ⟨((5185, -3026, -4318), (-3970,
    1745, -5990), (3470, 6518, -401)), 2, 5, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0361 : BasePool := (.node gPool3p69_pool69_part_0359
    gPool3p69_pool69_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0362 : BasePool := (.node gPool3p69_pool69_part_0358
    gPool3p69_pool69_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0363 : BasePool := (.node gPool3p69_pool69_part_0355
    gPool3p69_pool69_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0364 : BasePool := (.leaf ⟨((-6335, -3746, 722), (-2030,
    4495, 5510), (-3230, 4522, -4879)),
    2, 5, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0365 : BasePool := (.leaf ⟨((6785, -2914, -398), (-2270,
    -5825, 3950), (-1870, -3502, -6239)), 2,
    6, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0366 : BasePool := (.node gPool3p69_pool69_part_0364
    gPool3p69_pool69_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0367 : BasePool := (.leaf ⟨((5215, 4970, -1670), (5062,
    -4159, 3430), (1366, -3562, -6335)),
    3, 1, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0368 : BasePool := (.leaf ⟨((-2465, -6670, -2030),
    (-5678,
    671, 4690), (-4046, 3122, -5345)), 3,
    1, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0369 : BasePool := (.node gPool3p69_pool69_part_0367
    gPool3p69_pool69_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0370 : BasePool := (.node gPool3p69_pool69_part_0366
    gPool3p69_pool69_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0371 : BasePool := (.leaf ⟨((-6671, 290, 3178), (-622,
    7105,
    -1954), (-3130, -2030,
    -6385)), 3, 3, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0372 : BasePool := (.leaf ⟨((-5137, -4730, -2434), (950,
    -4145, 6050), (-5234, 3890,
    3487)), 3, 3, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0373 : BasePool := (.node gPool3p69_pool69_part_0371
    gPool3p69_pool69_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0374 : BasePool := (.leaf ⟨((-5423, -3886, 3190), (-4114,
    6127, 470), (-2890,
    -1430, -6655)), 3, 4, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0375 : BasePool := (.leaf ⟨((-2735, 782, 6826), (3730,
    -6001, 2182), (5770, 4250,
    1825)), 3, 5, 2, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0376 : BasePool := (.node gPool3p69_pool69_part_0374
    gPool3p69_pool69_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0377 : BasePool := (.node gPool3p69_pool69_part_0373
    gPool3p69_pool69_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0378 : BasePool := (.node gPool3p69_pool69_part_0370
    gPool3p69_pool69_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0379 : BasePool := (.node gPool3p69_pool69_part_0363
    gPool3p69_pool69_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0380 : BasePool := (.node gPool3p69_pool69_part_0348
    gPool3p69_pool69_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0381 : BasePool := (.node gPool3p69_pool69_part_0317
    gPool3p69_pool69_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0382 : BasePool := (.leaf ⟨((2975, 5386,
    -4102), (5270, -4655, -2290), (-4250, -2002, -5711)), 3, 5, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0383 : BasePool := (.leaf ⟨((-6529, -590,
    -3422), (3422, 145, -6554), (590, -7370, 145)), 4, 2, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0384 : BasePool := (.node gPool3p69_pool69_part_0382
    gPool3p69_pool69_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0385 : BasePool := (.leaf ⟨((-3295, -6530,
    1090), (-2206, -65, -7058), (6242, -3470, -1919)), 4, 2, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0386 : BasePool := (.leaf ⟨((-97, -7154, 1870),
    (-6754, 847, 2890), (-3010, -1670, -6545)), 4, 4, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0387 : BasePool := (.node gPool3p69_pool69_part_0385
    gPool3p69_pool69_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0388 : BasePool := (.node gPool3p69_pool69_part_0384
    gPool3p69_pool69_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0389 : BasePool := (.leaf ⟨((1297,
    6554, 3170), (5146, -3103, 4310), (5150, 1450, -5105)), 4, 4, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0390 : BasePool := (.leaf ⟨((-5375, -4318,
    -2674), (2750, 799, -6818), (4270, -5950, 1025)), 4, 5, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0391 : BasePool := (.node gPool3p69_pool69_part_0389
    gPool3p69_pool69_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0392 : BasePool := (.leaf ⟨((545, 7090,
    -2030), (4130, 1393, 5974), (6110, -1574, -3857)), 4, 5, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0393 : BasePool := (.leaf ⟨((-3905, -3106,
    -5458), (4930, 2465, -4930), (3890, -6242, 769)), 4, 5, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0394 : BasePool := (.node gPool3p69_pool69_part_0392
    gPool3p69_pool69_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0395 : BasePool := (.node gPool3p69_pool69_part_0391
    gPool3p69_pool69_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0396 : BasePool := (.node gPool3p69_pool69_part_0388
    gPool3p69_pool69_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0397 : BasePool := (.leaf ⟨((5105, 5350, -50), (-1930,
    1777,
    -6914), (-4990, 4786, 2623)), 4, 5, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0398 : BasePool := (.leaf ⟨((-6545, 3230, 1190), (-3410,
    -6433, -1294), (470, -1694, 7183)), 4, 5, 14, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0399 : BasePool := (.node gPool3p69_pool69_part_0397
    gPool3p69_pool69_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0400 : BasePool := (.leaf ⟨((-7295, 926, 782), (-670,
    895,
    -7310), (-1010, -7282, -799)), 4, 6, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0401 : BasePool := (.leaf ⟨((-5425, -1826, -4682), (3230,
    -6545, -1190), (-3850, -2918, 5599)), 4, 6, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0402 : BasePool := (.node gPool3p69_pool69_part_0400
    gPool3p69_pool69_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0403 : BasePool := (.node gPool3p69_pool69_part_0399
    gPool3p69_pool69_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0404 : BasePool := (.leaf ⟨((2785, 3674, -5782), (3430,
    4655, 4610), (5930, -4418, 49)), 4, 6, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0405 : BasePool := (.leaf ⟨((1855, 5510, -4570), (-6910,
    145, -2630), (-1870, 4930, 5185)), 4, 0, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0406 : BasePool := (.node gPool3p69_pool69_part_0404
    gPool3p69_pool69_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0407 : BasePool := (.leaf ⟨((5665, -1870, 4370), (-4066,
    1615, 5962), (-2462, -6970, 209)), 4, 2, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0408 : BasePool := (.leaf ⟨((4417, 5930, -106), (2650,
    -1855, 6650), (5306, -4010, -3233)), 4, 3, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0409 : BasePool := (.node gPool3p69_pool69_part_0407
    gPool3p69_pool69_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0410 : BasePool := (.node gPool3p69_pool69_part_0406
    gPool3p69_pool69_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0411 : BasePool := (.node gPool3p69_pool69_part_0403
    gPool3p69_pool69_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0412 : BasePool := (.node gPool3p69_pool69_part_0396
    gPool3p69_pool69_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0413 : BasePool := (.leaf ⟨((2691, 1512, -6720), (-1512,
    -6909, -2160), (-6720, 2160,
    -2205)), 0, 4, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0414 : BasePool := (.leaf ⟨((-2177, 6686, -2290), (-6286,
    -2927, -2570), (-3230, 1190,
    6545)), 4, 4, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0415 : BasePool := (.node gPool3p69_pool69_part_0413
    gPool3p69_pool69_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0416 : BasePool := (.leaf ⟨((6145, -4102, 314), (3290,
    4561,
    -4802), (2470, 4130,
    5615)), 4, 5, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0417 : BasePool := (.leaf ⟨((-4415, -3694, -4642),
    (-5630,
    785, 4730), (-1870, 6358,
    -3281)), 4, 5, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0418 : BasePool := (.node gPool3p69_pool69_part_0416
    gPool3p69_pool69_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0419 : BasePool := (.node gPool3p69_pool69_part_0415
    gPool3p69_pool69_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0420 : BasePool := (.leaf ⟨((4655, -5590, 1330), (5510,
    3857, -3074),
    (1630, 2926, 6593)), 2, 5, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0421 : BasePool := (.leaf ⟨((-4255, 4510, 4030), (-5630,
    -1153, -4654),
    (-2210, -5746, 4097)), 4, 5, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0422 : BasePool := (.node gPool3p69_pool69_part_0420
    gPool3p69_pool69_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0423 : BasePool := (.leaf ⟨((-4369, -5930, 658), (442,
    -1135,
    -7294), (5950, -4270, 1025)), 4, 2, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0424 : BasePool := (.leaf ⟨((-97, -7390, 254), (7250,
    -145,
    -1450),
    (1454, 230, 7247)), 1, 2, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0425 : BasePool := (.node gPool3p69_pool69_part_0423
    gPool3p69_pool69_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0426 : BasePool := (.node gPool3p69_pool69_part_0422
    gPool3p69_pool69_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0427 : BasePool := (.node gPool3p69_pool69_part_0419
    gPool3p69_pool69_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0428 : BasePool := (.leaf ⟨((-6511, 3170, -1498),
    (3298, 4465, -4886), (-1190, -4970, -5345)), 1, 2, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0429 : BasePool := (.leaf ⟨((-5105, -4250, 3250),
    (-1450, 5423, 4814), (-5150, 2686, -4577)), 1, 5, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0430 : BasePool := (.node gPool3p69_pool69_part_0428
    gPool3p69_pool69_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0431 : BasePool := (.leaf ⟨((1615, 7174, -782),
    (-5270, 625, -5150), (-4930, 1682, 5249)), 1, 6, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0432 : BasePool := (.leaf ⟨((1153, 4510, -5746), (5630,
    -4255, -2210), (-4654, -4030, -4097)), 2, 2, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0433 : BasePool := (.node gPool3p69_pool69_part_0431
    gPool3p69_pool69_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0434 : BasePool := (.node gPool3p69_pool69_part_0430
    gPool3p69_pool69_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0435 : BasePool := (.leaf ⟨((6767, 2630,
    -1406), (-1450, -145, -7250), (-2606, 6910, 383)), 2, 3, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0436 : BasePool := (.leaf ⟨((3905, 5822, -2354),
    (4510, -671, 5822), (4370, -4510, -3905)), 2, 5, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0437 : BasePool := (.node gPool3p69_pool69_part_0435
    gPool3p69_pool69_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0438 : BasePool := (.leaf ⟨((145, -4930, -5510),
    (-7106, -1615, 1258), (-2042, 5270, -4769)), 3, 3, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0439 : BasePool := (.leaf ⟨((-6545, -3298, 986), (290,
    -2639, -6902), (3430, -6070, 2465)), 4, 5, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0440 : BasePool := (.node gPool3p69_pool69_part_0438
    gPool3p69_pool69_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0441 : BasePool := (.node gPool3p69_pool69_part_0437
    gPool3p69_pool69_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0442 : BasePool := (.node gPool3p69_pool69_part_0434
    gPool3p69_pool69_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0443 : BasePool := (.node gPool3p69_pool69_part_0427
    gPool3p69_pool69_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0444 : BasePool := (.node gPool3p69_pool69_part_0412
    gPool3p69_pool69_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0445 : BasePool := (.leaf ⟨((-5105, 4250, -3250), (1450,
    5423, 4814), (5150, 2686, -4577)), 4, 5, 3, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0446 : BasePool := (.leaf ⟨((6959, 2030, 1462), (-2338,
    6815, 1666), (-890, -2030, 7055)), 2, 2, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0447 : BasePool := (.node gPool3p69_pool69_part_0445
    gPool3p69_pool69_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0448 : BasePool := (.leaf ⟨((4913, 1010, 5434), (-2210,
    -6305, 3170), (5066, -3730, -3887)), 2, 2, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0449 : BasePool := (.leaf ⟨((5825, 2546, 3778), (2270,
    3695,
    -5990), (-3950, 5878, 2129)), 2, 5, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0450 : BasePool := (.node gPool3p69_pool69_part_0448
    gPool3p69_pool69_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0451 : BasePool := (.node gPool3p69_pool69_part_0447
    gPool3p69_pool69_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0452 : BasePool := (.leaf ⟨((-2595, -3240, 6120), (6120,
    -4131, 408), (3240, 5208, 4131)), 0, 6, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0453 : BasePool := (.leaf ⟨((2785, -6302, 2686), (530,
    3089,
    6698), (-6830, -2330, 1615)), 1, 6, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0454 : BasePool := (.node gPool3p69_pool69_part_0452
    gPool3p69_pool69_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0455 : BasePool := (.leaf ⟨((4945, -2030, -5110), (-5474,
    -2465, -4318), (-518, 6670, -3151)), 2, 3, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0456 : BasePool := (.leaf ⟨((385, -1466, 7238), (-7370,
    385,
    470), (-470, -7238, -1441)), 2, 6, 5, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0457 : BasePool := (.node gPool3p69_pool69_part_0455
    gPool3p69_pool69_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0458 : BasePool := (.node gPool3p69_pool69_part_0454
    gPool3p69_pool69_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0459 : BasePool := (.node gPool3p69_pool69_part_0451
    gPool3p69_pool69_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0460 : BasePool := (.leaf ⟨((1615, -6970, -1870), (4454,
    -545, 5878), (-5678, -2410, 4079)), 4, 3, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0461 : BasePool := (.leaf ⟨((6385, 1286, -3502), (1370,
    -7265, -170), (-3470, -502, -6511)), 4, 5, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0462 : BasePool := (.node gPool3p69_pool69_part_0460
    gPool3p69_pool69_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0463 : BasePool := (.leaf ⟨((1539, 6840, -2352), (1080,
    -2595, -6840), (-7152, 1080, -1539)), 0, 3, 6,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0464 : BasePool := (.leaf ⟨((5185, 670, -5230), (-5270,
    895,
    -5110), (170, 7310, 1105)), 2, 0, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0465 : BasePool := (.node gPool3p69_pool69_part_0463
    gPool3p69_pool69_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0466 : BasePool := (.node gPool3p69_pool69_part_0462
    gPool3p69_pool69_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0467 : BasePool := (.leaf ⟨((4831, 3058, 4690), (-5410,
    4145, 2870), (-1442, -5306, 4945)), 1, 1,
    8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0468 : BasePool := (.leaf ⟨((-5215, -370, -5230), (4798,
    -3311, -4550), (-2114, -6602, 2575)), 1, 1, 11,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0469 : BasePool := (.node gPool3p69_pool69_part_0467
    gPool3p69_pool69_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0470 : BasePool := (.leaf ⟨((-3505, -2326, 6082), (3130,
    5455, 3890), (-5710, 4418, -1601)), 2, 5,
    14, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0471 : BasePool := (.leaf ⟨((-7055, -506, -2158), (-170,
    -7055, 2210), (-2210, 2158, 6719)), 2, 5, 17,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0472 : BasePool := (.node gPool3p69_pool69_part_0470
    gPool3p69_pool69_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0473 : BasePool := (.node gPool3p69_pool69_part_0469
    gPool3p69_pool69_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0474 : BasePool := (.node gPool3p69_pool69_part_0466
    gPool3p69_pool69_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0475 : BasePool := (.node gPool3p69_pool69_part_0459
    gPool3p69_pool69_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0476 : BasePool := (.leaf ⟨((-6385, 2182, 3026), (3670,
    4751, 4318), (-670,
    5230, -5185)), 3, 5, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0477 : BasePool := (.leaf ⟨((-5215, 370, 5230), (-4798,
    -3311, -4550), (2114, -6602,
    2575)), 4, 4, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0478 : BasePool := (.node gPool3p69_pool69_part_0476
    gPool3p69_pool69_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0479 : BasePool := (.leaf ⟨((6607, -1370, 3026), (3190,
    4495, -4930), (-926, 5710,
    4607)), 2, 2, 1, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0480 : BasePool := (.leaf ⟨((-5215, 1646, 4978), (-4130,
    -5615, -2470), (3230, -4522,
    4879)), 2, 5, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0481 : BasePool := (.node gPool3p69_pool69_part_0479
    gPool3p69_pool69_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0482 : BasePool := (.node gPool3p69_pool69_part_0478
    gPool3p69_pool69_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0483 : BasePool := (.leaf ⟨((5105, -5350, -50), (5150,
    4895,
    2050), (-1450,
    -1450, 7105)), 2, 0, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0484 : BasePool := (.leaf ⟨((7055, -1870, -1190), (-1930,
    -7135, -230), (-1090, 530,
    -7295)), 2, 0, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0485 : BasePool := (.node gPool3p69_pool69_part_0483
    gPool3p69_pool69_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0486 : BasePool := (.leaf ⟨((-1073, -314, -7310), (986,
    -7327, 170), (-7250,
    -950, 1105)), 1, 1, 4, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0487 : BasePool := (.leaf ⟨((-6161, 4030, -698), (-2,
    -1265,
    -7286), (-4090, -6070,
    1055)), 1, 2, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0488 : BasePool := (.node gPool3p69_pool69_part_0486
    gPool3p69_pool69_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0489 : BasePool := (.node gPool3p69_pool69_part_0485
    gPool3p69_pool69_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0490 : BasePool := (.node gPool3p69_pool69_part_0482
    gPool3p69_pool69_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0491 : BasePool := (.leaf ⟨((6433, -3230, -1694), (-3410,
    -6545,
    -470), (-1294, 1190, -7183)), 1, 3, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0492 : BasePool := (.leaf ⟨((-5887, -3034, 3290), (-4234,
    5537,
    -2470), (-1450, -3850, -6145)), 1, 4, 8, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0493 : BasePool := (.node gPool3p69_pool69_part_0491
    gPool3p69_pool69_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0494 : BasePool := (.leaf ⟨((7295, 1190, 230), (230,
    -2737,
    6866), (1190, -6766, -2737)), 1, 6, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0495 : BasePool := (.leaf ⟨((3103, -3746, 5570), (754,
    -5903, -4390),
    (6670, 2410, -2095)), 2, 1, 8, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0496 : BasePool := (.node gPool3p69_pool69_part_0494
    gPool3p69_pool69_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0497 : BasePool := (.node gPool3p69_pool69_part_0493
    gPool3p69_pool69_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0498 : BasePool := (.leaf ⟨((-5279, -4922, 1610), (1610,
    -3745, -6170), (4922, -4054, 3745)), 2, 1, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0499 : BasePool := (.leaf ⟨((7055, 890, -2030), (-1462,
    6959,
    -2030), (1666, 2338, 6815)), 2, 1, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0500 : BasePool := (.node gPool3p69_pool69_part_0498
    gPool3p69_pool69_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0501 : BasePool := (.leaf ⟨((-1265, 4030, -6070), (-6994,
    1055, 2158), (2042, 6110, 3631)), 2, 2, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0502 : BasePool := (.leaf ⟨((1199, -5650, 4618), (7282,
    625,
    -1126), (470, 4730, 5665)), 2, 3, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0503 : BasePool := (.node gPool3p69_pool69_part_0501
    gPool3p69_pool69_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0504 : BasePool := (.node gPool3p69_pool69_part_0500
    gPool3p69_pool69_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0505 : BasePool := (.node gPool3p69_pool69_part_0497
    gPool3p69_pool69_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0506 : BasePool := (.node gPool3p69_pool69_part_0490
    gPool3p69_pool69_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0507 : BasePool := (.node gPool3p69_pool69_part_0475
    gPool3p69_pool69_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0508 : BasePool := (.node gPool3p69_pool69_part_0444
    gPool3p69_pool69_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0509 : BasePool := (.node gPool3p69_pool69_part_0381
    gPool3p69_pool69_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p69_pool69_part_0510 : BasePool := (.node gPool3p69_pool69_part_0254
    gPool3p69_pool69_part_0509)

/-- Generated certificate root. -/
noncomputable def pool69 : BasePool := gPool3p69_pool69_part_0510

theorem pool69_ok : poolValid 17 29 dirs17 dirs29 pool69 = true := by
  decide +kernel

end Sun273568.Quad.Geo3
