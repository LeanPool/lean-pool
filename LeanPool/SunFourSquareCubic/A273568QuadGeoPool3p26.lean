/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable3

/-! # Quad Geo Pool3p26 -/

@[expose] public section

namespace Sun273568.Quad.Geo3
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool26` for the quad geo pool3p26 case. -/
noncomputable abbrev gPool3p26_pool26_part_0000 : BasePool := (.leaf ⟨((4655, -5386, -2002), (-5270,
    -2975, -4250), (2290, 4102, -5711)), 1, 6, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0001 : BasePool := (.leaf ⟨((-2975, -6698, -986), (6650,
    -2689, -1798), (1270, -1610, 7105)), 1, 6, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0002 : BasePool := (.node gPool3p26_pool26_part_0000
    gPool3p26_pool26_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0003 : BasePool := (.leaf ⟨((-6545, 238, -3434),
    (3410, -559, -6538), (-470, -7370, 385)), 1, 6, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0004 : BasePool := (.leaf ⟨((1105, 6694, -2942), (-6970,
    65, -2470), (-2210, 3142, 6319)), 1, 6, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0005 : BasePool := (.node gPool3p26_pool26_part_0003
    gPool3p26_pool26_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0006 : BasePool := (.node gPool3p26_pool26_part_0002
    gPool3p26_pool26_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0007 : BasePool := (.leaf ⟨((-7055, 2074, -782),
    (-170, 2095, 7090), (2210, 6782, -1951)), 1, 6, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0008 : BasePool := (.leaf ⟨((-4193, -5974, 1190),
    (-6026, 3857, -1870), (890, -2030, -7055)), 4, 1, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0009 : BasePool := (.node gPool3p26_pool26_part_0007
    gPool3p26_pool26_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0010 : BasePool := (.leaf ⟨((6511, -3502, 170),
    (2350, 4625, 5270), (-2602, -4586, 5185)), 4, 1, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0011 : BasePool := (.leaf ⟨((-2177, -6286, 3230),
    (-6686, 2927, 1190), (-2290, -2570, -6545)), 4, 1, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0012 : BasePool := (.node gPool3p26_pool26_part_0010
    gPool3p26_pool26_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0013 : BasePool := (.node gPool3p26_pool26_part_0009
    gPool3p26_pool26_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0014 : BasePool := (.node gPool3p26_pool26_part_0006
    gPool3p26_pool26_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0015 : BasePool := (.leaf ⟨((5665, 4370, -1870), (-2462,
    209, -6970), (-4066, 5962, 1615)), 4, 1, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0016 : BasePool := (.leaf ⟨((4577, -4814, 3250), (2686,
    5423, 4250), (-5150, -1450, 5105)), 4, 1, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0017 : BasePool := (.node gPool3p26_pool26_part_0015
    gPool3p26_pool26_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0018 : BasePool := (.leaf ⟨((6511, -3502, 170), (3470,
    6385,
    -1370), (502, 1286, 7265)), 4, 1, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0019 : BasePool := (.leaf ⟨((-671,
    3122, -6670), (4690, 5345, 2030), (5678, -4046, -2465)), 4, 1, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0020 : BasePool := (.node gPool3p26_pool26_part_0018
    gPool3p26_pool26_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0021 : BasePool := (.node gPool3p26_pool26_part_0017
    gPool3p26_pool26_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0022 : BasePool := (.leaf ⟨((-2641, 6862, 790), (4930,
    2465,
    -4930), (-4838, -1234, -5455)), 4, 1, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0023 : BasePool := (.leaf ⟨((-1121, 7022, 2030), (-7090,
    -545, -2030), (-1778, -2254, 6815)), 4, 1, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0024 : BasePool := (.node gPool3p26_pool26_part_0022
    gPool3p26_pool26_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0025 : BasePool := (.leaf ⟨((3983, -1406, 6070), (-94,
    -7217, -1610), (6230, 790, -3905)), 4, 1, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0026 : BasePool := (.leaf ⟨((-4319, 5858, 1310), (-5390,
    -4495, 2330), (2642, 406, 6895)), 4, 1, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0027 : BasePool := (.node gPool3p26_pool26_part_0025
    gPool3p26_pool26_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0028 : BasePool := (.node gPool3p26_pool26_part_0024
    gPool3p26_pool26_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0029 : BasePool := (.node gPool3p26_pool26_part_0021
    gPool3p26_pool26_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0030 : BasePool := (.node gPool3p26_pool26_part_0014
    gPool3p26_pool26_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0031 : BasePool := (.leaf ⟨((-6161, 2, -4090), (4030,
    1265,
    -6070), (698, -7286, -1055)), 4,
    1, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0032 : BasePool := (.leaf ⟨((-1297, -3890, 6154), (-7090,
    2095, -170), (-1654, -5930, -4097)), 4, 2,
    1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0033 : BasePool := (.node gPool3p26_pool26_part_0031
    gPool3p26_pool26_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0034 : BasePool := (.leaf ⟨((2975, -3230, 5950), (-2974,
    5215, 4318), (-6082, -4130, 799)), 4, 2,
    1, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0035 : BasePool := (.leaf ⟨((-5455, 3130, -3890), (-2326,
    3505, 6082), (4418, 5710, -1601)), 4, 2, 11,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0036 : BasePool := (.node gPool3p26_pool26_part_0034
    gPool3p26_pool26_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0037 : BasePool := (.node gPool3p26_pool26_part_0033
    gPool3p26_pool26_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0038 : BasePool := (.leaf ⟨((4033, 4730, -4006), (5990,
    -1745, 3970), (1594, -5410, -4783)),
    4, 2, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0039 : BasePool := (.leaf ⟨((-2255, 4970, -4990), (-106,
    5215, 5242), (7042, 1670, -1519)), 4, 2,
    12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0040 : BasePool := (.node gPool3p26_pool26_part_0038
    gPool3p26_pool26_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0041 : BasePool := (.leaf ⟨((5375, 4270, -2750), (-4894,
    5425, -1142), (1358, 2650, 6769)), 4, 2,
    12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0042 : BasePool := (.leaf ⟨((4145, -2870, 5410), (5306,
    4945, -1442), (-3058, 4690, 4831)), 4, 2, 13,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0043 : BasePool := (.node gPool3p26_pool26_part_0041
    gPool3p26_pool26_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0044 : BasePool := (.node gPool3p26_pool26_part_0040
    gPool3p26_pool26_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0045 : BasePool := (.node gPool3p26_pool26_part_0037
    gPool3p26_pool26_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0046 : BasePool := (.leaf ⟨((4769, -5510, 1258), (-2042,
    -145, 7106), (-5270, -4930,
    -1615)), 4, 3, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0047 : BasePool := (.leaf ⟨((-1601, -5710, 4418), (6082,
    -3505, -2326), (3890, 3130,
    5455)), 4, 3, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0048 : BasePool := (.node gPool3p26_pool26_part_0046
    gPool3p26_pool26_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0049 : BasePool := (.leaf ⟨((-1247, 7250, -754), (6830,
    895,
    -2690), (-2546, -1150,
    -6847)), 4, 3, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0050 : BasePool := (.leaf ⟨((-1297, -5150, 5146), (-3170,
    5105, 4310), (-6554, -1450,
    -3103)), 4, 3, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0051 : BasePool := (.node gPool3p26_pool26_part_0049
    gPool3p26_pool26_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0052 : BasePool := (.node gPool3p26_pool26_part_0048
    gPool3p26_pool26_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0053 : BasePool := (.leaf ⟨((3137, 4990, -4466), (6370,
    -3745, 290),
    (-2066, -3970, -5887)), 4, 3, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0054 : BasePool := (.leaf ⟨((6481, -370, 3542), (-958,
    -7265, 994), (3430,
    -1330, -6415)), 4, 3, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0055 : BasePool := (.node gPool3p26_pool26_part_0053
    gPool3p26_pool26_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0056 : BasePool := (.leaf ⟨((-3409, -6230, 2062), (-4262,
    335, -6034),
    (4990, -3970, -3745)), 4, 3, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0057 : BasePool := (.leaf ⟨((1519, 5858, 4250), (2590,
    -4495, 5270), (6758,
    406, -2975)), 4, 4, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0058 : BasePool := (.node gPool3p26_pool26_part_0056
    gPool3p26_pool26_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0059 : BasePool := (.node gPool3p26_pool26_part_0055
    gPool3p26_pool26_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0060 : BasePool := (.node gPool3p26_pool26_part_0052
    gPool3p26_pool26_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0061 : BasePool := (.node gPool3p26_pool26_part_0045
    gPool3p26_pool26_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0062 : BasePool := (.node gPool3p26_pool26_part_0030
    gPool3p26_pool26_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0063 : BasePool := (.leaf ⟨((-5663, 3434,
    3290), (-2134, 2737, -6530), (-4250, -5950, -1105)), 4, 4, 3, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0064 : BasePool := (.leaf ⟨((-497, 6446,
    3590), (-4046, -3247, 5270), (6170, -1610, 3745)), 4, 4, 5, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0065 : BasePool := (.node gPool3p26_pool26_part_0063
    gPool3p26_pool26_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0066 : BasePool := (.leaf ⟨((-1183,
    7294, -290), (-7006, -1217, -2030), (-2050, -50, 7105)), 4, 4, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0067 : BasePool := (.leaf ⟨((2735, 5770,
    3730), (2662, -4591, 5150), (6334, -562, -3775)), 4, 4, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0068 : BasePool := (.node gPool3p26_pool26_part_0066
    gPool3p26_pool26_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0069 : BasePool := (.node gPool3p26_pool26_part_0065
    gPool3p26_pool26_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0070 : BasePool := (.leaf ⟨((1601, -4118, -5930), (-6970,
    -2465, -170), (-1882, 5626, -4415)), 4, 4, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0071 : BasePool := (.leaf ⟨((-1919, 6242, 3470), (1090,
    -3295, 6530), (7058, 2206, -65)), 4, 4, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0072 : BasePool := (.node gPool3p26_pool26_part_0070
    gPool3p26_pool26_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0073 : BasePool := (.leaf ⟨((5185, -4930, -1870), (-5182,
    -5249, -530), (-974, 1682, -7135)), 4, 4, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0074 : BasePool := (.leaf ⟨((-4927, 4186, -3590), (-3514,
    1327, 6370), (4250, 5950, 1105)), 4, 4, 16, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0075 : BasePool := (.node gPool3p26_pool26_part_0073
    gPool3p26_pool26_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0076 : BasePool := (.node gPool3p26_pool26_part_0072
    gPool3p26_pool26_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0077 : BasePool := (.node gPool3p26_pool26_part_0069
    gPool3p26_pool26_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0078 : BasePool := (.leaf ⟨((5185, -5230, -670), (-4318,
    -4751, 3670), (-3026, -2182, -6385)), 4,
    4, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0079 : BasePool := (.leaf ⟨((2465, 3130, -6230), (6902,
    -161, 2650), (986, -6698, -2975)), 4, 4, 17,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0080 : BasePool := (.node gPool3p26_pool26_part_0078
    gPool3p26_pool26_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0081 : BasePool := (.leaf ⟨((2975, 2650, -6230), (-2822,
    6671, 1490), (6154, 1778, 3695)), 4, 4, 18,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0082 : BasePool := (.leaf ⟨((7105, -1798, 986), (1190,
    6511,
    3298), (-1670, -3010, 6545)), 4, 5, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0083 : BasePool := (.node gPool3p26_pool26_part_0081
    gPool3p26_pool26_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0084 : BasePool := (.node gPool3p26_pool26_part_0080
    gPool3p26_pool26_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0085 : BasePool := (.leaf ⟨((1135, -7294, -442), (4270,
    1025, -5950), (5930, 658, 4369)), 4, 5, 1,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0086 : BasePool := (.leaf ⟨((625, -7306, -958), (4730,
    1135,
    -5570), (5650, -142, 4769)), 4, 5, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0087 : BasePool := (.node gPool3p26_pool26_part_0085
    gPool3p26_pool26_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0088 : BasePool := (.leaf ⟨((3905, -1610, 6070), (790,
    7217,
    1406), (-6230, -94, 3983)), 4, 5, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0089 : BasePool := (.leaf ⟨((-6305, 2378, -3046), (1210,
    -4321, -5878), (-3670, -5510, 3295)), 4, 5, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0090 : BasePool := (.node gPool3p26_pool26_part_0088
    gPool3p26_pool26_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0091 : BasePool := (.node gPool3p26_pool26_part_0087
    gPool3p26_pool26_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0092 : BasePool := (.node gPool3p26_pool26_part_0084
    gPool3p26_pool26_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0093 : BasePool := (.node gPool3p26_pool26_part_0077
    gPool3p26_pool26_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0094 : BasePool := (.leaf ⟨((3695, -5990, -2270), (4090,
    4223, -4486), (4930, 986,
    5423)), 4, 5, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0095 : BasePool := (.leaf ⟨((-5105, 50, -5350), (-3250,
    -5903, 3046), (-4250, 4454,
    4097)), 4, 5, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0096 : BasePool := (.node gPool3p26_pool26_part_0094
    gPool3p26_pool26_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0097 : BasePool := (.leaf ⟨((4145, -4730, -3890), (950,
    5137, -5234), (6050, 2434,
    3487)), 4, 5, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0098 : BasePool := (.leaf ⟨((2975, -6758, 406), (4250,
    1519,
    -5858), (5270, 2590, 4495)),
    4, 5, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0099 : BasePool := (.node gPool3p26_pool26_part_0097
    gPool3p26_pool26_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0100 : BasePool := (.node gPool3p26_pool26_part_0096
    gPool3p26_pool26_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0101 : BasePool := (.leaf ⟨((7055, -2198, 286), (-1190,
    -4561, -5698), (1870, 5390,
    -4705)), 4, 5, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0102 : BasePool := (.leaf ⟨((-5615, 4454, -1822), (-2630,
    -5185, -4570), (-4030, -2822,
    5521)), 4, 6, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0103 : BasePool := (.node gPool3p26_pool26_part_0101
    gPool3p26_pool26_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0104 : BasePool := (.leaf ⟨((5105, -4250, 3250), (-5350,
    -4097, 3046), (50, -4454,
    -5903)), 4, 6, 3, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0105 : BasePool := (.leaf ⟨((-4415, 3422, -4846), (-5630,
    -4321, 2078), (-1870, 4930,
    5185)), 4, 6, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0106 : BasePool := (.node gPool3p26_pool26_part_0104
    gPool3p26_pool26_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0107 : BasePool := (.node gPool3p26_pool26_part_0103
    gPool3p26_pool26_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0108 : BasePool := (.node gPool3p26_pool26_part_0100
    gPool3p26_pool26_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0109 : BasePool := (.leaf ⟨((6145, -3850, -1450), (3850,
    4463,
    4466), (-1450, -4466, 5713)), 4, 6, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0110 : BasePool := (.leaf ⟨((-145, -7250, 1450), (-6910,
    -383,
    -2606), (2630, -1406, -6767)), 4, 6, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0111 : BasePool := (.node gPool3p26_pool26_part_0109
    gPool3p26_pool26_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0112 : BasePool := (.leaf ⟨((-7055, 2210, 170), (-2210,
    -7057, 26), (170, -26, 7393)), 4, 6, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0113 : BasePool := (.leaf ⟨((3915, 5220, 3480), (-5916,
    4437, 0),
    (-2088, -2784, 6525)), 0, 1, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0114 : BasePool := (.node gPool3p26_pool26_part_0112
    gPool3p26_pool26_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0115 : BasePool := (.node gPool3p26_pool26_part_0111
    gPool3p26_pool26_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0116 : BasePool := (.leaf ⟨((-4437, 5916, 0), (-4284,
    -3213,
    5100), (4080, 3060, 5355)), 0, 4, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0117 : BasePool := (.leaf ⟨((5185, 3026, -4318), (-1870,
    -4607, -5474),
    (-4930, 4930, -2465)), 4, 6, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0118 : BasePool := (.node gPool3p26_pool26_part_0116
    gPool3p26_pool26_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0119 : BasePool := (.leaf ⟨((-5235, -5220, 180), (-180,
    435,
    7380),
    (-5220, 5220, -435)), 0, 0, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0120 : BasePool := (.leaf ⟨((-2465, -5678, -4046), (4930,
    1615, -5270),
    (4930, -4454, 3247)), 1, 6, 0, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0121 : BasePool := (.node gPool3p26_pool26_part_0119
    gPool3p26_pool26_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0122 : BasePool := (.node gPool3p26_pool26_part_0118
    gPool3p26_pool26_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0123 : BasePool := (.node gPool3p26_pool26_part_0115
    gPool3p26_pool26_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0124 : BasePool := (.node gPool3p26_pool26_part_0108
    gPool3p26_pool26_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0125 : BasePool := (.node gPool3p26_pool26_part_0093
    gPool3p26_pool26_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0126 : BasePool := (.node gPool3p26_pool26_part_0062
    gPool3p26_pool26_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0127 : BasePool := (.leaf ⟨((1105, -6902, -2414), (170,
    2465, -6970), (7310, 986, 527)), 1, 6, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0128 : BasePool := (.leaf ⟨((6895,
    -1870, 1910), (2330, 1615, -6830), (1310, 6970, 2095)), 4, 0, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0129 : BasePool := (.node gPool3p26_pool26_part_0127
    gPool3p26_pool26_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0130 : BasePool := (.leaf ⟨((2805,
    5580, 3960), (-3060, -2805, 6120), (6120, -3960, 1245)), 0, 0, 18, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0131 : BasePool := (.leaf ⟨((-3905,
    -4370, 4510), (-6070, 1265, -4030), (1610, -5830, -4255)), 1, 0, 9, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0132 : BasePool := (.node gPool3p26_pool26_part_0130
    gPool3p26_pool26_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0133 : BasePool := (.node gPool3p26_pool26_part_0129
    gPool3p26_pool26_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0134 : BasePool := (.leaf ⟨((-385, -3170, 6670), (470,
    6655,
    3190), (-7370, 590, -145)), 4, 0, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0135 : BasePool := (.leaf ⟨((4655, 4610, -3430), (-5590,
    4655, -1330), (1330, 3430, 6415)), 1, 0, 13, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0136 : BasePool := (.node gPool3p26_pool26_part_0134
    gPool3p26_pool26_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0137 : BasePool := (.leaf ⟨((-2465, 3430, 6070), (4930,
    -3695, 4090), (4930, 5410, -1055)), 1, 0, 18, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0138 : BasePool := (.leaf ⟨((-1055, -6070, -4090),
    (-4930,
    -2465, 4930), (-5410, 3430, -3695)), 4, 0, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0139 : BasePool := (.node gPool3p26_pool26_part_0137
    gPool3p26_pool26_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0140 : BasePool := (.node gPool3p26_pool26_part_0136
    gPool3p26_pool26_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0141 : BasePool := (.node gPool3p26_pool26_part_0133
    gPool3p26_pool26_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0142 : BasePool := (.leaf ⟨((4365, -4620, -3780), (1428,
    5355, -4896), (5796, 2160, 4053)), 0, 2,
    13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0143 : BasePool := (.leaf ⟨((3723, 6120, 1836), (6264,
    -3915, 348), (1260, 1380, -7155)), 0, 3, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0144 : BasePool := (.node gPool3p26_pool26_part_0142
    gPool3p26_pool26_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0145 : BasePool := (.leaf ⟨((3723, 4500, 4536), (-1836,
    -4275, 5748), (6120, -4020, -1035)), 0, 3, 18,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0146 : BasePool := (.leaf ⟨((-765, 7320, 720), (-408,
    -765,
    7344), (7344, 720, 483)), 0, 3, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0147 : BasePool := (.node gPool3p26_pool26_part_0145
    gPool3p26_pool26_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0148 : BasePool := (.node gPool3p26_pool26_part_0144
    gPool3p26_pool26_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0149 : BasePool := (.leaf ⟨((-4437, -2784, 5220), (4080,
    3285, 5220), (-4284, 6012, -435)), 0, 4,
    17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0150 : BasePool := (.leaf ⟨((3213, -5484, -3780), (-5100,
    -4725, 2520), (-4284, 1512, -5835)), 0, 4, 18,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0151 : BasePool := (.node gPool3p26_pool26_part_0149
    gPool3p26_pool26_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0152 : BasePool := (.leaf ⟨((1035, 5748, 4536), (4020,
    -4275, 4500), (6120, 1836, -3723)), 0, 6, 13,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0153 : BasePool := (.leaf ⟨((-4725, -4500, 3480), (1044,
    -5133, -5220), (5592, -2844, 3915)), 0, 1, 7,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0154 : BasePool := (.node gPool3p26_pool26_part_0152
    gPool3p26_pool26_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0155 : BasePool := (.node gPool3p26_pool26_part_0151
    gPool3p26_pool26_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0156 : BasePool := (.node gPool3p26_pool26_part_0148
    gPool3p26_pool26_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0157 : BasePool := (.node gPool3p26_pool26_part_0141
    gPool3p26_pool26_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0158 : BasePool := (.leaf ⟨((3453, -3096, -5760), (-6120,
    765, -4080), (2304,
    6672, -2205)), 0, 1, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0159 : BasePool := (.leaf ⟨((4149, 5700, 2232), (1860,
    1395,
    -7020), (-5832, 4500,
    -651)), 0, 2, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0160 : BasePool := (.node gPool3p26_pool26_part_0158
    gPool3p26_pool26_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0161 : BasePool := (.leaf ⟨((405, 6480, 3540), (-6048,
    2325,
    -3564), (-4236, -2700,
    5427)), 0, 2, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0162 : BasePool := (.leaf ⟨((-1131, -5040, 5292), (0,
    -5355,
    -5100), (7308, -780, 819)),
    0, 2, 14, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0163 : BasePool := (.node gPool3p26_pool26_part_0161
    gPool3p26_pool26_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0164 : BasePool := (.node gPool3p26_pool26_part_0160
    gPool3p26_pool26_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0165 : BasePool := (.leaf ⟨((-3123, -4020, 5364), (5964,
    1035, 4248), (-3060,
    6120, 2805)), 0, 3, 5, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0166 : BasePool := (.leaf ⟨((-3339, 1800, -6348), (3240,
    6645, 180), (5748, -2700,
    -3789)), 0, 3, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0167 : BasePool := (.node gPool3p26_pool26_part_0165
    gPool3p26_pool26_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0168 : BasePool := (.leaf ⟨((-3339, -3240, -5748), (1800,
    -6645, 2700), (-6348,
    -180, 3789)), 0, 3, 13, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0169 : BasePool := (.leaf ⟨((-819, 6660, -3108), (-6660,
    -1995, -2520), (-3108,
    2520, 6219)), 0, 3, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0170 : BasePool := (.node gPool3p26_pool26_part_0168
    gPool3p26_pool26_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0171 : BasePool := (.node gPool3p26_pool26_part_0167
    gPool3p26_pool26_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0172 : BasePool := (.node gPool3p26_pool26_part_0164
    gPool3p26_pool26_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0173 : BasePool := (.leaf ⟨((-4131, 2520, -5592), (6120,
    1245, -3960), (-408, -6840, -2781)), 0, 3, 17, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0174 : BasePool := (.leaf ⟨((-4437, 1860, 5616), (5916,
    1395,
    4212), (0, 7020, -2325)), 0, 3, 17, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0175 : BasePool := (.node gPool3p26_pool26_part_0173
    gPool3p26_pool26_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0176 : BasePool := (.leaf ⟨((-693, 1224, -7260), (6840,
    2805,
    -180), (2724, -6732, -1395)), 0, 4, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0177 : BasePool := (.leaf ⟨((1995, -6660, 2520), (-4284,
    -3213,
    -5100), (5688, -84, -4725)), 0, 4, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0178 : BasePool := (.node gPool3p26_pool26_part_0176
    gPool3p26_pool26_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0179 : BasePool := (.node gPool3p26_pool26_part_0175
    gPool3p26_pool26_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0180 : BasePool := (.leaf ⟨((-6645, -3240, -180),
    (3096, -6453, 1860), (-972, 1596, 7155)), 0, 4, 5, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0181 : BasePool := (.leaf ⟨((-1077, -6264, 3780), (-1080,
    3915, 6180), (-7236, 348, -1485)), 0, 4, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0182 : BasePool := (.node gPool3p26_pool26_part_0180
    gPool3p26_pool26_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0183 : BasePool := (.leaf ⟨((3243, -6624, -540), (-6480,
    -3285, 1380), (-1476, -132, -7245)), 0, 4, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0184 : BasePool := (.leaf ⟨((4365, 3780, -4620), (-5796,
    4053, -2160), (1428, 4896, 5355)), 0, 4, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0185 : BasePool := (.node gPool3p26_pool26_part_0183
    gPool3p26_pool26_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0186 : BasePool := (.node gPool3p26_pool26_part_0182
    gPool3p26_pool26_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0187 : BasePool := (.node gPool3p26_pool26_part_0179
    gPool3p26_pool26_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0188 : BasePool := (.node gPool3p26_pool26_part_0172
    gPool3p26_pool26_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0189 : BasePool := (.node gPool3p26_pool26_part_0157
    gPool3p26_pool26_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0190 : BasePool := (.leaf ⟨((5355, 4896, 1428), (5040,
    -5397, -396), (780, 1260, -7245)), 0, 5, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0191 : BasePool := (.leaf ⟨((-5355, 2400, 4500), (4080,
    -1899, 5868), (3060, 6732, 51)), 0, 5, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0192 : BasePool := (.node gPool3p26_pool26_part_0190
    gPool3p26_pool26_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0193 : BasePool := (.leaf ⟨((-5355, -4080, -3060),
    (-2400,
    5931, -3708), (4500, -1692, -5619)), 0, 6, 5, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0194 : BasePool := (.leaf ⟨((6815, 2870, -70), (2842,
    -6719,
    1210), (406, -1142, -7295)), 1, 1, 9, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0195 : BasePool := (.node gPool3p26_pool26_part_0193
    gPool3p26_pool26_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0196 : BasePool := (.node gPool3p26_pool26_part_0192
    gPool3p26_pool26_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0197 : BasePool := (.leaf ⟨((-3295, -3670, 5510), (-3046,
    6305, 2378), (-5878, -1210, -4321)), 1, 3, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0198 : BasePool := (.leaf ⟨((-3857, -6110, -1574), (2030,
    545, -7090), (5974, -4130, 1393)), 1, 3, 7, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0199 : BasePool := (.node gPool3p26_pool26_part_0197
    gPool3p26_pool26_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0200 : BasePool := (.leaf ⟨((-527, 6970, -2414), (-4310,
    -2255, -5570), (-5986, 1010, 4223)), 1, 3, 8,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0201 : BasePool := (.leaf ⟨((-2431, -6970, -442), (6358,
    -2015, -3194), (2890, -1430, 6655)), 1, 3, 17,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0202 : BasePool := (.node gPool3p26_pool26_part_0200
    gPool3p26_pool26_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0203 : BasePool := (.node gPool3p26_pool26_part_0199
    gPool3p26_pool26_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0204 : BasePool := (.node gPool3p26_pool26_part_0196
    gPool3p26_pool26_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0205 : BasePool := (.leaf ⟨((6607, -3026, -1370), (-926,
    -4607, 5710), (-3190,
    -4930, -4495)), 1, 4, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0206 : BasePool := (.leaf ⟨((5345, -3010, 4130), (-3262,
    2591, 6110), (-3934,
    -6238, 545)), 1, 4, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0207 : BasePool := (.node gPool3p26_pool26_part_0205
    gPool3p26_pool26_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0208 : BasePool := (.leaf ⟨((-545, -6890, -2630), (362,
    2609, -6910), (7366,
    -638, 145)), 1, 4, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0209 : BasePool := (.leaf ⟨((-3247, 4046, 5270), (-2254,
    4847, -5110), (-6250, -3850,
    -895)), 1, 4, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0210 : BasePool := (.node gPool3p26_pool26_part_0208
    gPool3p26_pool26_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0211 : BasePool := (.node gPool3p26_pool26_part_0207
    gPool3p26_pool26_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0212 : BasePool := (.leaf ⟨((-6847, 2546, -1150), (754,
    -1247, -7250),
    (-2690, -6830, 895)), 1, 4, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0213 : BasePool := (.leaf ⟨((2639, 5198, 4550), (-6670,
    3185, 230), (-1798,
    -4186, 5825)), 1, 4, 14, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0214 : BasePool := (.node gPool3p26_pool26_part_0212
    gPool3p26_pool26_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0215 : BasePool := (.leaf ⟨((1615, 4930, -5270), (-782,
    -5249, -5150),
    (-7174, 1682, -625)), 1, 4, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0216 : BasePool := (.leaf ⟨((-2465, 6670, -2030), (5678,
    671, -4690), (-4046,
    -3122, -5345)), 1, 4, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0217 : BasePool := (.node gPool3p26_pool26_part_0215
    gPool3p26_pool26_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0218 : BasePool := (.node gPool3p26_pool26_part_0214
    gPool3p26_pool26_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0219 : BasePool := (.node gPool3p26_pool26_part_0211
    gPool3p26_pool26_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0220 : BasePool := (.node gPool3p26_pool26_part_0204
    gPool3p26_pool26_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0221 : BasePool := (.leaf ⟨((-5215, 4406, -2842),
    (-4570, -1855, 5510), (2570, 5642, 4031)), 1, 5, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0222 : BasePool := (.leaf ⟨((-4255, -5146, -3178),
    (-5930, 2785, 3430), (-1190, 4522, -5729)), 1, 5, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0223 : BasePool := (.node gPool3p26_pool26_part_0221
    gPool3p26_pool26_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0224 : BasePool := (.leaf ⟨((-5185, 4586,
    -2602), (5270, 4625, -2350), (170, -3502, -6511)), 1, 5, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0225 : BasePool := (.leaf ⟨((-1615, 6698,
    -2686), (-6970, -2161, -1198), (-1870, 2270, 6785)), 1, 5, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0226 : BasePool := (.node gPool3p26_pool26_part_0224
    gPool3p26_pool26_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0227 : BasePool := (.node gPool3p26_pool26_part_0223
    gPool3p26_pool26_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0228 : BasePool := (.leaf ⟨((2975, -1666, -6562), (6770,
    785, 2870), (50, -7162, 1841)), 1, 6, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0229 : BasePool := (.leaf ⟨((-5185,
    -4846, 2078), (-1870, 4415, 5630), (-4930, 3422, -4321)), 1, 6, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0230 : BasePool := (.node gPool3p26_pool26_part_0228
    gPool3p26_pool26_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0231 : BasePool := (.leaf ⟨((1343, 7174, -1190), (7126,
    -1057, 1670), (1450, -1450, -7105)), 4, 1, 14, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0232 : BasePool := (.leaf ⟨((3569, 5770, -2942), (6442,
    -2815, 2294), (670, -3670, -6385)), 4, 3, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0233 : BasePool := (.node gPool3p26_pool26_part_0231
    gPool3p26_pool26_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0234 : BasePool := (.node gPool3p26_pool26_part_0230
    gPool3p26_pool26_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0235 : BasePool := (.node gPool3p26_pool26_part_0227
    gPool3p26_pool26_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0236 : BasePool := (.leaf ⟨((6511, -3298, 1190), (-3010,
    -6545, -1670), (1798, 986, -7105)), 4, 4,
    3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0237 : BasePool := (.leaf ⟨((-4159, 5062, 3430), (4970,
    5215, -1670), (-3562, 1366, -6335)), 4, 4, 8,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0238 : BasePool := (.node gPool3p26_pool26_part_0236
    gPool3p26_pool26_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0239 : BasePool := (.leaf ⟨((-2609, 362, -6910), (-6890,
    545, 2630), (638, 7366, 145)), 4, 4, 9,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0240 : BasePool := (.leaf ⟨((1601, 6082, -3890), (-5710,
    3505, 3130), (4418, 2326, 5455)), 4, 4, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0241 : BasePool := (.node gPool3p26_pool26_part_0239
    gPool3p26_pool26_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0242 : BasePool := (.node gPool3p26_pool26_part_0238
    gPool3p26_pool26_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0243 : BasePool := (.leaf ⟨((3841, -6238, 1010), (-5150,
    -3775, -3730), (3662, 1234, -6305)), 4, 4,
    13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0244 : BasePool := (.leaf ⟨((-5215, 5062, 1366), (-4970,
    -4159, -3562), (-1670, -3430, 6335)), 4, 5, 13,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0245 : BasePool := (.node gPool3p26_pool26_part_0243
    gPool3p26_pool26_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0246 : BasePool := (.leaf ⟨((3695, -6398, -314), (5410,
    3311, -3802), (3430, 1670, 6335)), 4, 5, 13,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0247 : BasePool := (.leaf ⟨((-4625, -5626, -1282),
    (-5770,
    4495, 1090), (-50, 1682, -7201)), 4, 6, 14,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0248 : BasePool := (.node gPool3p26_pool26_part_0246
    gPool3p26_pool26_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0249 : BasePool := (.node gPool3p26_pool26_part_0245
    gPool3p26_pool26_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0250 : BasePool := (.node gPool3p26_pool26_part_0242
    gPool3p26_pool26_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0251 : BasePool := (.node gPool3p26_pool26_part_0235
    gPool3p26_pool26_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0252 : BasePool := (.node gPool3p26_pool26_part_0220
    gPool3p26_pool26_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0253 : BasePool := (.node gPool3p26_pool26_part_0189
    gPool3p26_pool26_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0254 : BasePool := (.node gPool3p26_pool26_part_0126
    gPool3p26_pool26_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0255 : BasePool := (.leaf ⟨((-1105, -950, -7250),
    (170, 7327, -986), (7310, -314, -1073)), 4, 6, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0256 : BasePool := (.leaf ⟨((-765, -2448, 6936), (-4080,
    -5661, -2448), (6120, -4080, -765)), 0, 5, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0257 : BasePool := (.node gPool3p26_pool26_part_0255
    gPool3p26_pool26_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0258 : BasePool := (.leaf ⟨((5423, 986, -4930),
    (-3886, 5423, -3190), (3190, 4930, 4495)), 1, 4, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0259 : BasePool := (.leaf ⟨((5423, 986, -4930), (-2890,
    6545, -1870), (4114, 3298, 5185)), 1, 4, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0260 : BasePool := (.node gPool3p26_pool26_part_0258
    gPool3p26_pool26_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0261 : BasePool := (.node gPool3p26_pool26_part_0257
    gPool3p26_pool26_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0262 : BasePool := (.leaf ⟨((-1615, 1630, 7030),
    (-5270, 4655, -2290), (-4930, -5510, 145)), 4, 0, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0263 : BasePool := (.leaf ⟨((6435, 1080, -3480),
    (1224, -7293, 0), (-3432, -576, -6525)), 0, 1, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0264 : BasePool := (.node gPool3p26_pool26_part_0262
    gPool3p26_pool26_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0265 : BasePool := (.leaf ⟨((-6915, 2088, -1584),
    (2520, 6525, -2400), (720, -2784, -6813)), 0, 6, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0266 : BasePool := (.leaf ⟨((4655, -1630, 5510), (4994,
    4655, -2842), (-2842, 5510, 4031)), 1, 3, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0267 : BasePool := (.node gPool3p26_pool26_part_0265
    gPool3p26_pool26_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0268 : BasePool := (.node gPool3p26_pool26_part_0264
    gPool3p26_pool26_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0269 : BasePool := (.node gPool3p26_pool26_part_0261
    gPool3p26_pool26_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0270 : BasePool := (.leaf ⟨((-5489,
    -2798, 4090), (-4930, 2465, -4930), (502, -6386, -3695)), 1, 4, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0271 : BasePool := (.leaf ⟨((2977, 2914,
    -6110), (-2914, -5473, -4030), (-6110, 4030, -1055)), 1, 4, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0272 : BasePool := (.node gPool3p26_pool26_part_0270
    gPool3p26_pool26_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0273 : BasePool := (.leaf ⟨((-545,
    -7090, 2030), (7022, -1121, -2030), (2254, 1778, 6815)), 4, 4, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0274 : BasePool := (.leaf ⟨((895, 2690,
    6830), (1150, -6847, 2546), (7250, 754, -1247)), 4, 6, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0275 : BasePool := (.node gPool3p26_pool26_part_0273
    gPool3p26_pool26_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0276 : BasePool := (.node gPool3p26_pool26_part_0272
    gPool3p26_pool26_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0277 : BasePool := (.leaf ⟨((-2465, 6670, -2030), (986,
    2465, 6902), (6902, 2030, -1711)), 1, 3, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0278 : BasePool := (.leaf ⟨((4321,
    4930, -3422), (-2378, -2465, -6554), (-5510, 4930, 145)), 1, 2, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0279 : BasePool := (.node gPool3p26_pool26_part_0277
    gPool3p26_pool26_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0280 : BasePool := (.leaf ⟨((1711,
    -6902, -2030), (2030, 2465, -6670), (6902, 986, 2465)), 1, 1, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0281 : BasePool := (.leaf ⟨((-6545, 986,
    -3298), (-2890, -5423, 4114), (-1870, 4930, 5185)), 4, 6, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0282 : BasePool := (.node gPool3p26_pool26_part_0280
    gPool3p26_pool26_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0283 : BasePool := (.node gPool3p26_pool26_part_0279
    gPool3p26_pool26_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0284 : BasePool := (.node gPool3p26_pool26_part_0276
    gPool3p26_pool26_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0285 : BasePool := (.node gPool3p26_pool26_part_0269
    gPool3p26_pool26_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0286 : BasePool := (.leaf ⟨((-6815, -2030, -2030),
    (-2870,
    4945, 4690), (70, 5110, -5345)), 1, 0, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0287 : BasePool := (.leaf ⟨((-3425, -3950, 5230), (-230,
    -5825, -4550), (6550, -2270, 2575)), 1, 0, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0288 : BasePool := (.node gPool3p26_pool26_part_0286
    gPool3p26_pool26_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0289 : BasePool := (.leaf ⟨((335, 7030, -2270), (-3970,
    -1745, -5990), (-6230, 1490, 3695)), 4, 0, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0290 : BasePool := (.leaf ⟨((2975, -6230, 2650), (5950,
    1025, -4270), (3230, 3850, 5425)), 4, 0, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0291 : BasePool := (.node gPool3p26_pool26_part_0289
    gPool3p26_pool26_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0292 : BasePool := (.node gPool3p26_pool26_part_0288
    gPool3p26_pool26_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0293 : BasePool := (.leaf ⟨((-2763, -516, -6840), (-5700,
    4275, 1980), (3816, 6012, -1995)), 0, 4,
    5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0294 : BasePool := (.leaf ⟨((-1035, 6120, -4020), (-7320,
    -765, 720), (180, 4080, 6165)), 0, 0, 2, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0295 : BasePool := (.node gPool3p26_pool26_part_0293
    gPool3p26_pool26_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0296 : BasePool := (.leaf ⟨((5105, 4250, -3250), (-3250,
    -1105, -6550), (-4250, 5950, 1105)), 1, 0, 2,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0297 : BasePool := (.leaf ⟨((2133, -3456, -6180), (720,
    -6315, 3780), (-7044, -1692, -1485)), 0, 1, 9,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0298 : BasePool := (.node gPool3p26_pool26_part_0296
    gPool3p26_pool26_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0299 : BasePool := (.node gPool3p26_pool26_part_0295
    gPool3p26_pool26_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0300 : BasePool := (.node gPool3p26_pool26_part_0292
    gPool3p26_pool26_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0301 : BasePool := (.leaf ⟨((-5661, -2448, 4080), (4752,
    -2589, 5040), (-240, 6480,
    3555)), 0, 1, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0302 : BasePool := (.leaf ⟨((-2205, 6720, -2160), (192,
    -2205, -7056), (-7056, -2160,
    483)), 0, 3, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0303 : BasePool := (.node gPool3p26_pool26_part_0301
    gPool3p26_pool26_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0304 : BasePool := (.leaf ⟨((51, 3060, 6732), (7380, 405,
    -240), (-468, 6720,
    -3051)), 0, 3, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0305 : BasePool := (.leaf ⟨((4437, -5916, 0), (-5700,
    -4275,
    1980), (-1584, -1188,
    -7125)), 0, 4, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0306 : BasePool := (.node gPool3p26_pool26_part_0304
    gPool3p26_pool26_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0307 : BasePool := (.node gPool3p26_pool26_part_0303
    gPool3p26_pool26_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0308 : BasePool := (.leaf ⟨((3915, 3480, -5220), (4296,
    2997, 5220), (4572,
    -5796, -435)), 0, 4, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0309 : BasePool := (.leaf ⟨((-271, 3422, -6550), (7390,
    145,
    -230), (22, -6554,
    -3425)), 1, 1, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0310 : BasePool := (.node gPool3p26_pool26_part_0308
    gPool3p26_pool26_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0311 : BasePool := (.leaf ⟨((-2575, 4550, -5230), (6602,
    3311, -370), (2114, -4798,
    -5215)), 1, 1, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0312 : BasePool := (.leaf ⟨((-1297, -5146, 5150), (-6554,
    3103, 1450), (-3170, -4310,
    -5105)), 1, 1, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0313 : BasePool := (.node gPool3p26_pool26_part_0311
    gPool3p26_pool26_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0314 : BasePool := (.node gPool3p26_pool26_part_0310
    gPool3p26_pool26_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0315 : BasePool := (.node gPool3p26_pool26_part_0307
    gPool3p26_pool26_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0316 : BasePool := (.node gPool3p26_pool26_part_0300
    gPool3p26_pool26_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0317 : BasePool := (.node gPool3p26_pool26_part_0285
    gPool3p26_pool26_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0318 : BasePool := (.leaf ⟨((-2737, -5950, 3434),
    (-6530, 1105, -3290), (2134, -4250, -5663)), 1, 2, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0319 : BasePool := (.leaf ⟨((2735, 3470, 5930),
    (-6446, 3505, 922), (-2378, -5510, 4321)), 1, 2, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0320 : BasePool := (.node gPool3p26_pool26_part_0318
    gPool3p26_pool26_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0321 : BasePool := (.leaf ⟨((-2975, -3230,
    5950), (-6574, -175, -3382), (1618, -6650, -2801)), 1, 2, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0322 : BasePool := (.leaf ⟨((7055, 170, 2210),
    (506, 7055, -2158), (-2158, 2210, 6719)), 1, 3, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0323 : BasePool := (.node gPool3p26_pool26_part_0321
    gPool3p26_pool26_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0324 : BasePool := (.node gPool3p26_pool26_part_0320
    gPool3p26_pool26_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0325 : BasePool := (.leaf ⟨((-5887, 3290,
    -3034), (-1450, -6145, -3850), (-4234, -2470, 5537)), 1, 3, 8, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0326 : BasePool := (.leaf ⟨((-3695, -6230,
    -1490), (6154, -2975, -2822), (1778, -2650, 6671)), 1, 3, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0327 : BasePool := (.node gPool3p26_pool26_part_0325
    gPool3p26_pool26_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0328 : BasePool := (.leaf ⟨((1825,
    -4250, 5770), (5942, -2431, -3670), (4006, 5542, 2815)), 1, 4, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0329 : BasePool := (.leaf ⟨((1793, -7174,
    -70), (5174, 1343, -5110), (4970, 1190, 5345)), 1, 4, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0330 : BasePool := (.node gPool3p26_pool26_part_0328
    gPool3p26_pool26_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0331 : BasePool := (.node gPool3p26_pool26_part_0327
    gPool3p26_pool26_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0332 : BasePool := (.node gPool3p26_pool26_part_0324
    gPool3p26_pool26_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0333 : BasePool := (.leaf ⟨((1073, 986, 7250), (314,
    -7327,
    950), (7310, 170, -1105)), 1, 4, 3, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0334 : BasePool := (.leaf ⟨((4303,
    -5654, 2050), (-4954, -1903, 5150), (-3410, -4370, -4895)), 1, 4, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0335 : BasePool := (.node gPool3p26_pool26_part_0333
    gPool3p26_pool26_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0336 : BasePool := (.leaf ⟨((5537, 4334, -2290), (1666,
    -4913, -5270), (-4610, 3430, -4655)), 1, 4, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0337 : BasePool := (.leaf ⟨((-3745, -6370, 290), (-4990,
    3137, 4466), (-3970, 2066, -5887)), 1, 5, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0338 : BasePool := (.node gPool3p26_pool26_part_0336
    gPool3p26_pool26_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0339 : BasePool := (.node gPool3p26_pool26_part_0335
    gPool3p26_pool26_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0340 : BasePool := (.leaf ⟨((1615, -6602, 2914), (-5270,
    961, 5098), (-4930, -3190, -4495)), 1, 5, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0341 : BasePool := (.leaf ⟨((1105, 6370, -3590), (-5950,
    -1327, -4186), (-4250, 3514, 4927)), 1, 5, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0342 : BasePool := (.node gPool3p26_pool26_part_0340
    gPool3p26_pool26_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0343 : BasePool := (.leaf ⟨((2095, -2570, 6610), (-6970,
    527, 2414), (-1310, -6914, -2273)), 1, 6, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0344 : BasePool := (.leaf ⟨((-799, 6610, -3218), (-782,
    -3295, -6574), (-7310, -370, 1055)), 4, 3, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0345 : BasePool := (.node gPool3p26_pool26_part_0343
    gPool3p26_pool26_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0346 : BasePool := (.node gPool3p26_pool26_part_0342
    gPool3p26_pool26_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0347 : BasePool := (.node gPool3p26_pool26_part_0339
    gPool3p26_pool26_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0348 : BasePool := (.node gPool3p26_pool26_part_0332
    gPool3p26_pool26_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0349 : BasePool := (.leaf ⟨((4607, 5710, -926), (-4930,
    4495, 3190), (3026, -1370,
    6607)), 4, 3, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0350 : BasePool := (.leaf ⟨((4097, 754, -6110), (5746,
    -3103, 3470), (-2210, -6670,
    -2305)), 4, 4, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0351 : BasePool := (.node gPool3p26_pool26_part_0349
    gPool3p26_pool26_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0352 : BasePool := (.leaf ⟨((5185, -3298, -4114), (-1870,
    -6545, 2890), (-4930,
    -986, -5423)), 4, 5, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0353 : BasePool := (.leaf ⟨((2927, -3670, 5714), (-4790,
    3295, 4570), (-4814, -5510,
    -1073)), 1, 3, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0354 : BasePool := (.node gPool3p26_pool26_part_0352
    gPool3p26_pool26_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0355 : BasePool := (.node gPool3p26_pool26_part_0351
    gPool3p26_pool26_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0356 : BasePool := (.leaf ⟨((-5777, 1090, 4486), (-530,
    -7295, 1090),
    (4586, 530, 5777)), 1, 3, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0357 : BasePool := (.leaf ⟨((1105, 7198, -1286), (-2210,
    -911, -6998), (-6970,
    1430, 2015)), 1, 5, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0358 : BasePool := (.node gPool3p26_pool26_part_0356
    gPool3p26_pool26_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0359 : BasePool := (.leaf ⟨((895, 6490, 3430), (3850,
    2527,
    -5786), (-6250,
    2486, -3073)), 1, 6, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0360 : BasePool := (.leaf ⟨((-4625, -50, 5770), (-5270,
    -2975, -4250), (2350, -6770,
    1825)), 1, 0, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0361 : BasePool := (.node gPool3p26_pool26_part_0359
    gPool3p26_pool26_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0362 : BasePool := (.node gPool3p26_pool26_part_0358
    gPool3p26_pool26_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0363 : BasePool := (.node gPool3p26_pool26_part_0355
    gPool3p26_pool26_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0364 : BasePool := (.leaf ⟨((1105, -5110, -5230), (-7310,
    -895,
    -670), (-170, 5270, -5185)), 4, 0, 17, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0365 : BasePool := (.leaf ⟨((1485, -3780, -6180), (-1692,
    -6315,
    3456), (-7044, 720, -2133)), 0, 3, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0366 : BasePool := (.node gPool3p26_pool26_part_0364
    gPool3p26_pool26_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0367 : BasePool := (.leaf ⟨((-1395, 7260, -180), (-2724,
    -693,
    -6840), (-6732, -1224, 2805)), 0, 4, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0368 : BasePool := (.leaf ⟨((7155, 1260, 1380), (180,
    4971,
    -5472),
    (-1860, 5328, 4779)), 0, 5, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0369 : BasePool := (.node gPool3p26_pool26_part_0367
    gPool3p26_pool26_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0370 : BasePool := (.node gPool3p26_pool26_part_0366
    gPool3p26_pool26_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0371 : BasePool := (.leaf ⟨((-3377, -2114, -6230), (5614,
    -4577, -1490), (-3430, -5410, 3695)), 1, 4, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0372 : BasePool := (.leaf ⟨((-4961, -898, -5410), (4930,
    2465, -4930), (2402, -6914, -1055)), 4, 1, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0373 : BasePool := (.node gPool3p26_pool26_part_0371
    gPool3p26_pool26_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0374 : BasePool := (.leaf ⟨((-5133, -4500, -2844),
    (-1044, 4725, -5592), (5220, -3480, -3915)), 0, 2, 7, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0375 : BasePool := (.leaf ⟨((895, -5270, 5110), (670,
    5185, 5230), (-7310, -170, 1105)), 1, 0, 3, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0376 : BasePool := (.node gPool3p26_pool26_part_0374
    gPool3p26_pool26_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0377 : BasePool := (.node gPool3p26_pool26_part_0373
    gPool3p26_pool26_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0378 : BasePool := (.node gPool3p26_pool26_part_0370
    gPool3p26_pool26_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0379 : BasePool := (.node gPool3p26_pool26_part_0363
    gPool3p26_pool26_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0380 : BasePool := (.node gPool3p26_pool26_part_0348
    gPool3p26_pool26_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0381 : BasePool := (.node gPool3p26_pool26_part_0317
    gPool3p26_pool26_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0382 : BasePool := (.leaf ⟨((3295, -3670, 5510), (6530,
    2815, -2030), (-1090, 5770, 4495)), 4, 0, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0383 : BasePool := (.leaf ⟨((5859, 0, 4512), (0, -7395,
    0),
    (4512, 0, -5859)), 0, 2, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0384 : BasePool := (.node gPool3p26_pool26_part_0382
    gPool3p26_pool26_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0385 : BasePool := (.leaf ⟨((6511, 1798, 3010), (-1190,
    7105, -1670), (-3298, 986, 6545)), 1, 1, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0386 : BasePool := (.leaf ⟨((-2431, 5942, -3670), (-4250,
    1825, 5770), (5542, 4006, 2815)), 1, 1, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0387 : BasePool := (.node gPool3p26_pool26_part_0385
    gPool3p26_pool26_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0388 : BasePool := (.node gPool3p26_pool26_part_0384
    gPool3p26_pool26_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0389 : BasePool := (.leaf ⟨((847, 2890, 6754), (-1670,
    -6545, 3010), (7154, -1870, -97)), 1, 3, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0390 : BasePool := (.leaf ⟨((4223, 1370, -5914), (-6070,
    1055, -4090), (86, 7190, 1727)), 1, 3, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0391 : BasePool := (.node gPool3p26_pool26_part_0389
    gPool3p26_pool26_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0392 : BasePool := (.leaf ⟨((1745, -5410, 4730), (-6862,
    191, 2750), (-2134, -5038, -4975)), 1, 4, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0393 : BasePool := (.leaf ⟨((-799, -4318, -5950), (2750,
    5375, -4270), (6818, -2674, 1025)), 1, 4, 6, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0394 : BasePool := (.node gPool3p26_pool26_part_0392
    gPool3p26_pool26_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0395 : BasePool := (.node gPool3p26_pool26_part_0391
    gPool3p26_pool26_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0396 : BasePool := (.node gPool3p26_pool26_part_0388
    gPool3p26_pool26_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0397 : BasePool := (.leaf ⟨((145, -6998, 2386), (5510,
    -1489, -4702), (4930, 1870, 5185)), 1, 5, 5,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0398 : BasePool := (.leaf ⟨((-3535, -3718, -5326),
    (-1270,
    -5551, 4718), (-6370, 3170, 2015)), 1, 6, 7,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0399 : BasePool := (.node gPool3p26_pool26_part_0397
    gPool3p26_pool26_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0400 : BasePool := (.leaf ⟨((-7265, -370, -1330), (686,
    5215, -5198), (1198, -5230, -5089)), 4, 3,
    7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0401 : BasePool := (.leaf ⟨((-7009, 2290, 562), (-638,
    -145,
    -7366), (-2270, -7030, 335)), 4, 3, 11,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0402 : BasePool := (.node gPool3p26_pool26_part_0400
    gPool3p26_pool26_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0403 : BasePool := (.node gPool3p26_pool26_part_0399
    gPool3p26_pool26_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0404 : BasePool := (.leaf ⟨((2465, -2030, 6670), (4930,
    -4495, -3190), (4930, 5510, -145)),
    4, 0, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0405 : BasePool := (.leaf ⟨((-2975, 4250, -5270), (-5950,
    1105, 4250), (3230, 5950, 2975)), 3, 0,
    0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0406 : BasePool := (.node gPool3p26_pool26_part_0404
    gPool3p26_pool26_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0407 : BasePool := (.leaf ⟨((1827, 6264, -3480), (-3480,
    3915, 5220), (6264, 348, 3915)), 0, 4,
    12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0408 : BasePool := (.leaf ⟨((-2975, -4250, 5270), (5950,
    1105, 4250), (-3230, 5950, 2975)), 2, 0, 0,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0409 : BasePool := (.node gPool3p26_pool26_part_0407
    gPool3p26_pool26_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0410 : BasePool := (.node gPool3p26_pool26_part_0406
    gPool3p26_pool26_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0411 : BasePool := (.node gPool3p26_pool26_part_0403
    gPool3p26_pool26_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0412 : BasePool := (.node gPool3p26_pool26_part_0396
    gPool3p26_pool26_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0413 : BasePool := (.leaf ⟨((51, -3060, 6732), (6732,
    2805,
    1224), (-3060,
    6120, 2805)), 0, 3, 0, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0414 : BasePool := (.leaf ⟨((145, -7366, 638), (-6670,
    145,
    3190), (-3190, -638,
    -6641)), 4, 6, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0415 : BasePool := (.node gPool3p26_pool26_part_0413
    gPool3p26_pool26_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0416 : BasePool := (.leaf ⟨((-145, 3190, -6670), (-7250,
    1247, 754), (1450, 6554,
    3103)), 3, 6, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0417 : BasePool := (.leaf ⟨((-765, 4080, -6120), (-7344,
    -765, 408), (-408, 6120, 4131)), 0,
    2, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0418 : BasePool := (.node gPool3p26_pool26_part_0416
    gPool3p26_pool26_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0419 : BasePool := (.node gPool3p26_pool26_part_0415
    gPool3p26_pool26_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0420 : BasePool := (.leaf ⟨((4495, -2030, 5510), (-5510,
    -3857, 3074), (2030, -5974,
    -3857)), 2, 5, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0421 : BasePool := (.leaf ⟨((-3103, -6554, 1450), (754,
    1247, 7250), (-6670, 3190, 145)),
    4, 1, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0422 : BasePool := (.node gPool3p26_pool26_part_0420
    gPool3p26_pool26_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0423 : BasePool := (.leaf ⟨((5423, -4930, -986), (1450,
    145,
    7250), (-4814, -5510, 1073)),
    2, 2, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0424 : BasePool := (.leaf ⟨((-4321, 2378, -5510), (4930,
    -2465, -4930), (-3422, -6554, -145)), 2, 4,
    5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0425 : BasePool := (.node gPool3p26_pool26_part_0423
    gPool3p26_pool26_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0426 : BasePool := (.node gPool3p26_pool26_part_0422
    gPool3p26_pool26_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0427 : BasePool := (.node gPool3p26_pool26_part_0419
    gPool3p26_pool26_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0428 : BasePool := (.leaf ⟨((2595, 3240, -6120), (-1080,
    6645, 3060), (6840, -180,
    2805)), 0, 0, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0429 : BasePool := (.leaf ⟨((5355, -5040, 780), (4080,
    3555,
    -5040), (3060, 4080, 5355)),
    0, 0, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0430 : BasePool := (.node gPool3p26_pool26_part_0428
    gPool3p26_pool26_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0431 : BasePool := (.leaf ⟨((-1485, -6180, 3780), (5580,
    1485, 4620), (-4620, 3780,
    4365)), 0, 0, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0432 : BasePool := (.leaf ⟨((765, 4080, -6120), (-6480,
    3285, 1380), (3480, 5220, 3915)),
    0, 0, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0433 : BasePool := (.node gPool3p26_pool26_part_0431
    gPool3p26_pool26_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0434 : BasePool := (.node gPool3p26_pool26_part_0430
    gPool3p26_pool26_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0435 : BasePool := (.leaf ⟨((3247, -4930, 4454), (4046,
    -2465, -5678), (5270, 4930,
    1615)), 4, 3, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0436 : BasePool := (.leaf ⟨((1105, 7310, -170), (-2414,
    527,
    6970), (6902, -986, 2465)), 3,
    4, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0437 : BasePool := (.node gPool3p26_pool26_part_0435
    gPool3p26_pool26_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0438 : BasePool := (.leaf ⟨((405, 7380, 240), (3540,
    -405,
    6480), (6480, -240, -3555)), 0, 0,
    8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0439 : BasePool := (.leaf ⟨((-2465, -6902, 986), (-170,
    1105, 7310), (-6970, 2414, -527)), 2, 6, 0,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0440 : BasePool := (.node gPool3p26_pool26_part_0438
    gPool3p26_pool26_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0441 : BasePool := (.node gPool3p26_pool26_part_0437
    gPool3p26_pool26_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0442 : BasePool := (.node gPool3p26_pool26_part_0434
    gPool3p26_pool26_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0443 : BasePool := (.node gPool3p26_pool26_part_0427
    gPool3p26_pool26_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0444 : BasePool := (.node gPool3p26_pool26_part_0412
    gPool3p26_pool26_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0445 : BasePool := (.leaf ⟨((-1105, -5950, -4250), (2210,
    -4369,
    5542), (-6970, -442, 2431)), 2, 6, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0446 : BasePool := (.leaf ⟨((-2465, -4930, 4930), (5474,
    -4607,
    -1870), (4318, 3026, 5185)), 3, 4, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0447 : BasePool := (.node gPool3p26_pool26_part_0445
    gPool3p26_pool26_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0448 : BasePool := (.leaf ⟨((-1105, 5950, 4250), (-2210,
    -4369, 5542), (6970, -442, 2431)), 3, 6, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0449 : BasePool := (.leaf ⟨((1615, 1870, -6970), (7106,
    833,
    1870), (1258, -7106, -1615)), 2, 1, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0450 : BasePool := (.node gPool3p26_pool26_part_0448
    gPool3p26_pool26_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0451 : BasePool := (.node gPool3p26_pool26_part_0447
    gPool3p26_pool26_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0452 : BasePool := (.leaf ⟨((-2465, 4930, -4930),
    (-5474, -4607, -1870), (-4318, 3026, 5185)), 2, 1, 0, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0453 : BasePool := (.leaf ⟨((-2465, -6902, 986),
    (-6970, 2465, -170), (-170, -986, -7327)), 2, 6, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0454 : BasePool := (.node gPool3p26_pool26_part_0452
    gPool3p26_pool26_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0455 : BasePool := (.leaf ⟨((2805, -3960, 5580),
    (6120, -1245, -3960), (3060, 6120, 2805)), 0, 0, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0456 : BasePool := (.leaf ⟨((6239, -1870, 3502), (2210,
    7055, -170), (-3298, 1190, 6511)), 2, 2, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0457 : BasePool := (.node gPool3p26_pool26_part_0455
    gPool3p26_pool26_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0458 : BasePool := (.node gPool3p26_pool26_part_0454
    gPool3p26_pool26_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0459 : BasePool := (.node gPool3p26_pool26_part_0451
    gPool3p26_pool26_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0460 : BasePool := (.leaf ⟨((-527, 6970,
    2414), (986, 2465, -6902), (-7310, -170, -1105)), 2, 2, 0, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0461 : BasePool := (.leaf ⟨((-2465, -170, -6970),
    (6902, -1105, -2414), (-986, -7310, 527)), 2, 2, 0, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0462 : BasePool := (.node gPool3p26_pool26_part_0460
    gPool3p26_pool26_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0463 : BasePool := (.leaf ⟨((-1105, -5746,
    4522), (2210, 4097, 5746), (-6970, 2210, 1105)), 2, 5, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0464 : BasePool := (.leaf ⟨((-1105, -6970, -2210),
    (4250, -2431, 5542), (-5950, -442, 4369)), 2, 5, 0, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0465 : BasePool := (.node gPool3p26_pool26_part_0463
    gPool3p26_pool26_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0466 : BasePool := (.node gPool3p26_pool26_part_0462
    gPool3p26_pool26_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0467 : BasePool := (.leaf ⟨((2325, 7020,
    0), (-7020, 2325, 0), (0, 0, 7395)), 0, 0, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0468 : BasePool := (.leaf ⟨((-6165, 180, -4080), (-4020,
    1035,
    6120), (720, 7320, -765)), 0, 0, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0469 : BasePool := (.node gPool3p26_pool26_part_0467
    gPool3p26_pool26_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0470 : BasePool := (.leaf ⟨((-1395, -7260, 180), (-7020,
    1395,
    1860), (-1860, 180, -7155)), 0, 0, 12, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0471 : BasePool := (.leaf ⟨((4369, -5950, 442), (-2210,
    -1105, 6970),
    (-5542, -4250, -2431)), 3, 2, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0472 : BasePool := (.node gPool3p26_pool26_part_0470
    gPool3p26_pool26_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0473 : BasePool := (.node gPool3p26_pool26_part_0469
    gPool3p26_pool26_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0474 : BasePool := (.node gPool3p26_pool26_part_0466
    gPool3p26_pool26_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0475 : BasePool := (.node gPool3p26_pool26_part_0459
    gPool3p26_pool26_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0476 : BasePool := (.leaf ⟨((-2465, 986,
    -6902), (6970, 527, -2414), (170, -7310, -1105)), 3, 5, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0477 : BasePool := (.leaf ⟨((2595, -3240, 6120),
    (1080, 6645, 3060), (-6840, -180, 2805)), 0, 0, 1, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0478 : BasePool := (.node gPool3p26_pool26_part_0476
    gPool3p26_pool26_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0479 : BasePool := (.leaf ⟨((1395, -1860, 7020),
    (-180, -7155, -1860), (7260, 180, -1395)), 0, 0, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0480 : BasePool := (.leaf ⟨((2205, 6720, 2160), (5760,
    -405, -4620), (-4080, 3060, -5355)), 0, 0, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0481 : BasePool := (.node gPool3p26_pool26_part_0479
    gPool3p26_pool26_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0482 : BasePool := (.node gPool3p26_pool26_part_0478
    gPool3p26_pool26_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0483 : BasePool := (.leaf ⟨((4063, -1666,
    5950), (-5950, -2975, 3230), (1666, -6562, -2975)), 3, 1, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0484 : BasePool := (.leaf ⟨((-7055, 1930,
    -1090), (1870, 7135, 530), (1190, 230, -7295)), 2, 0, 17, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0485 : BasePool := (.node gPool3p26_pool26_part_0483
    gPool3p26_pool26_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0486 : BasePool := (.leaf ⟨((-4145, 1450,
    -5950), (6050, -145, -4250), (-950, -7250, -1105)), 2, 0, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0487 : BasePool := (.leaf ⟨((3745, -3590, 5270),
    (4990, 5455, 170), (-3970, 3470, 5185)), 2, 0, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0488 : BasePool := (.node gPool3p26_pool26_part_0486
    gPool3p26_pool26_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0489 : BasePool := (.node gPool3p26_pool26_part_0485
    gPool3p26_pool26_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0490 : BasePool := (.node gPool3p26_pool26_part_0482
    gPool3p26_pool26_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0491 : BasePool := (.leaf ⟨((-3905, 4930, 3890), (-6230,
    -2465, -3130), (-790, -4930, 5455)), 2, 0, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0492 : BasePool := (.leaf ⟨((-625, 5270, -5150), (5650,
    -2975, -3730), (-4730, -4250, -3775)), 2, 0, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0493 : BasePool := (.node gPool3p26_pool26_part_0491
    gPool3p26_pool26_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0494 : BasePool := (.leaf ⟨((1055, 6890, 2470), (6110,
    545,
    -4130), (-4030, 2630, -5615)), 2, 0, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0495 : BasePool := (.leaf ⟨((-1055, -6070, 4090), (-4930,
    -2465, -4930), (5410, -3430, -3695)), 3, 0, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0496 : BasePool := (.node gPool3p26_pool26_part_0494
    gPool3p26_pool26_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0497 : BasePool := (.node gPool3p26_pool26_part_0493
    gPool3p26_pool26_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0498 : BasePool := (.leaf ⟨((-1615, 4930, 5270), (7030,
    -145, 2290), (1630, 5510, -4655)), 3, 0, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0499 : BasePool := (.leaf ⟨((4255, -2210, 5630), (1190,
    7055, 1870), (-5930, -170, 4415)), 2, 0, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0500 : BasePool := (.node gPool3p26_pool26_part_0498
    gPool3p26_pool26_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0501 : BasePool := (.leaf ⟨((-3695, 3430, -5410), (4930,
    -2465, -4930), (-4090, -6070, -1055)), 2, 0, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0502 : BasePool := (.leaf ⟨((6305, -3730, -1010), (-3670,
    -6385, 670), (-1210, -70, -7295)), 2, 0, 5,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0503 : BasePool := (.node gPool3p26_pool26_part_0501
    gPool3p26_pool26_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0504 : BasePool := (.node gPool3p26_pool26_part_0500
    gPool3p26_pool26_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0505 : BasePool := (.node gPool3p26_pool26_part_0497
    gPool3p26_pool26_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0506 : BasePool := (.node gPool3p26_pool26_part_0490
    gPool3p26_pool26_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0507 : BasePool := (.node gPool3p26_pool26_part_0475
    gPool3p26_pool26_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0508 : BasePool := (.node gPool3p26_pool26_part_0444
    gPool3p26_pool26_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0509 : BasePool := (.node gPool3p26_pool26_part_0381
    gPool3p26_pool26_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p26_pool26_part_0510 : BasePool := (.node gPool3p26_pool26_part_0254
    gPool3p26_pool26_part_0509)

/-- Generated certificate root. -/
noncomputable def pool26 : BasePool := gPool3p26_pool26_part_0510

theorem pool26_ok : poolValid 17 29 dirs17 dirs29 pool26 = true := by
  decide +kernel

end Sun273568.Quad.Geo3
