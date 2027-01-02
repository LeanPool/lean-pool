/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable3

/-! # Quad Geo Pool3p38 -/

@[expose] public section

namespace Sun273568.Quad.Geo3
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool38` for the quad geo pool3p38 case. -/
noncomputable abbrev gPool3p38_pool38Part0000 : BasePool := (.leaf ⟨((3905, -4930, -3890), (-4370,
    -5423, 2486), (-4510, 986, -5777)), 2, 5, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0001 : BasePool := (.leaf ⟨((-5215, -2842, -4406), (2570,
    4031,
    -5642), (4570, -5510, -1855)), 2, 5, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0002 : BasePool := (.node gPool3p38_pool38Part0000
    gPool3p38_pool38Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0003 : BasePool := (.leaf ⟨((2305, 2806, -6442), (-5770,
    4625, -50), (4010, 5042, 3631)), 2, 5, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0004 : BasePool := (.leaf ⟨((3295, 3670, 5510), (4790,
    2927,
    -4814), (-4570, 5714, -1073)), 2, 5, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0005 : BasePool := (.node gPool3p38_pool38Part0003
    gPool3p38_pool38Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0006 : BasePool := (.node gPool3p38_pool38Part0002
    gPool3p38_pool38Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0007 : BasePool := (.leaf ⟨((-6305, 1210, -3670),
    (-3590, -4433, 4706), (-1430, 5794, 4367)), 2, 5, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0008 : BasePool := (.leaf ⟨((2255, 6182, -3374),
    (-6790, 2849, 682), (1870, 2890, 6545)), 2, 5, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0009 : BasePool := (.node gPool3p38_pool38Part0007
    gPool3p38_pool38Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0010 : BasePool := (.leaf ⟨((1105, 3250, -6550),
    (-2210, 6463, 2834), (6970, 1534, 1937)), 2, 5, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0011 : BasePool := (.leaf ⟨((3425, 5102, 4114), (3950,
    -5311, 3298), (5230, 670, -5185)), 2, 6, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0012 : BasePool := (.node gPool3p38_pool38Part0010
    gPool3p38_pool38Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0013 : BasePool := (.node gPool3p38_pool38Part0009
    gPool3p38_pool38Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0014 : BasePool := (.node gPool3p38_pool38Part0006
    gPool3p38_pool38Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0015 : BasePool := (.leaf ⟨((5455, 4954,
    -622), (-170, 1105, 7310), (4990, -5378, 929)), 2, 6, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0016 : BasePool := (.leaf ⟨((-3295, -1090, -6530),
    (-370, 7313, -1034), (6610, -134, -3313)), 2, 6, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0017 : BasePool := (.node gPool3p38_pool38Part0015
    gPool3p38_pool38Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0018 : BasePool := (.leaf ⟨((2305, -3470, 6110),
    (-6670, -3103, 754), (2210, -5746, -4097)), 2, 6, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0019 : BasePool := (.leaf ⟨((6145, 2470, 3290),
    (-3850, 5537, 3034), (-1450, -4234, 5887)), 2, 6, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0020 : BasePool := (.node gPool3p38_pool38Part0018
    gPool3p38_pool38Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0021 : BasePool := (.node gPool3p38_pool38Part0017
    gPool3p38_pool38Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0022 : BasePool := (.leaf ⟨((-3199,
    2650, -6118), (5018, 5425, -274), (4390, -4270, -4145)), 3, 3, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0023 : BasePool := (.leaf ⟨((4033, 4730,
    4006), (5990, -1745, -3970), (-1594, 5410, -4783)), 3, 3, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0024 : BasePool := (.node gPool3p38_pool38Part0022
    gPool3p38_pool38Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0025 : BasePool := (.leaf ⟨((-1825,
    -4250, -5770), (2182, -6001, 3730), (-6826, -782, 2735)), 3, 4, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0026 : BasePool := (.leaf ⟨((-3361, 6298,
    -1930), (-6550, -3425, 230), (-698, 1814, 7135)), 3, 4, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0027 : BasePool := (.node gPool3p38_pool38Part0025
    gPool3p38_pool38Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0028 : BasePool := (.node gPool3p38_pool38Part0024
    gPool3p38_pool38Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0029 : BasePool := (.node gPool3p38_pool38Part0021
    gPool3p38_pool38Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0030 : BasePool := (.node gPool3p38_pool38Part0014
    gPool3p38_pool38Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0031 : BasePool := (.leaf ⟨((5185, -4930, 1870), (-5182,
    -5249, 530), (974, -1682, -7135)), 3, 4, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0032 : BasePool := (.leaf ⟨((4495, -4522, -3746), (-5510,
    -4879, -722), (-2030, 3230, -6335)), 3, 5, 3, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0033 : BasePool := (.node gPool3p38_pool38Part0031
    gPool3p38_pool38Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0034 : BasePool := (.leaf ⟨((-5215, 2842, 4406), (-2570,
    4031, -5642), (-4570, -5510, -1855)), 3, 5, 8,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0035 : BasePool := (.leaf ⟨((3505, -3130, 5710), (6490,
    2207, -2774), (-530, 6326, 3793)), 3, 5, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0036 : BasePool := (.node gPool3p38_pool38Part0034
    gPool3p38_pool38Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0037 : BasePool := (.node gPool3p38_pool38Part0033
    gPool3p38_pool38Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0038 : BasePool := (.leaf ⟨((-5185, 2386, -4702), (4930,
    -145, -5510), (-1870, -6998, -1489)), 3,
    5, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0039 : BasePool := (.leaf ⟨((1105, 3590, 6370), (4250,
    4927,
    -3514), (-5950, 4186, -1327)), 3, 5, 18,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0040 : BasePool := (.node gPool3p38_pool38Part0038
    gPool3p38_pool38Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0041 : BasePool := (.leaf ⟨((4625, -3422, 4646), (-2350,
    4321, 5522), (-5270, -4930, 1615)), 3, 6,
    6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0042 : BasePool := (.leaf ⟨((-5345, -70, 5110), (-4970,
    1793, -5174), (-1190, -7174, -1343)), 3, 6, 9,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0043 : BasePool := (.node gPool3p38_pool38Part0041
    gPool3p38_pool38Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0044 : BasePool := (.node gPool3p38_pool38Part0040
    gPool3p38_pool38Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0045 : BasePool := (.node gPool3p38_pool38Part0037
    gPool3p38_pool38Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0046 : BasePool := (.leaf ⟨((-7105, -2030, 290), (50,
    -1217,
    -7294), (2050, -7006,
    1183)), 3, 6, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0047 : BasePool := (.leaf ⟨((-1855, 2650, 6650), (5930,
    4417, -106), (-4010, 5306, -3233)),
    3, 6, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0048 : BasePool := (.node gPool3p38_pool38Part0046
    gPool3p38_pool38Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0049 : BasePool := (.leaf ⟨((2575, -502, -6914), (6550,
    -2239, 2602), (-2270, -7030,
    -335)), 3, 6, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0050 : BasePool := (.leaf ⟨((-4895, 4370, -3410), (-5150,
    -1903, 4954), (2050, 5654,
    4303)), 3, 6, 12, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0051 : BasePool := (.node gPool3p38_pool38Part0049
    gPool3p38_pool38Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0052 : BasePool := (.node gPool3p38_pool38Part0048
    gPool3p38_pool38Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0053 : BasePool := (.leaf ⟨((1729, -5590, -4522), (-22,
    -4655, 5746),
    (-7190, -1330, -1105)), 4, 3, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0054 : BasePool := (.leaf ⟨((5455, 170, -4990), (4954,
    -1105, 5378), (-622,
    -7310, -929)), 4, 3, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0055 : BasePool := (.node gPool3p38_pool38Part0053
    gPool3p38_pool38Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0056 : BasePool := (.leaf ⟨((2735, 3730, 5770), (-6334,
    3775, 562), (-2662,
    -5150, 4591)), 4, 3, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0057 : BasePool := (.leaf ⟨((625, 1682, -7174), (5150,
    -5249, -782), (-5270, -4930,
    -1615)), 4, 5, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0058 : BasePool := (.node gPool3p38_pool38Part0056
    gPool3p38_pool38Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0059 : BasePool := (.node gPool3p38_pool38Part0055
    gPool3p38_pool38Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0060 : BasePool := (.node gPool3p38_pool38Part0052
    gPool3p38_pool38Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0061 : BasePool := (.node gPool3p38_pool38Part0045
    gPool3p38_pool38Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0062 : BasePool := (.node gPool3p38_pool38Part0030
    gPool3p38_pool38Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0063 : BasePool := (.leaf ⟨((545, 6970, 2410),
    (-6890, 1343, -2326), (-2630, -2074, 6593)), 4, 5, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0064 : BasePool := (.leaf ⟨((4145, 3058, -5306),
    (-5410, 4831, -1442), (2870, 4690, 4945)), 4, 5, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0065 : BasePool := (.node gPool3p38_pool38Part0063
    gPool3p38_pool38Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0066 : BasePool := (.leaf ⟨((3775, -1882, 6074),
    (-4250, -6001, 782), (4730, -3890, -4145)), 4, 5, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0067 : BasePool := (.leaf ⟨((-2095, -3746, 6022),
    (5230, 3425, 3950), (-4790, 5378, 1679)), 4, 5, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0068 : BasePool := (.node gPool3p38_pool38Part0066
    gPool3p38_pool38Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0069 : BasePool := (.node gPool3p38_pool38Part0065
    gPool3p38_pool38Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0070 : BasePool := (.leaf ⟨((-2095,
    -1910, -6830), (-4790, 5633, -106), (5230, 4394, -2833)), 4, 5, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0071 : BasePool := (.leaf ⟨((-6895, 406,
    -2642), (-2330, -4495, 5390), (-1310, 5858, 4319)), 4, 5, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0072 : BasePool := (.node gPool3p38_pool38Part0070
    gPool3p38_pool38Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0073 : BasePool := (.leaf ⟨((-4495,
    1090, 5770), (4930, -3247, 4454), (3190, 6554, 1247)), 4, 5, 16, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0074 : BasePool := (.leaf ⟨((2815, 2414,
    6398), (-6530, -1105, 3290), (2030, -6902, 1711)), 4, 6, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0075 : BasePool := (.node gPool3p38_pool38Part0073
    gPool3p38_pool38Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0076 : BasePool := (.node gPool3p38_pool38Part0072
    gPool3p38_pool38Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0077 : BasePool := (.node gPool3p38_pool38Part0069
    gPool3p38_pool38Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0078 : BasePool := (.leaf ⟨((-4465, 5614, 1798), (3170,
    385,
    6670), (4970, 4798, -2639)), 4, 6, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0079 : BasePool := (.leaf ⟨((-1615, 2686, -6698), (6830,
    2785, -530), (2330, -6302, -3089)), 4, 6, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0080 : BasePool := (.node gPool3p38_pool38Part0078
    gPool3p38_pool38Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0081 : BasePool := (.leaf ⟨((5105, 1546, 5122), (-1930,
    7135, -230), (-4990, -1178, 5329)), 4, 6, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0082 : BasePool := (.leaf ⟨((-3505, 2326, 6082), (-3130,
    5455, -3890), (-5710, -4418, -1601)), 4, 6, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0083 : BasePool := (.node gPool3p38_pool38Part0081
    gPool3p38_pool38Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0084 : BasePool := (.node gPool3p38_pool38Part0080
    gPool3p38_pool38Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0085 : BasePool := (.leaf ⟨((335, 7366, 562), (-7030,
    145,
    2290), (2270, -638, 7009)), 4, 6, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0086 : BasePool := (.leaf ⟨((-3745, -182, -6374), (3590,
    6049, -2282), (5270, -4250, -2975)), 4, 6, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0087 : BasePool := (.node gPool3p38_pool38Part0085
    gPool3p38_pool38Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0088 : BasePool := (.leaf ⟨((-4495, -1370, 5710), (-3190,
    6607, -926), (-4930, -3026, -4607)), 4, 6, 13,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0089 : BasePool := (.leaf ⟨((7055, -1190, 1870), (-1190,
    -7297, -154), (1870, -154, -7153)), 4, 6, 17,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0090 : BasePool := (.node gPool3p38_pool38Part0088
    gPool3p38_pool38Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0091 : BasePool := (.node gPool3p38_pool38Part0087
    gPool3p38_pool38Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0092 : BasePool := (.node gPool3p38_pool38Part0084
    gPool3p38_pool38Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0093 : BasePool := (.node gPool3p38_pool38Part0077
    gPool3p38_pool38Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0094 : BasePool := (.leaf ⟨((-1615, 5678, 4454), (4930,
    -2465, 4930), (5270,
    4046, -3247)), 1, 5, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0095 : BasePool := (.leaf ⟨((5185, -4114, -3298), (-4930,
    -5423, -986), (-1870,
    2890, -6545)), 4, 6, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0096 : BasePool := (.node gPool3p38_pool38Part0094
    gPool3p38_pool38Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0097 : BasePool := (.leaf ⟨((-4895, -4730, 2890), (-4370,
    5665, 1870),
    (-3410, -470, -6545)), 1, 0, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0098 : BasePool := (.leaf ⟨((5235, -3276, -4068), (180,
    -5643, 4776), (-5220,
    -3480, -3915)), 0, 5, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0099 : BasePool := (.node gPool3p38_pool38Part0097
    gPool3p38_pool38Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0100 : BasePool := (.node gPool3p38_pool38Part0096
    gPool3p38_pool38Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0101 : BasePool := (.leaf ⟨((6165, 3372, -2304), (4020,
    -4275,
    4500), (720, -5004, -5397)), 0, 5, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0102 : BasePool := (.leaf ⟨((5425, 3850, -3230), (-4270,
    1025,
    -5950), (-2650, 6230, 2975)), 1, 0, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0103 : BasePool := (.node gPool3p38_pool38Part0101
    gPool3p38_pool38Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0104 : BasePool := (.leaf ⟨((-405, -3540, 6480), (4620,
    4941,
    2988), (-5760, 4212, 1941)), 0, 5, 9, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0105 : BasePool := (.leaf ⟨((-1995, -6840, 1980), (-6840,
    1269,
    -2508), (1980, -2508, -6669)), 0, 5, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0106 : BasePool := (.node gPool3p38_pool38Part0104
    gPool3p38_pool38Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0107 : BasePool := (.node gPool3p38_pool38Part0103
    gPool3p38_pool38Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0108 : BasePool := (.node gPool3p38_pool38Part0100
    gPool3p38_pool38Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0109 : BasePool := (.leaf ⟨((1395, -180,
    7260), (4500, -5781, -1008), (5700, 4608, -981)), 0, 5, 15, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0110 : BasePool := (.leaf ⟨((-5455, 3590, 3470),
    (-3130, -6463, 1766), (3890, -166, 6287)), 1, 5, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0111 : BasePool := (.node gPool3p38_pool38Part0109
    gPool3p38_pool38Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0112 : BasePool := (.leaf ⟨((-4495, -3190,
    -4930), (1370, -6607, 3026), (-5710, 926, 4607)), 1, 6, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0113 : BasePool := (.leaf ⟨((4895, -5518, 526),
    (3410, 3551, 5518), (-4370, -3410, 4895)), 2, 5, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0114 : BasePool := (.node gPool3p38_pool38Part0112
    gPool3p38_pool38Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0115 : BasePool := (.node gPool3p38_pool38Part0111
    gPool3p38_pool38Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0116 : BasePool := (.leaf ⟨((-2305,
    -7022, 254), (6110, -1871, 3722), (-3470, 1370, 6385)), 3, 5, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0117 : BasePool := (.leaf ⟨((-5615, -502,
    -4786), (-2630, -5839, 3698), (-4030, 4510, 4255)), 4, 5, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0118 : BasePool := (.node gPool3p38_pool38Part0116
    gPool3p38_pool38Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0119 : BasePool := (.leaf ⟨((5105, 1930,
    4990), (-5350, 1777, 4786), (50, -6914, 2623)), 4, 5, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0120 : BasePool := (.leaf ⟨((5729, -4522, -1190),
    (4522, 4879, 3230), (-1190, -3230, 6545)), 2, 4, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0121 : BasePool := (.node gPool3p38_pool38Part0119
    gPool3p38_pool38Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0122 : BasePool := (.node gPool3p38_pool38Part0118
    gPool3p38_pool38Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0123 : BasePool := (.node gPool3p38_pool38Part0115
    gPool3p38_pool38Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0124 : BasePool := (.node gPool3p38_pool38Part0108
    gPool3p38_pool38Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0125 : BasePool := (.node gPool3p38_pool38Part0093
    gPool3p38_pool38Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0126 : BasePool := (.node gPool3p38_pool38Part0062
    gPool3p38_pool38Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0127 : BasePool := (.leaf ⟨((-145, -4930, 5510), (6554,
    2465, 2378), (-3422, 4930, 4321)), 1, 3, 2,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0128 : BasePool := (.leaf ⟨((-2431, -442, 6970), (-5542,
    -4369, -2210), (4250, -5950, 1105)), 2, 4, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0129 : BasePool := (.node gPool3p38_pool38Part0127
    gPool3p38_pool38Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0130 : BasePool := (.leaf ⟨((2805, -6732, 1224), (-180,
    -1395, -7260), (6840, 2724, -693)), 0, 5, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0131 : BasePool := (.leaf ⟨((895, 6490, -3430), (2690,
    -3505, -5930), (-6830, -530, -2785)), 2, 0, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0132 : BasePool := (.node gPool3p38_pool38Part0130
    gPool3p38_pool38Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0133 : BasePool := (.node gPool3p38_pool38Part0129
    gPool3p38_pool38Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0134 : BasePool := (.leaf ⟨((-1745, -2410, -6770),
    (-5410,
    -4145, 2870), (-4730, 5630, -785)), 3,
    0, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0135 : BasePool := (.leaf ⟨((-1135, -5570, 4730), (-5930,
    -2095, -3890), (4270, -4390, -4145)), 3, 0,
    9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0136 : BasePool := (.node gPool3p38_pool38Part0134
    gPool3p38_pool38Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0137 : BasePool := (.leaf ⟨((-4255, 4030, 4510), (5830,
    1265, 4370), (1610, 6070, -3905)), 4, 0,
    10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0138 : BasePool := (.leaf ⟨((-3939, 5760, -2448), (-5760,
    -2205, 4080), (2448, 4080, 5661)), 0, 3, 1,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0139 : BasePool := (.node gPool3p38_pool38Part0137
    gPool3p38_pool38Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0140 : BasePool := (.node gPool3p38_pool38Part0136
    gPool3p38_pool38Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0141 : BasePool := (.node gPool3p38_pool38Part0133
    gPool3p38_pool38Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0142 : BasePool := (.leaf ⟨((-405, 4620, 5760), (-3540,
    4941, -4212), (-6480, -2988,
    1941)), 0, 5, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0143 : BasePool := (.leaf ⟨((-765, 3480, 6480), (-6120,
    -3915, 1380), (4080, -5220,
    3285)), 0, 0, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0144 : BasePool := (.node gPool3p38_pool38Part0142
    gPool3p38_pool38Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0145 : BasePool := (.leaf ⟨((2805, 3960, 5580), (-6120,
    -1245, 3960), (3060, -6120,
    2805)), 0, 0, 17, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0146 : BasePool := (.leaf ⟨((3295, -4790, 4570), (6610,
    2095, -2570), (370, 5230, 5215)),
    1, 0, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0147 : BasePool := (.node gPool3p38_pool38Part0145
    gPool3p38_pool38Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0148 : BasePool := (.node gPool3p38_pool38Part0144
    gPool3p38_pool38Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0149 : BasePool := (.leaf ⟨((1615, 1870, 6970), (6970,
    -2255, -1010), (1870, 6790,
    -2255)), 1, 0, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0150 : BasePool := (.leaf ⟨((-2815, -3670, 5770), (-6530,
    3295, -1090), (-2030, -5510,
    -4495)), 2, 0, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0151 : BasePool := (.node gPool3p38_pool38Part0149
    gPool3p38_pool38Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0152 : BasePool := (.leaf ⟨((-1055, 4030, 6110), (-2470,
    5615, -4130), (-6890,
    -2630, 545)), 2, 0, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0153 : BasePool := (.leaf ⟨((-5455, 3890, 3130), (-790,
    3905, -6230), (-4930, -4930,
    -2465)), 2, 0, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0154 : BasePool := (.node gPool3p38_pool38Part0152
    gPool3p38_pool38Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0155 : BasePool := (.node gPool3p38_pool38Part0151
    gPool3p38_pool38Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0156 : BasePool := (.node gPool3p38_pool38Part0148
    gPool3p38_pool38Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0157 : BasePool := (.node gPool3p38_pool38Part0141
    gPool3p38_pool38Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0158 : BasePool := (.leaf ⟨((5345, -70, 5110), (-2030,
    -6815, 2030), (4690, -2870, -4945)), 2, 0, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0159 : BasePool := (.leaf ⟨((145, 2630, 6910), (4930,
    -5185,
    1870), (5510, 4570, -1855)), 3, 0, 16, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0160 : BasePool := (.node gPool3p38_pool38Part0158
    gPool3p38_pool38Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0161 : BasePool := (.leaf ⟨((3295, 4790, -4570), (-6610,
    2095, -2570), (-370, 5230, 5215)), 4, 0, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0162 : BasePool := (.leaf ⟨((-405, -3060, -6720), (1836,
    6477,
    -3060), (7152, -1836, 405)), 0, 4, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0163 : BasePool := (.node gPool3p38_pool38Part0161
    gPool3p38_pool38Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0164 : BasePool := (.node gPool3p38_pool38Part0160
    gPool3p38_pool38Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0165 : BasePool := (.leaf ⟨((4275, -1188, 5916), (1980,
    7125, 0), (-5700, 1584, 4437)), 0, 5, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0166 : BasePool := (.leaf ⟨((5355, -5100, 0), (-4620,
    -4851,
    3132),
    (-2160, -2268, -6699)), 0, 5, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0167 : BasePool := (.node gPool3p38_pool38Part0165
    gPool3p38_pool38Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0168 : BasePool := (.leaf ⟨((-2575, 2270, -6550), (-6914,
    -335,
    2602), (502, 7030, 2239)), 1, 3, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0169 : BasePool := (.leaf ⟨((-3233, -5306, -4010), (106,
    4417, -5930),
    (6650, -2650, -1855)), 1, 4, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0170 : BasePool := (.node gPool3p38_pool38Part0168
    gPool3p38_pool38Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0171 : BasePool := (.node gPool3p38_pool38Part0167
    gPool3p38_pool38Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0172 : BasePool := (.node gPool3p38_pool38Part0164
    gPool3p38_pool38Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0173 : BasePool := (.leaf ⟨((-911, 7198, -1430),
    (2210, -1105, -6970), (-6998, -1286, -2015)), 1, 4, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0174 : BasePool := (.leaf ⟨((-6895, -406, 2642),
    (2330, -4495, 5390), (1310, 5858, 4319)), 1, 5, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0175 : BasePool := (.node gPool3p38_pool38Part0173
    gPool3p38_pool38Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0176 : BasePool := (.leaf ⟨((4145, -2410, 5630),
    (-950, 6463, 3466), (-6050, -2666, 3313)), 1, 6, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0177 : BasePool := (.leaf ⟨((7055, 1190, -1870), (1190,
    -7297, -154), (-1870, -154, -7153)), 1, 6, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0178 : BasePool := (.node gPool3p38_pool38Part0176
    gPool3p38_pool38Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0179 : BasePool := (.node gPool3p38_pool38Part0175
    gPool3p38_pool38Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0180 : BasePool := (.leaf ⟨((-7327, 986,
    -170), (-314, -1073, 7310), (950, 7250, 1105)), 2, 4, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0181 : BasePool := (.leaf ⟨((1745, 1490, 7030),
    (-418, -7201, 1630), (7174, -782, -1615)), 2, 4, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0182 : BasePool := (.node gPool3p38_pool38Part0180
    gPool3p38_pool38Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0183 : BasePool := (.leaf ⟨((-4415, 4642,
    -3694), (1870, -3281, -6358), (-5630, -4730, 785)), 2, 5, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0184 : BasePool := (.leaf ⟨((1855, -5642,
    4406), (5510, 4031, 2842), (-4570, 2570, 5215)), 2, 6, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0185 : BasePool := (.node gPool3p38_pool38Part0183
    gPool3p38_pool38Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0186 : BasePool := (.node gPool3p38_pool38Part0182
    gPool3p38_pool38Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0187 : BasePool := (.node gPool3p38_pool38Part0179
    gPool3p38_pool38Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0188 : BasePool := (.node gPool3p38_pool38Part0172
    gPool3p38_pool38Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0189 : BasePool := (.node gPool3p38_pool38Part0157
    gPool3p38_pool38Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0190 : BasePool := (.leaf ⟨((1135, 2182, 6974), (-4730,
    5599, -982), (-5570, -4310, 2255)), 2, 6,
    16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0191 : BasePool := (.leaf ⟨((2975, -3230, -5950), (-3394,
    -6335, 1742), (-5858, 2030, -4031)), 3, 3, 12,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0192 : BasePool := (.node gPool3p38_pool38Part0190
    gPool3p38_pool38Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0193 : BasePool := (.leaf ⟨((-5311, 3298, 3950), (-670,
    5185, -5230), (-5102, -4114, -3425)), 3, 4,
    3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0194 : BasePool := (.leaf ⟨((5599, -982, -4730), (4310,
    -2255, 5570), (-2182, -6974, -1135)), 3, 4, 6,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0195 : BasePool := (.node gPool3p38_pool38Part0193
    gPool3p38_pool38Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0196 : BasePool := (.node gPool3p38_pool38Part0192
    gPool3p38_pool38Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0197 : BasePool := (.leaf ⟨((-6305, -1210, 3670), (2378,
    4321, 5510), (-3046, 5878, -3295)),
    3, 4, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0198 : BasePool := (.leaf ⟨((6145, 2210, -3470), (-3950,
    4913, -3866), (1150, 5066, 5263)), 3, 5,
    3, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0199 : BasePool := (.node gPool3p38_pool38Part0197
    gPool3p38_pool38Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0200 : BasePool := (.leaf ⟨((145, -6670, 3190), (3950,
    2767,
    5606), (-6250, 1594, 3617)), 3, 5,
    8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0201 : BasePool := (.leaf ⟨((145, 3422, -6554), (-590,
    -6529, -3422), (-7370, 590, 145)), 3, 5, 10,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0202 : BasePool := (.node gPool3p38_pool38Part0200
    gPool3p38_pool38Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0203 : BasePool := (.node gPool3p38_pool38Part0199
    gPool3p38_pool38Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0204 : BasePool := (.node gPool3p38_pool38Part0196
    gPool3p38_pool38Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0205 : BasePool := (.leaf ⟨((-2975, -6082, 2974), (-5950,
    799, -4318), (3230, -4130,
    -5215)), 3, 5, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0206 : BasePool := (.leaf ⟨((335, 562, -7366), (2270,
    7009,
    638), (7030, -2290, 145)), 3,
    6, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0207 : BasePool := (.node gPool3p38_pool38Part0205
    gPool3p38_pool38Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0208 : BasePool := (.leaf ⟨((6145, -2470, -3290), (3850,
    5537, 3034), (1450, -4234, 5887)), 3,
    6, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0209 : BasePool := (.leaf ⟨((-6655, -590, 3170), (2290,
    -5983, 3694), (2270, 4306, 5567)), 3, 6, 10,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0210 : BasePool := (.node gPool3p38_pool38Part0208
    gPool3p38_pool38Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0211 : BasePool := (.node gPool3p38_pool38Part0207
    gPool3p38_pool38Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0212 : BasePool := (.leaf ⟨((-1745, -538, -7166), (2410,
    -6991, -62), (-6770, -2350, 1825)),
    3, 6, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0213 : BasePool := (.leaf ⟨((-5455, 4930, 790), (1234,
    2465,
    -6862), (-4838, -4930, -2641)), 4, 3,
    3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0214 : BasePool := (.node gPool3p38_pool38Part0212
    gPool3p38_pool38Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0215 : BasePool := (.leaf ⟨((-961, -5270, 5098), (-6602,
    -1615, -2914), (3190, -4930, -4495)), 4,
    3, 3, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0216 : BasePool := (.leaf ⟨((-4945, -2870, 4690), (2870,
    4033, 5494), (-4690, 5494, -1583)), 4, 5, 10,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0217 : BasePool := (.node gPool3p38_pool38Part0215
    gPool3p38_pool38Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0218 : BasePool := (.node gPool3p38_pool38Part0214
    gPool3p38_pool38Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0219 : BasePool := (.node gPool3p38_pool38Part0211
    gPool3p38_pool38Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0220 : BasePool := (.node gPool3p38_pool38Part0204
    gPool3p38_pool38Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0221 : BasePool := (.leaf ⟨((-3535, -5858, 2806), (2030,
    -4031, -5858),
    (6170, -2030, 3535)), 4, 5, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0222 : BasePool := (.leaf ⟨((-145, -590, -7370), (7250,
    -1457, -26), (-1450,
    -7226, 607)), 4, 5, 15, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0223 : BasePool := (.node gPool3p38_pool38Part0221
    gPool3p38_pool38Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0224 : BasePool := (.leaf ⟨((4145, 2410, -5630), (950,
    6463,
    3466), (6050,
    -2666, 3313)), 4, 6, 15, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0225 : BasePool := (.leaf ⟨((-2465, 6902, 986), (6670,
    2639,
    -1798), (-2030, 290,
    -7105)), 4, 5, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0226 : BasePool := (.node gPool3p38_pool38Part0224
    gPool3p38_pool38Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0227 : BasePool := (.node gPool3p38_pool38Part0223
    gPool3p38_pool38Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0228 : BasePool := (.leaf ⟨((3103, 754, -6670), (6554,
    1247,
    3190), (1450,
    -7250, -145)), 2, 1, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0229 : BasePool := (.leaf ⟨((1247, -3190, -6554), (7250,
    -145, 1450), (-754, -6670,
    3103)), 2, 2, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0230 : BasePool := (.node gPool3p38_pool38Part0228
    gPool3p38_pool38Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0231 : BasePool := (.leaf ⟨((4321, 3422, 4930), (-5510,
    -145, 4930), (2378, -6554,
    2465)), 3, 4, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0232 : BasePool := (.leaf ⟨((-435, -5220, -5220), (180,
    -5235, 5220), (-7380, 180, 435)), 0,
    0, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0233 : BasePool := (.node gPool3p38_pool38Part0231
    gPool3p38_pool38Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0234 : BasePool := (.node gPool3p38_pool38Part0230
    gPool3p38_pool38Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0235 : BasePool := (.node gPool3p38_pool38Part0227
    gPool3p38_pool38Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0236 : BasePool := (.leaf ⟨((1105, 2414, 6902), (-7310,
    527,
    986), (-170,
    -6970, 2465)), 4, 5, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0237 : BasePool := (.leaf ⟨((1105, -2414, -6902), (7310,
    527, 986), (170, -6970,
    2465)), 1, 5, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0238 : BasePool := (.node gPool3p38_pool38Part0236
    gPool3p38_pool38Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0239 : BasePool := (.leaf ⟨((2465, 170, -6970), (-986,
    7327,
    -170), (6902, 986,
    2465)), 1, 1, 0, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0240 : BasePool := (.leaf ⟨((-2975, -3230, 5950), (-6562,
    2975, -1666), (-1666, -5950,
    -4063)), 1, 2, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0241 : BasePool := (.node gPool3p38_pool38Part0239
    gPool3p38_pool38Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0242 : BasePool := (.node gPool3p38_pool38Part0238
    gPool3p38_pool38Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0243 : BasePool := (.leaf ⟨((-3295, 370, -6610), (4570,
    -5215, -2570),
    (-4790, -5230, 2095)), 3, 0, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0244 : BasePool := (.leaf ⟨((1105, 4250, -5950), (3250,
    5105, 4250), (6550,
    -3250, -1105)), 4, 0, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0245 : BasePool := (.node gPool3p38_pool38Part0243
    gPool3p38_pool38Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0246 : BasePool := (.leaf ⟨((-1745, 5990, -3970), (1490,
    -3695, -6230),
    (-7030, -2270, -335)), 4, 0, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0247 : BasePool := (.leaf ⟨((5455, -170, 4990), (-3470,
    5185, 3970),
    (-3590, -5270, 3745)), 1, 0, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0248 : BasePool := (.node gPool3p38_pool38Part0246
    gPool3p38_pool38Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0249 : BasePool := (.node gPool3p38_pool38Part0245
    gPool3p38_pool38Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0250 : BasePool := (.node gPool3p38_pool38Part0242
    gPool3p38_pool38Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0251 : BasePool := (.node gPool3p38_pool38Part0235
    gPool3p38_pool38Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0252 : BasePool := (.node gPool3p38_pool38Part0220
    gPool3p38_pool38Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0253 : BasePool := (.node gPool3p38_pool38Part0189
    gPool3p38_pool38Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0254 : BasePool := (.node gPool3p38_pool38Part0126
    gPool3p38_pool38Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0255 : BasePool := (.leaf ⟨((1105, -4250, 5950), (-3250,
    5105, 4250), (-6550, -3250, -1105)), 1, 0, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0256 : BasePool := (.leaf ⟨((-6145, 3290, -2470), (2210,
    -1105, -6970), (-3470, -6530, -65)), 1, 0, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0257 : BasePool := (.node gPool3p38_pool38Part0255
    gPool3p38_pool38Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0258 : BasePool := (.leaf ⟨((-5375, 4270, -2750), (1850,
    5375, 4730), (4730, 2750, -4975)), 1, 0, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0259 : BasePool := (.leaf ⟨((-2465, 6670, -2030), (-170,
    2095, 7090), (6970, 2410, -545)), 1, 0, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0260 : BasePool := (.node gPool3p38_pool38Part0258
    gPool3p38_pool38Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0261 : BasePool := (.node gPool3p38_pool38Part0257
    gPool3p38_pool38Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0262 : BasePool := (.leaf ⟨((145, -2630, -6910), (-4930,
    -5185, 1870), (-5510, 4570, -1855)), 2, 0,
    9, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0263 : BasePool := (.leaf ⟨((-2015, 1430, 6970), (-3170,
    6305, -2210), (-6370, -3590, -1105)), 3, 0, 1,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0264 : BasePool := (.node gPool3p38_pool38Part0262
    gPool3p38_pool38Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0265 : BasePool := (.leaf ⟨((-785, 4730, -5630), (6770,
    -1745, -2410), (-2870, -5410, -4145)), 3, 0,
    9, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0266 : BasePool := (.leaf ⟨((3745, 290, 6370), (-1610,
    -7105, 1270), (6170, -2030, -3535)), 3, 0, 16,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0267 : BasePool := (.node gPool3p38_pool38Part0265
    gPool3p38_pool38Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0268 : BasePool := (.node gPool3p38_pool38Part0264
    gPool3p38_pool38Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0269 : BasePool := (.node gPool3p38_pool38Part0261
    gPool3p38_pool38Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0270 : BasePool := (.leaf ⟨((4255, 1190, 5930), (2210,
    -7055, -170), (5630, 1870,
    -4415)), 4, 0, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0271 : BasePool := (.leaf ⟨((-5215, 4570, -2570), (370,
    -3295, -6610), (-5230, -4790,
    2095)), 4, 0, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0272 : BasePool := (.node gPool3p38_pool38Part0270
    gPool3p38_pool38Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0273 : BasePool := (.leaf ⟨((2305, 4010, -5770), (-6110,
    -1855, -3730), (-3470,
    5930, 2735)), 4, 0, 9, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0274 : BasePool := (.leaf ⟨((-895, 3850, 6250), (-1150,
    6145, -3950), (-7250, -1450,
    -145)), 4, 0, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0275 : BasePool := (.node gPool3p38_pool38Part0273
    gPool3p38_pool38Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0276 : BasePool := (.node gPool3p38_pool38Part0272
    gPool3p38_pool38Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0277 : BasePool := (.leaf ⟨((2095, -2570, -6610), (5230,
    5215, -370),
    (4790, -4570, 3295)), 2, 0, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0278 : BasePool := (.leaf ⟨((-3295, -370, 6610), (-4570,
    -5215, -2570),
    (4790, -5230, 2095)), 2, 0, 16, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0279 : BasePool := (.node gPool3p38_pool38Part0277
    gPool3p38_pool38Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0280 : BasePool := (.leaf ⟨((145, 230, 7390), (-6670,
    -3185,
    230),
    (3190, -6670, 145)), 3, 0, 12, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0281 : BasePool := (.leaf ⟨((3285, 1380, -6480), (-6396,
    2547, -2700), (1728,
    6804, 2325)), 0, 1, 7, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0282 : BasePool := (.node gPool3p38_pool38Part0280
    gPool3p38_pool38Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0283 : BasePool := (.node gPool3p38_pool38Part0279
    gPool3p38_pool38Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0284 : BasePool := (.node gPool3p38_pool38Part0276
    gPool3p38_pool38Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0285 : BasePool := (.node gPool3p38_pool38Part0269
    gPool3p38_pool38Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0286 : BasePool := (.leaf ⟨((-1827, 6264, -3480),
    (6840, 2595, 1080), (2136, -2952, -6435)), 0, 1, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0287 : BasePool := (.leaf ⟨((-4587, 684, 5760), (5580,
    -1485, 4620), (1584, 7212, 405)), 0, 1, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0288 : BasePool := (.node gPool3p38_pool38Part0286
    gPool3p38_pool38Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0289 : BasePool := (.leaf ⟨((3213, 84, 6660), (-5100,
    -4725, 2520), (4284, -5688, -1995)), 0, 1, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0290 : BasePool := (.leaf ⟨((3213, -3060, -5916), (-6516,
    -2805, -2088), (-1380, 6120, -3915)), 0, 2, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0291 : BasePool := (.node gPool3p38_pool38Part0289
    gPool3p38_pool38Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0292 : BasePool := (.node gPool3p38_pool38Part0288
    gPool3p38_pool38Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0293 : BasePool := (.leaf ⟨((-3939, -5760,
    2448), (5760, -2205, 4080), (-2448, 4080, 5661)), 0, 2, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0294 : BasePool := (.leaf ⟨((4437, 0, 5916),
    (5616, -2325, -4212), (1860, 7020, -1395)), 0, 2, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0295 : BasePool := (.node gPool3p38_pool38Part0293
    gPool3p38_pool38Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0296 : BasePool := (.leaf ⟨((-4725, 3480,
    -4500), (5592, 3915, -2844), (1044, -5220, -5133)), 0, 2, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0297 : BasePool := (.leaf ⟨((6813, -720, 2784),
    (-1584, -6915, 2088), (2400, -2520, -6525)), 0, 2, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0298 : BasePool := (.node gPool3p38_pool38Part0296
    gPool3p38_pool38Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0299 : BasePool := (.node gPool3p38_pool38Part0295
    gPool3p38_pool38Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0300 : BasePool := (.node gPool3p38_pool38Part0292
    gPool3p38_pool38Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0301 : BasePool := (.leaf ⟨((651, -4500, -5832), (-7020,
    1395, -1860), (2232, 5700, -4149)), 0, 2, 11, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0302 : BasePool := (.leaf ⟨((-5835, 1512, -4284), (-2520,
    4725, 5100), (3780, 5484, -3213)), 0, 5, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0303 : BasePool := (.node gPool3p38_pool38Part0301
    gPool3p38_pool38Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0304 : BasePool := (.leaf ⟨((5235, 2988, 4284), (-180,
    6165,
    -4080), (-5220, 2784, 4437)), 0, 5, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0305 : BasePool := (.leaf ⟨((435, -1044, 7308), (7380,
    -117,
    -456), (180, 7320, 1035)), 0, 5, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0306 : BasePool := (.node gPool3p38_pool38Part0304
    gPool3p38_pool38Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0307 : BasePool := (.node gPool3p38_pool38Part0303
    gPool3p38_pool38Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0308 : BasePool := (.leaf ⟨((1265, 4370, 5830), (6070,
    -3905, 1610), (4030, 4510, -4255)), 2, 0, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0309 : BasePool := (.leaf ⟨((-1745, 2410, 6770), (5410,
    -4145, 2870), (4730, 5630, -785)), 2, 0, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0310 : BasePool := (.node gPool3p38_pool38Part0308
    gPool3p38_pool38Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0311 : BasePool := (.leaf ⟨((-2095, 5930, -3890), (5570,
    -1135, -4730), (-4390, -4270, -4145)), 2, 0, 7, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0312 : BasePool := (.leaf ⟨((-1745, 3970, 5990), (-7030,
    335, -2270), (-1490, -6230, 3695)), 2, 0, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0313 : BasePool := (.node gPool3p38_pool38Part0311
    gPool3p38_pool38Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0314 : BasePool := (.node gPool3p38_pool38Part0310
    gPool3p38_pool38Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0315 : BasePool := (.node gPool3p38_pool38Part0307
    gPool3p38_pool38Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0316 : BasePool := (.node gPool3p38_pool38Part0300
    gPool3p38_pool38Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0317 : BasePool := (.node gPool3p38_pool38Part0285
    gPool3p38_pool38Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0318 : BasePool := (.leaf ⟨((-2975, 6770, 50), (-4250,
    -1825, -5770), (-5270, -2350,
    4625)), 4, 0, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0319 : BasePool := (.leaf ⟨((-2763, 516, -6840), (5700,
    4275, -1980), (3816, -6012,
    -1995)), 0, 1, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0320 : BasePool := (.node gPool3p38_pool38Part0318
    gPool3p38_pool38Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0321 : BasePool := (.leaf ⟨((-5661, -2448, -4080), (4752,
    -2589, -5040), (240,
    -6480, 3555)), 0, 1, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0322 : BasePool := (.leaf ⟨((4437, 0, 5916), (-1584,
    -7125,
    1188), (5700, -1980,
    -4275)), 0, 2, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0323 : BasePool := (.node gPool3p38_pool38Part0321
    gPool3p38_pool38Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0324 : BasePool := (.node gPool3p38_pool38Part0320
    gPool3p38_pool38Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0325 : BasePool := (.leaf ⟨((5517, -3780, 3156), (-2844,
    -6315, -2592),
    (4020, 720, -6165)), 0, 2, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0326 : BasePool := (.leaf ⟨((-3573, -4620, 4536), (5964,
    -4365, 252), (2520,
    3780, 5835)), 0, 2, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0327 : BasePool := (.node gPool3p38_pool38Part0325
    gPool3p38_pool38Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0328 : BasePool := (.leaf ⟨((-6435, -1080, -3480), (2952,
    2595, -6264),
    (2136, -6840, -1827)), 0, 2, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0329 : BasePool := (.leaf ⟨((2547, -1380, -6804), (-6396,
    -3285, -1728),
    (-2700, 6480, -2325)), 0, 2, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0330 : BasePool := (.node gPool3p38_pool38Part0328
    gPool3p38_pool38Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0331 : BasePool := (.node gPool3p38_pool38Part0327
    gPool3p38_pool38Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0332 : BasePool := (.node gPool3p38_pool38Part0324
    gPool3p38_pool38Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0333 : BasePool := (.leaf ⟨((-6963, -180, -2484),
    (2484, -1035, -6888), (-180, -7320, 1035)), 0, 2, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0334 : BasePool := (.leaf ⟨((4971, 180, -5472), (1260,
    7155, 1380), (5328, -1860, 4779)), 0, 2, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0335 : BasePool := (.node gPool3p38_pool38Part0333
    gPool3p38_pool38Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0336 : BasePool := (.leaf ⟨((51, 3060, 6732), (4500,
    -5355, 2400), (5868, 4080, -1899)), 0, 3, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0337 : BasePool := (.leaf ⟨((-435, 5220, -5220), (6012,
    3285,
    2784), (4284, -4080, -4437)), 0, 3, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0338 : BasePool := (.node gPool3p38_pool38Part0336
    gPool3p38_pool38Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0339 : BasePool := (.node gPool3p38_pool38Part0335
    gPool3p38_pool38Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0340 : BasePool := (.leaf ⟨((-405, 240, -7380),
    (-1056, -7317, -180), (-7308, 1044, 435)), 0, 4, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0341 : BasePool := (.leaf ⟨((-4587, -684, -5760), (-5580,
    -1485, 4620), (-1584, 7212, 405)), 0, 4, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0342 : BasePool := (.node gPool3p38_pool38Part0340
    gPool3p38_pool38Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0343 : BasePool := (.leaf ⟨((-3915, 6264, -348), (6120,
    3723, -1836), (-1380, -1260, -7155)), 0, 5, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0344 : BasePool := (.leaf ⟨((6435, -1224, 3432), (-1080,
    -7293, -576), (3480, 0, -6525)), 0, 6, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0345 : BasePool := (.node gPool3p38_pool38Part0343
    gPool3p38_pool38Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0346 : BasePool := (.node gPool3p38_pool38Part0342
    gPool3p38_pool38Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0347 : BasePool := (.node gPool3p38_pool38Part0339
    gPool3p38_pool38Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0348 : BasePool := (.node gPool3p38_pool38Part0332
    gPool3p38_pool38Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0349 : BasePool := (.leaf ⟨((-3075, -2448, 6264), (6480,
    765, 3480), (-1800, 6936, 1827)), 0, 6, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0350 : BasePool := (.leaf ⟨((435,
    -1044, -7308), (7380, -117, 456), (-180, -7320, 1035)), 0, 6, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0351 : BasePool := (.node gPool3p38_pool38Part0349
    gPool3p38_pool38Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0352 : BasePool := (.leaf ⟨((-5665, 4730, -470), (4370,
    4895, -3410), (-1870, -2890, -6545)), 2, 0, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0353 : BasePool := (.leaf ⟨((-3075, 1800, 6480), (-4104,
    -6147, -240), (5328, -3696, 3555)), 0, 1, 13, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0354 : BasePool := (.node gPool3p38_pool38Part0352
    gPool3p38_pool38Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0355 : BasePool := (.node gPool3p38_pool38Part0351
    gPool3p38_pool38Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0356 : BasePool := (.leaf ⟨((-6165, -720, -4020), (2304,
    5397, -4500), (3372, -5004, -4275)), 0, 1, 13,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0357 : BasePool := (.leaf ⟨((-867, -3456, -6480), (0,
    -6525,
    3480), (-7344, 408, 765)), 0, 1, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0358 : BasePool := (.node gPool3p38_pool38Part0356
    gPool3p38_pool38Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0359 : BasePool := (.leaf ⟨((-435, 5220, 5220), (4572,
    -3915, 4296), (5796, 3480, -2997)), 0, 2, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0360 : BasePool := (.leaf ⟨((-4437, -5220, 2784), (-4284,
    435, -6012), (4080, -5220, -3285)), 0, 2, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0361 : BasePool := (.node gPool3p38_pool38Part0359
    gPool3p38_pool38Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0362 : BasePool := (.node gPool3p38_pool38Part0358
    gPool3p38_pool38Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0363 : BasePool := (.node gPool3p38_pool38Part0355
    gPool3p38_pool38Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0364 : BasePool := (.leaf ⟨((4437, 0, -5916), (-1584,
    -7125,
    -1188), (-5700, 1980, -4275)),
    0, 3, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0365 : BasePool := (.leaf ⟨((651, 4500, 5832), (7020,
    1395,
    -1860), (-2232, 5700, -4149)), 0, 3, 14,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0366 : BasePool := (.node gPool3p38_pool38Part0364
    gPool3p38_pool38Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0367 : BasePool := (.leaf ⟨((-1395, 180, 7260), (6732,
    2805,
    1224), (-2724, 6840, -693)), 0, 3, 16,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0368 : BasePool := (.leaf ⟨((2691, -6888, 0), (-6888,
    -2691,
    0), (0, 0, -7395)), 0, 4, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0369 : BasePool := (.node gPool3p38_pool38Part0367
    gPool3p38_pool38Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0370 : BasePool := (.node gPool3p38_pool38Part0366
    gPool3p38_pool38Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0371 : BasePool := (.leaf ⟨((1941, 4212, 5760), (-2988,
    -4941, 4620), (6480, -3540, 405)), 0, 4, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0372 : BasePool := (.leaf ⟨((-117, 456, 7380), (-7320,
    1035,
    -180), (-1044, -7308, 435)), 0, 4, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0373 : BasePool := (.node gPool3p38_pool38Part0371
    gPool3p38_pool38Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0374 : BasePool := (.leaf ⟨((1245, 2088, 6984), (2520,
    6525,
    -2400), (-6840, 2784, 387)), 0, 5, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0375 : BasePool := (.leaf ⟨((1485, 684, 7212), (5580,
    4587,
    -1584), (-4620, 5760, 405)), 0, 5, 5, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0376 : BasePool := (.node gPool3p38_pool38Part0374
    gPool3p38_pool38Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0377 : BasePool := (.node gPool3p38_pool38Part0373
    gPool3p38_pool38Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0378 : BasePool := (.node gPool3p38_pool38Part0370
    gPool3p38_pool38Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0379 : BasePool := (.node gPool3p38_pool38Part0363
    gPool3p38_pool38Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0380 : BasePool := (.node gPool3p38_pool38Part0348
    gPool3p38_pool38Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0381 : BasePool := (.node gPool3p38_pool38Part0317
    gPool3p38_pool38Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0382 : BasePool := (.leaf ⟨((-405, -4236, -6048), (3540,
    -5427, 3564), (-6480,
    -2700, 2325)), 0, 5, 14, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0383 : BasePool := (.leaf ⟨((3285, 6012, -2784), (5220,
    -435, 5220), (4080, -4284,
    -4437)), 0, 5, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0384 : BasePool := (.node gPool3p38_pool38Part0382
    gPool3p38_pool38Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0385 : BasePool := (.leaf ⟨((6645, -2088, 2484), (1080,
    -3915, -6180), (3060,
    5916, -3213)), 0, 6, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0386 : BasePool := (.leaf ⟨((51, 4500, 5868), (3060,
    -5355,
    4080), (6732, 2400,
    -1899)), 0, 2, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0387 : BasePool := (.node gPool3p38_pool38Part0385
    gPool3p38_pool38Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0388 : BasePool := (.node gPool3p38_pool38Part0384
    gPool3p38_pool38Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0389 : BasePool := (.leaf ⟨((-3075, -2448, -6264), (6480,
    765, -3480),
    (1800, -6936, 1827)), 0, 5, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0390 : BasePool := (.leaf ⟨((435, 1044, -7308), (-7380,
    -117, -456), (-180,
    7320, 1035)), 0, 5, 14, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0391 : BasePool := (.node gPool3p38_pool38Part0389
    gPool3p38_pool38Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0392 : BasePool := (.leaf ⟨((-6315, -2844, -2592),
    (-3780,
    5517, 3156),
    (720, 4020, -6165)), 0, 5, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0393 : BasePool := (.leaf ⟨((-1485, 1692, 7044), (3780,
    6315, -720), (-6180,
    3456, -2133)), 0, 6, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0394 : BasePool := (.node gPool3p38_pool38Part0392
    gPool3p38_pool38Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0395 : BasePool := (.node gPool3p38_pool38Part0391
    gPool3p38_pool38Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0396 : BasePool := (.node gPool3p38_pool38Part0388
    gPool3p38_pool38Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0397 : BasePool := (.leaf ⟨((-2353, -754, -6970), (-6946,
    1247, 2210), (950, 7250, -1105)), 1, 1, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0398 : BasePool := (.leaf ⟨((-3679, -4522, 4550), (5110,
    1105,
    5230), (-3878, 5746, 2575)), 1, 1, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0399 : BasePool := (.node gPool3p38_pool38Part0397
    gPool3p38_pool38Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0400 : BasePool := (.leaf ⟨((5263, -5066, 1150), (-3866,
    -4913,
    -3950), (3470, 2210, -6145)), 1, 1, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0401 : BasePool := (.leaf ⟨((65, 3470, 6530), (-7058,
    -1919,
    1090),
    (2206, -6242, 3295)), 1, 1, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0402 : BasePool := (.node gPool3p38_pool38Part0400
    gPool3p38_pool38Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0403 : BasePool := (.node gPool3p38_pool38Part0399
    gPool3p38_pool38Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0404 : BasePool := (.leaf ⟨((5345, -4690, 2030), (-3122,
    -671, 6670), (-4046, -5678, -2465)), 1, 1, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0405 : BasePool := (.leaf ⟨((-5777, -2486, -3890), (-986,
    -5423, 4930), (-4510, 4370, 3905)), 1, 1, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0406 : BasePool := (.node gPool3p38_pool38Part0404
    gPool3p38_pool38Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0407 : BasePool := (.leaf ⟨((-6785, -1430, -2570),
    (2858, -1681, -6610), (694, -7058, 2095)), 1, 1, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0408 : BasePool := (.leaf ⟨((3137, 2066, -6370), (4466,
    -5887, 290), (-4990, -3970, -3745)), 1, 1, 11, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0409 : BasePool := (.node gPool3p38_pool38Part0407
    gPool3p38_pool38Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0410 : BasePool := (.node gPool3p38_pool38Part0406
    gPool3p38_pool38Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0411 : BasePool := (.node gPool3p38_pool38Part0403
    gPool3p38_pool38Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0412 : BasePool := (.node gPool3p38_pool38Part0396
    gPool3p38_pool38Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0413 : BasePool := (.leaf ⟨((-2639, 1798, 6670), (-4970,
    4465, -3170), (-4798, -5614, -385)), 1, 1, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0414 : BasePool := (.leaf ⟨((-5599, 2918, -3850), (-1190,
    -6545, -3230), (-4682, -1826, 5425)), 1, 1, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0415 : BasePool := (.node gPool3p38_pool38Part0413
    gPool3p38_pool38Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0416 : BasePool := (.leaf ⟨((-4625, -50, 5770), (1282,
    7201,
    1090), (-5626, 1682, -4495)), 1, 1, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0417 : BasePool := (.leaf ⟨((-2431, 1142, 6890), (-6970,
    65,
    -2470), (-442, -7306, 1055)), 1, 1, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0418 : BasePool := (.node gPool3p38_pool38Part0416
    gPool3p38_pool38Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0419 : BasePool := (.node gPool3p38_pool38Part0415
    gPool3p38_pool38Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0420 : BasePool := (.leaf ⟨((-1615, 2330, 6830), (-6698,
    -3089, -530), (2686, -6302, 2785)), 1, 1, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0421 : BasePool := (.leaf ⟨((-961, 5270, -5098), (6602,
    -1615, -2914), (-3190, -4930, -4495)), 1, 2, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0422 : BasePool := (.node gPool3p38_pool38Part0420
    gPool3p38_pool38Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0423 : BasePool := (.leaf ⟨((-161, 3130, -6698), (6902,
    2465, 986), (2650, -6230, -2975)), 1, 2, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0424 : BasePool := (.leaf ⟨((5665, -4370, 1870), (3214,
    5665, 3502), (-3502, -1870, 6239)), 1, 2, 4, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0425 : BasePool := (.node gPool3p38_pool38Part0423
    gPool3p38_pool38Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0426 : BasePool := (.node gPool3p38_pool38Part0422
    gPool3p38_pool38Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0427 : BasePool := (.node gPool3p38_pool38Part0419
    gPool3p38_pool38Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0428 : BasePool := (.leaf ⟨((-271, -6550, 3422), (-22,
    3425,
    6554), (-7390, 230, -145)), 1,
    2, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0429 : BasePool := (.leaf ⟨((-1489, 5510, -4702), (-6998,
    145, 2386), (1870, 4930, 5185)), 1, 2, 9,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0430 : BasePool := (.node gPool3p38_pool38Part0428
    gPool3p38_pool38Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0431 : BasePool := (.leaf ⟨((3137, -6370, 2066), (4990,
    3745, 3970), (-4466, -290, 5887)), 1, 2, 9,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0432 : BasePool := (.leaf ⟨((-1073, 4570, -5714), (-5510,
    3295, 3670), (4814, 4790, 2927)), 1, 2, 9, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0433 : BasePool := (.node gPool3p38_pool38Part0431
    gPool3p38_pool38Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0434 : BasePool := (.node gPool3p38_pool38Part0430
    gPool3p38_pool38Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0435 : BasePool := (.leaf ⟨((-5329, 230, -5122), (1178,
    -7135, -1546), (-4990, -1930, 5105)), 1, 2,
    12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0436 : BasePool := (.leaf ⟨((-1519, -2590, 6758), (5858,
    -4495, -406), (4250, 5270, 2975)), 1, 2, 12,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0437 : BasePool := (.node gPool3p38_pool38Part0435
    gPool3p38_pool38Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0438 : BasePool := (.leaf ⟨((1121, -7090, 1778), (7022,
    545,
    -2254), (2030, 2030, 6815)), 1, 2, 12,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0439 : BasePool := (.leaf ⟨((191, 2750, -6862), (-5038,
    -4975, -2134), (-5410, 4730, 1745)), 1, 2, 13,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0440 : BasePool := (.node gPool3p38_pool38Part0438
    gPool3p38_pool38Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0441 : BasePool := (.node gPool3p38_pool38Part0437
    gPool3p38_pool38Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0442 : BasePool := (.node gPool3p38_pool38Part0434
    gPool3p38_pool38Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0443 : BasePool := (.node gPool3p38_pool38Part0427
    gPool3p38_pool38Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0444 : BasePool := (.node gPool3p38_pool38Part0412
    gPool3p38_pool38Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0445 : BasePool := (.leaf ⟨((6385, 70, 3730), (-2534,
    -5345,
    4438),
    (2738, -5110, -4591)), 1, 2, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0446 : BasePool := (.leaf ⟨((3793, -530, -6326), (5710,
    3505, 3130), (2774,
    -6490, 2207)), 1, 2, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0447 : BasePool := (.node gPool3p38_pool38Part0445
    gPool3p38_pool38Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0448 : BasePool := (.leaf ⟨((-401, -3470, -6518), (4318,
    5185, -3026),
    (5990, -3970, 1745)), 1, 2, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0449 : BasePool := (.leaf ⟨((5423, -4990, 614), (4930,
    5455,
    790), (-986,
    -170, 7327)), 1, 2, 17, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0450 : BasePool := (.node gPool3p38_pool38Part0448
    gPool3p38_pool38Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0451 : BasePool := (.node gPool3p38_pool38Part0447
    gPool3p38_pool38Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0452 : BasePool := (.leaf ⟨((799, -1010, 7282), (782,
    7295,
    926),
    (-7310, 670, 895)), 1, 2, 18, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0453 : BasePool := (.leaf ⟨((7297, -1190, 154), (-1190,
    -7055, 1870), (-154,
    -1870, -7153)), 1, 3, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0454 : BasePool := (.node gPool3p38_pool38Part0452
    gPool3p38_pool38Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0455 : BasePool := (.leaf ⟨((-4961, 4930, -2402), (898,
    -2465, -6914),
    (-5410, -4930, 1055)), 1, 3, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0456 : BasePool := (.leaf ⟨((-7135, 530, -1870), (1406,
    -3505, -6358),
    (-1342, -6490, 3281)), 1, 3, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0457 : BasePool := (.node gPool3p38_pool38Part0455
    gPool3p38_pool38Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0458 : BasePool := (.node gPool3p38_pool38Part0454
    gPool3p38_pool38Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0459 : BasePool := (.node gPool3p38_pool38Part0451
    gPool3p38_pool38Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0460 : BasePool := (.leaf ⟨((1153, 4510, 5746),
    (5630, -4255, 2210), (4654, 4030, -4097)), 1, 3, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0461 : BasePool := (.leaf ⟨((1745, 4730, -5410), (-2134,
    -4975, -5038), (-6862, 2750, 191)), 1, 3, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0462 : BasePool := (.node gPool3p38_pool38Part0460
    gPool3p38_pool38Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0463 : BasePool := (.leaf ⟨((-3199, -2650, -6118),
    (-5018, 5425, 274), (4390, 4270, -4145)), 1, 3, 8, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0464 : BasePool := (.leaf ⟨((-1327, 2030, 6986), (5390,
    -4495, 2330), (4886, 5510, -673)), 1, 3, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0465 : BasePool := (.node gPool3p38_pool38Part0463
    gPool3p38_pool38Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0466 : BasePool := (.node gPool3p38_pool38Part0462
    gPool3p38_pool38Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0467 : BasePool := (.leaf ⟨((2513, 5930, -3634),
    (-1610, 4255, 5830), (6766, -1190, 2737)), 1, 3, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0468 : BasePool := (.leaf ⟨((-6271, 3470, -1822), (478,
    -2735, -6854), (-3890, -5930, 2095)), 1, 3, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0469 : BasePool := (.node gPool3p38_pool38Part0467
    gPool3p38_pool38Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0470 : BasePool := (.leaf ⟨((1343, 1190, -7174),
    (-5110, 5345, -70), (5174, 4970, 1793)), 1, 3, 12, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0471 : BasePool := (.leaf ⟨((2641, -1910, -6638), (-6362,
    2095, -3134), (2690, 6830, -895)), 1, 3, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0472 : BasePool := (.node gPool3p38_pool38Part0470
    gPool3p38_pool38Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0473 : BasePool := (.node gPool3p38_pool38Part0469
    gPool3p38_pool38Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0474 : BasePool := (.node gPool3p38_pool38Part0466
    gPool3p38_pool38Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0475 : BasePool := (.node gPool3p38_pool38Part0459
    gPool3p38_pool38Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0476 : BasePool := (.leaf ⟨((-2641, -790, -6862), (4838,
    -5455, -1234), (-4930, -4930, 2465)), 1, 3, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0477 : BasePool := (.leaf ⟨((1615, 1630, 7030), (7106,
    -1615, -1258), (1258, 7030, -1919)), 1, 3, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0478 : BasePool := (.node gPool3p38_pool38Part0476
    gPool3p38_pool38Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0479 : BasePool := (.leaf ⟨((2465, -3430, -6070), (-986,
    -6545, 3298), (-6902, -290, -2639)), 1, 3, 18, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0480 : BasePool := (.leaf ⟨((-2015, 6970, -1430), (6358,
    2431, 2890), (3194, -442, -6655)), 1, 4, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0481 : BasePool := (.node gPool3p38_pool38Part0479
    gPool3p38_pool38Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0482 : BasePool := (.node gPool3p38_pool38Part0478
    gPool3p38_pool38Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0483 : BasePool := (.leaf ⟨((-6641, 1738, -2750), (3190,
    4705, -4730), (638, -5434, -4975)), 1, 4,
    5, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0484 : BasePool := (.leaf ⟨((-1679, 6022, -3950), (4790,
    -2095, -5230), (-5378, -3746, -3425)), 1, 4, 12,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0485 : BasePool := (.node gPool3p38_pool38Part0483
    gPool3p38_pool38Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0486 : BasePool := (.leaf ⟨((4561, 4102, -4130), (3290,
    -6145, -2470), (-4802, -314, -5615)), 1, 4,
    12, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0487 : BasePool := (.leaf ⟨((-4159, -2338, -5650),
    (-6110,
    1855, 3730), (238, 6766, -2975)), 1, 4, 16,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0488 : BasePool := (.node gPool3p38_pool38Part0486
    gPool3p38_pool38Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0489 : BasePool := (.node gPool3p38_pool38Part0485
    gPool3p38_pool38Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0490 : BasePool := (.node gPool3p38_pool38Part0482
    gPool3p38_pool38Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0491 : BasePool := (.leaf ⟨((5423, 2486, 4370), (-986,
    -5777, 4510), (4930, -3890,
    -3905)), 1, 4, 17, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0492 : BasePool := (.leaf ⟨((-1615, 5270, -4930), (1258,
    -4769, -5510), (-7106, -2042,
    145)), 1, 4, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0493 : BasePool := (.node gPool3p38_pool38Part0491
    gPool3p38_pool38Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0494 : BasePool := (.leaf ⟨((2465, 2030, -6670), (5678,
    3521, 3170), (4046, -6178,
    -385)), 1, 4, 18, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0495 : BasePool := (.leaf ⟨((6385, -3338, 1666), (70,
    3409,
    6562), (-3730, -5650, 2975)),
    1, 5, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0496 : BasePool := (.node gPool3p38_pool38Part0494
    gPool3p38_pool38Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0497 : BasePool := (.node gPool3p38_pool38Part0493
    gPool3p38_pool38Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0498 : BasePool := (.leaf ⟨((-385, -6178, 4046), (3170,
    3521, 5678), (-6670, 2030,
    2465)), 1, 5, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0499 : BasePool := (.leaf ⟨((-5425, 5006, -442), (-3230,
    -2975, 5950), (3850, 4558, 4369)),
    1, 5, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0500 : BasePool := (.node gPool3p38_pool38Part0498
    gPool3p38_pool38Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0501 : BasePool := (.leaf ⟨((-3695, 6154, -1778), (6230,
    2975, -2650), (-1490, -2822,
    -6671)), 1, 5, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0502 : BasePool := (.leaf ⟨((545, 2630, 6890), (-2410,
    6593,
    -2326), (-6970, -2074, 1343)),
    1, 5, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0503 : BasePool := (.node gPool3p38_pool38Part0501
    gPool3p38_pool38Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0504 : BasePool := (.node gPool3p38_pool38Part0500
    gPool3p38_pool38Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0505 : BasePool := (.node gPool3p38_pool38Part0497
    gPool3p38_pool38Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0506 : BasePool := (.node gPool3p38_pool38Part0490
    gPool3p38_pool38Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0507 : BasePool := (.node gPool3p38_pool38Part0475
    gPool3p38_pool38Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0508 : BasePool := (.node gPool3p38_pool38Part0444
    gPool3p38_pool38Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0509 : BasePool := (.node gPool3p38_pool38Part0381
    gPool3p38_pool38Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p38_pool38Part0510 : BasePool := (.node gPool3p38_pool38Part0254
    gPool3p38_pool38Part0509)

/-- Generated certificate root. -/
noncomputable def pool38 : BasePool := gPool3p38_pool38Part0510

theorem pool38_ok : poolValid 17 29 dirs17 dirs29 pool38 = true := by
  decide +kernel

end Sun273568.Quad.Geo3
