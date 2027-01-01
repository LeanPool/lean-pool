/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable3

/-! # Quad Geo Pool3p55 -/

@[expose] public section

namespace Sun273568.Quad.Geo3
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool55` for the quad geo pool3p55 case. -/
noncomputable abbrev gPool3p55_pool55Part0000 : BasePool := (.leaf ⟨((-6767, 1450, -2606), (2630,
    -145, -6910), (-1406, -7250, -383)), 1, 2, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0001 : BasePool := (.leaf ⟨((3377, -3430, -5614), (6230,
    3695,
    1490), (2114, -5410, 4577)), 1, 2, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0002 : BasePool := (.node gPool3p55_pool55Part0000
    gPool3p55_pool55Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0003 : BasePool := (.leaf ⟨((-2305, 3470, 6110), (-254,
    6385,
    -3722), (-7022, -1370, -1871)), 1, 2, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0004 : BasePool := (.leaf ⟨((4255, 5830, -1610), (-6026,
    4255,
    -518), (518, 1610, 7199)), 1, 2, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0005 : BasePool := (.node gPool3p55_pool55Part0003
    gPool3p55_pool55Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0006 : BasePool := (.node gPool3p55_pool55Part0002
    gPool3p55_pool55Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0007 : BasePool := (.leaf ⟨((-2815, 2030, 6530), (-526,
    -7105, 1982), (6818, 290, 2849)), 1, 2, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0008 : BasePool := (.leaf ⟨((7055, 2030, 890), (1666,
    -6815,
    2338), (1462, -2030, -6959)), 1, 2, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0009 : BasePool := (.node gPool3p55_pool55Part0007
    gPool3p55_pool55Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0010 : BasePool := (.leaf ⟨((3263, 170, -6634), (6550,
    1105,
    3250), (1066, -7310, 337)), 1, 3, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0011 : BasePool := (.leaf ⟨((5119, -5270, -842), (5158,
    5185, -1094),
    (1370, 170, 7265)), 1, 3, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0012 : BasePool := (.node gPool3p55_pool55Part0010
    gPool3p55_pool55Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0013 : BasePool := (.node gPool3p55_pool55Part0009
    gPool3p55_pool55Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0014 : BasePool := (.node gPool3p55_pool55Part0006
    gPool3p55_pool55Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0015 : BasePool := (.leaf ⟨((6913, -2030, 1666), (2590,
    4495, -5270), (434, 5510, 4913)), 1, 3, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0016 : BasePool := (.leaf ⟨((-5423, 4930, -986), (4370,
    3905,
    -4510), (-2486, -3890, -5777)), 1, 3, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0017 : BasePool := (.node gPool3p55_pool55Part0015
    gPool3p55_pool55Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0018 : BasePool := (.leaf ⟨((3505, -5930, -2690), (-4874,
    -4415, 3382), (-4318, 170, -6001)), 1, 3, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0019 : BasePool := (.leaf ⟨((7343, 50, -874), (-290,
    7105,
    -2030), (826, 2050, 7057)), 1, 3, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0020 : BasePool := (.node gPool3p55_pool55Part0018
    gPool3p55_pool55Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0021 : BasePool := (.node gPool3p55_pool55Part0017
    gPool3p55_pool55Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0022 : BasePool := (.leaf ⟨((6433, 2650, 2506),
    (-2330, 6895, -1310), (-2806, 350, 6833)), 1, 3, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0023 : BasePool := (.leaf ⟨((4945, -2870, 4690),
    (-5306, -4145, 3058), (1442, -5410, -4831)), 1, 3, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0024 : BasePool := (.node gPool3p55_pool55Part0022
    gPool3p55_pool55Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0025 : BasePool := (.leaf ⟨((-6511, -2350,
    -2602), (3502, -4625, -4586), (-170, -5270, 5185)), 1, 3, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0026 : BasePool := (.leaf ⟨((6913, 1666,
    -2030), (434, 4913, 5510), (2590, -5270, 4495)), 1, 4, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0027 : BasePool := (.node gPool3p55_pool55Part0025
    gPool3p55_pool55Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0028 : BasePool := (.node gPool3p55_pool55Part0024
    gPool3p55_pool55Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0029 : BasePool := (.node gPool3p55_pool55Part0021
    gPool3p55_pool55Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0030 : BasePool := (.node gPool3p55_pool55Part0014
    gPool3p55_pool55Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0031 : BasePool := (.leaf ⟨((-7135, -1870, 530), (-1342,
    3281, -6490), (1406, -6358, -3505)), 1, 4, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0032 : BasePool := (.leaf ⟨((3263, -6634, 170), (1066,
    337,
    -7310), (6550, 3250, 1105)), 1, 4, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0033 : BasePool := (.node gPool3p55_pool55Part0031
    gPool3p55_pool55Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0034 : BasePool := (.leaf ⟨((-2255, 6790, 1870), (6182,
    2849, -2890), (-3374, 682, -6545)), 1, 4, 4, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0035 : BasePool := (.leaf ⟨((5119, -842, -5270), (1370,
    7265, 170), (5158, -1094, 5185)), 1, 4, 4, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0036 : BasePool := (.node gPool3p55_pool55Part0034
    gPool3p55_pool55Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0037 : BasePool := (.node gPool3p55_pool55Part0033
    gPool3p55_pool55Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0038 : BasePool := (.leaf ⟨((-5423, -986, 4930), (-2486,
    -5777, -3890), (4370, -4510, 3905)), 1, 4, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0039 : BasePool := (.leaf ⟨((3505, -2690, -5930), (-4318,
    -6001, 170), (-4874, 3382, -4415)), 1, 4, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0040 : BasePool := (.node gPool3p55_pool55Part0038
    gPool3p55_pool55Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0041 : BasePool := (.leaf ⟨((7183, 706, -1610), (994,
    -7217,
    1270), (-1450, -1450, -7105)), 1, 4, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0042 : BasePool := (.leaf ⟨((4945, 4690, -2870), (1442,
    -4831, -5410), (-5306, 3058, -4145)), 1, 4, 12, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0043 : BasePool := (.node gPool3p55_pool55Part0041
    gPool3p55_pool55Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0044 : BasePool := (.node gPool3p55_pool55Part0040
    gPool3p55_pool55Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0045 : BasePool := (.node gPool3p55_pool55Part0037
    gPool3p55_pool55Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0046 : BasePool := (.leaf ⟨((7343, -874, 50), (826, 7057,
    2050), (-290, -2030, 7105)), 1, 4,
    15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0047 : BasePool := (.leaf ⟨((-6511, -2602, -2350), (-170,
    5185, -5270), (3502, -4586, -4625)), 1, 4, 18,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0048 : BasePool := (.node gPool3p55_pool55Part0046
    gPool3p55_pool55Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0049 : BasePool := (.leaf ⟨((-2735, 6826, -782), (-5770,
    -1825, 4250), (3730, 2182, 6001)), 1, 5, 1,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0050 : BasePool := (.leaf ⟨((5455, 4930, 790), (-4990,
    5423,
    614), (-170, -986, 7327)), 1, 5, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0051 : BasePool := (.node gPool3p55_pool55Part0049
    gPool3p55_pool55Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0052 : BasePool := (.node gPool3p55_pool55Part0048
    gPool3p55_pool55Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0053 : BasePool := (.leaf ⟨((3695, -4930, -4090), (2270,
    5423, -4486), (5990, 986, 4223)), 1, 5, 3,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0054 : BasePool := (.leaf ⟨((6655, 2890, -1430), (-3190,
    5423, -3886), (-470, 4114, 6127)), 1, 5, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0055 : BasePool := (.node gPool3p55_pool55Part0053
    gPool3p55_pool55Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0056 : BasePool := (.leaf ⟨((5345, -4690, 2030), (-3010,
    -5263, -4234), (4130, 2234, -5713)), 1, 5, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0057 : BasePool := (.leaf ⟨((2975, -4102, -5386), (-4250,
    -5711, 2002), (-5270, 2290, -4655)), 1, 5, 17,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0058 : BasePool := (.node gPool3p55_pool55Part0056
    gPool3p55_pool55Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0059 : BasePool := (.node gPool3p55_pool55Part0055
    gPool3p55_pool55Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0060 : BasePool := (.node gPool3p55_pool55Part0052
    gPool3p55_pool55Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0061 : BasePool := (.node gPool3p55_pool55Part0045
    gPool3p55_pool55Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0062 : BasePool := (.node gPool3p55_pool55Part0030
    gPool3p55_pool55Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0063 : BasePool := (.leaf ⟨((1105, -7190, 1330), (-4250,
    463, 6034),
    (-5950, -1666, -4063)), 1, 5, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0064 : BasePool := (.leaf ⟨((-7055, 1930, 1090), (-170,
    -4097, 6154),
    (2210, 5846, 3953)), 1, 5, 18, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0065 : BasePool := (.node gPool3p55_pool55Part0063
    gPool3p55_pool55Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0066 : BasePool := (.leaf ⟨((5345, 2030, -4690), (4130,
    -5713, 2234),
    (-3010, -4234, -5263)), 1, 6, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0067 : BasePool := (.leaf ⟨((4145, 2870, -5410), (1450,
    5887, 4234), (5950,
    -3434, 2737)), 1, 6, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0068 : BasePool := (.node gPool3p55_pool55Part0066
    gPool3p55_pool55Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0069 : BasePool := (.node gPool3p55_pool55Part0065
    gPool3p55_pool55Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0070 : BasePool := (.leaf ⟨((3905, -6070, 1610), (6230,
    3983, -94),
    (-790, 1406, 7217)), 1, 6, 15, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0071 : BasePool := (.leaf ⟨((2975, -5386, -4102), (-5270,
    -4655, 2290),
    (-4250, 2002, -5711)), 1, 6, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0072 : BasePool := (.node gPool3p55_pool55Part0070
    gPool3p55_pool55Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0073 : BasePool := (.leaf ⟨((5999, -4318, -230), (-2030,
    -2465,
    -6670), (3818, 5474, -3185)), 2, 1, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0074 : BasePool := (.leaf ⟨((-7135, -1930, -230), (-698,
    3361,
    -6550), (1814, -6298, -3425)), 2, 1, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0075 : BasePool := (.node gPool3p55_pool55Part0073
    gPool3p55_pool55Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0076 : BasePool := (.node gPool3p55_pool55Part0072
    gPool3p55_pool55Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0077 : BasePool := (.node gPool3p55_pool55Part0069
    gPool3p55_pool55Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0078 : BasePool := (.leaf ⟨((6481, 958,
    -3430), (-370, 7265, 1330), (3542, -994, 6415)), 2, 1, 9, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0079 : BasePool := (.leaf ⟨((-4927, 4814, -2690),
    (-4286, -1073, 5930), (3470, 5510, 3505)), 2, 1, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0080 : BasePool := (.node gPool3p55_pool55Part0078
    gPool3p55_pool55Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0081 : BasePool := (.leaf ⟨((-5839, 3698,
    -2630), (-4510, -4255, 4030), (502, 4786, 5615)), 2, 1, 11, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0082 : BasePool := (.leaf ⟨((-6785, -1430,
    2570), (2858, -1681, 6610), (-694, 7058, 2095)), 2, 1, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0083 : BasePool := (.node gPool3p55_pool55Part0081
    gPool3p55_pool55Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0084 : BasePool := (.node gPool3p55_pool55Part0080
    gPool3p55_pool55Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0085 : BasePool := (.leaf ⟨((-3535, 6170, -2030), (-4838,
    -959, 5510), (4334, 3962, 4495)), 2, 1, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0086 : BasePool := (.leaf ⟨((-1247, 754, 7250), (2546,
    -6847, 1150), (6830, 2690, 895)), 2, 1, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0087 : BasePool := (.node gPool3p55_pool55Part0085
    gPool3p55_pool55Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0088 : BasePool := (.leaf ⟨((-7183, -994, 1450), (-706,
    7217, 1450), (-1610, 1270, -7105)), 2, 1, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0089 : BasePool := (.leaf ⟨((6671, 1778, 2650), (-1490,
    -3695, 6230), (2822, -6154, -2975)), 2, 1, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0090 : BasePool := (.node gPool3p55_pool55Part0088
    gPool3p55_pool55Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0091 : BasePool := (.node gPool3p55_pool55Part0087
    gPool3p55_pool55Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0092 : BasePool := (.node gPool3p55_pool55Part0084
    gPool3p55_pool55Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0093 : BasePool := (.node gPool3p55_pool55Part0077
    gPool3p55_pool55Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0094 : BasePool := (.leaf ⟨((-6385, -3130, -2030), (3178,
    -6671, 290), (-1954, -622, 7105)),
    2, 1, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0095 : BasePool := (.leaf ⟨((7217, 1406, 790), (94,
    -3983,
    6230), (1610, -6070, -3905)), 2, 1, 16,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0096 : BasePool := (.node gPool3p55_pool55Part0094
    gPool3p55_pool55Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0097 : BasePool := (.leaf ⟨((6239, 2, 3970), (2210,
    -6145,
    -3470), (3298, 4114, -5185)), 2, 1, 17,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0098 : BasePool := (.leaf ⟨((-799, 3218, 6610), (-7310,
    -1055, -370), (782, -6574, 3295)), 2, 1, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0099 : BasePool := (.node gPool3p55_pool55Part0097
    gPool3p55_pool55Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0100 : BasePool := (.node gPool3p55_pool55Part0096
    gPool3p55_pool55Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0101 : BasePool := (.leaf ⟨((6511, -170, -3502), (2602,
    5185, 4586), (2350, -5270, 4625)), 2, 2, 2,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0102 : BasePool := (.leaf ⟨((-2015, 6970, 1430), (1286,
    -1105, 7198), (6998, 2210, -911)), 2, 2, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0103 : BasePool := (.node gPool3p55_pool55Part0101
    gPool3p55_pool55Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0104 : BasePool := (.leaf ⟨((-6463, 2210, -2834), (-3250,
    -1105, 6550), (1534, 6970, 1937)), 2, 2, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0105 : BasePool := (.leaf ⟨((-6529, 590, -3422), (-3422,
    145, 6554), (590, 7370, 145)), 2, 2, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0106 : BasePool := (.node gPool3p55_pool55Part0104
    gPool3p55_pool55Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0107 : BasePool := (.node gPool3p55_pool55Part0103
    gPool3p55_pool55Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0108 : BasePool := (.node gPool3p55_pool55Part0100
    gPool3p55_pool55Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0109 : BasePool := (.leaf ⟨((4913, 2210, -5066), (3950,
    -6145, 1150), (-3866, -3470, -5263)), 2, 2,
    10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0110 : BasePool := (.leaf ⟨((4463, -3850, -4466), (3850,
    6145, -1450), (4466, -1450, 5713)), 2, 2, 11,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0111 : BasePool := (.node gPool3p55_pool55Part0109
    gPool3p55_pool55Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0112 : BasePool := (.leaf ⟨((7343, 50, 874), (-290, 7105,
    2030), (-826, -2050, 7057)), 2, 2, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0113 : BasePool := (.leaf ⟨((-6385, -3730, 70), (1666,
    -2975, -6562), (3338, -5650, 3409)), 2, 2, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0114 : BasePool := (.node gPool3p55_pool55Part0112
    gPool3p55_pool55Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0115 : BasePool := (.node gPool3p55_pool55Part0111
    gPool3p55_pool55Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0116 : BasePool := (.leaf ⟨((-7201, 1490, -782), (-418,
    1745, 7174), (1630, 7030, -1615)), 2, 3, 4,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0117 : BasePool := (.leaf ⟨((-2095, 2570, 6610), (-694,
    6785, -2858), (-7058, -1430, -1681)), 2, 3, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0118 : BasePool := (.node gPool3p55_pool55Part0116
    gPool3p55_pool55Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0119 : BasePool := (.leaf ⟨((1393, -4130, -5974), (-7090,
    545, -2030), (1574, 6110, -3857)), 2, 3, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0120 : BasePool := (.leaf ⟨((4033, -5990, -1594), (-4730,
    -1745, -5410), (4006, 3970, -4783)), 2, 3, 15,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0121 : BasePool := (.node gPool3p55_pool55Part0119
    gPool3p55_pool55Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0122 : BasePool := (.node gPool3p55_pool55Part0118
    gPool3p55_pool55Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0123 : BasePool := (.node gPool3p55_pool55Part0115
    gPool3p55_pool55Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0124 : BasePool := (.node gPool3p55_pool55Part0108
    gPool3p55_pool55Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0125 : BasePool := (.node gPool3p55_pool55Part0093
    gPool3p55_pool55Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0126 : BasePool := (.node gPool3p55_pool55Part0062
    gPool3p55_pool55Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0127 : BasePool := (.leaf ⟨((6305, -2014, 3298), (3170,
    6305, -2210), (-2210, 3298, 6239)), 2, 5, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0128 : BasePool := (.leaf ⟨((4465, -446, -5878), (-5570,
    2095,
    -4390), (1930, 7078, 929)), 2, 5, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0129 : BasePool := (.node gPool3p55_pool55Part0127
    gPool3p55_pool55Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0130 : BasePool := (.leaf ⟨((-3295, 6242, 2206), (-1090,
    1919,
    -7058), (-6530, -3470, 65)), 2, 5, 11, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0131 : BasePool := (.leaf ⟨((4655, -5386, 2002), (-5270,
    -2975,
    4250), (-2290, -4102, -5711)), 2, 5, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0132 : BasePool := (.node gPool3p55_pool55Part0130
    gPool3p55_pool55Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0133 : BasePool := (.node gPool3p55_pool55Part0129
    gPool3p55_pool55Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0134 : BasePool := (.leaf ⟨((3695, -502, -6386),
    (-4090, 5489, -2798), (4930, 4930, 2465)), 2, 5, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0135 : BasePool := (.leaf ⟨((6545, 1670, 3010), (-2890,
    -847, 6754), (1870, -7154, -97)), 2, 5, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0136 : BasePool := (.node gPool3p55_pool55Part0134
    gPool3p55_pool55Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0137 : BasePool := (.leaf ⟨((-1105, 5378, 4954), (-7310,
    -929, -622), (170, -4990, 5455)), 2, 5, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0138 : BasePool := (.leaf ⟨((7105, 1798, 986), (1610,
    -2689,
    -6698), (-1270, 6650, -2975)), 2, 6, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0139 : BasePool := (.node gPool3p55_pool55Part0137
    gPool3p55_pool55Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0140 : BasePool := (.node gPool3p55_pool55Part0136
    gPool3p55_pool55Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0141 : BasePool := (.node gPool3p55_pool55Part0133
    gPool3p55_pool55Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0142 : BasePool := (.leaf ⟨((-1055, 6574,
    3218), (-370, -3295, 6610), (7310, 782, 799)), 2, 6, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0143 : BasePool := (.leaf ⟨((1745, -2410, -6770),
    (7030, 2017, 1094), (1490, -6694, 2767)), 2, 6, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0144 : BasePool := (.node gPool3p55_pool55Part0142
    gPool3p55_pool55Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0145 : BasePool := (.leaf ⟨((-5345, -2534,
    -4438), (70, 6385, -3730), (5110, -2738, -4591)), 2, 6, 8, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0146 : BasePool := (.leaf ⟨((-3535, 5858, 2806),
    (-2030, -4031, 5858), (6170, 2030, 3535)), 2, 6, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0147 : BasePool := (.node gPool3p55_pool55Part0145
    gPool3p55_pool55Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0148 : BasePool := (.node gPool3p55_pool55Part0144
    gPool3p55_pool55Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0149 : BasePool := (.leaf ⟨((-1055, 5626,
    4682), (-1370, 4495, -5710), (-7190, -1682, 401)), 2, 6, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0150 : BasePool := (.leaf ⟨((-1055, 4030, 6110),
    (-4030, -5473, 2914), (6110, -2914, 2977)), 2, 6, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0151 : BasePool := (.node gPool3p55_pool55Part0149
    gPool3p55_pool55Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0152 : BasePool := (.leaf ⟨((-7135, 1406,
    1342), (530, -3505, 6490), (1870, 6358, 3281)), 2, 6, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0153 : BasePool := (.leaf ⟨((7265, 1286, 502),
    (-1370, 6385, 3470), (170, -3502, 6511)), 2, 6, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0154 : BasePool := (.node gPool3p55_pool55Part0152
    gPool3p55_pool55Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0155 : BasePool := (.node gPool3p55_pool55Part0151
    gPool3p55_pool55Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0156 : BasePool := (.node gPool3p55_pool55Part0148
    gPool3p55_pool55Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0157 : BasePool := (.node gPool3p55_pool55Part0141
    gPool3p55_pool55Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0158 : BasePool := (.leaf ⟨((6145, 4102, 314), (-3290,
    4561,
    4802), (2470, -4130, 5615)), 2, 6, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0159 : BasePool := (.leaf ⟨((6511, -3502, -170), (2350,
    4625, -5270), (2602, 4586, 5185)), 3, 1, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0160 : BasePool := (.node gPool3p55_pool55Part0158
    gPool3p55_pool55Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0161 : BasePool := (.leaf ⟨((-2015, 1430, 6970), (6998,
    -911, 2210), (1286, 7198, -1105)), 3, 1, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0162 : BasePool := (.leaf ⟨((5119,
    842, -5270), (-1370, 7265, -170), (5158, 1094, 5185)), 3, 1, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0163 : BasePool := (.node gPool3p55_pool55Part0161
    gPool3p55_pool55Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0164 : BasePool := (.node gPool3p55_pool55Part0160
    gPool3p55_pool55Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0165 : BasePool := (.leaf ⟨((-4097, 4454, -4250), (-2746,
    3247, 6050), (5510, 4930, -145)), 3, 1, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0166 : BasePool := (.leaf ⟨((-6719, -2842, 1210), (-2870,
    6815, 70), (-1142, -406, -7295)), 3, 1, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0167 : BasePool := (.node gPool3p55_pool55Part0165
    gPool3p55_pool55Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0168 : BasePool := (.leaf ⟨((5521, -1822, 4570), (4030,
    5615, -2630), (-2822, 4454, 5185)), 3, 1, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0169 : BasePool := (.leaf ⟨((4463, -4466, -3850), (4466,
    5713, -1450), (3850, -1450, 6145)), 3, 1, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0170 : BasePool := (.node gPool3p55_pool55Part0168
    gPool3p55_pool55Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0171 : BasePool := (.node gPool3p55_pool55Part0167
    gPool3p55_pool55Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0172 : BasePool := (.node gPool3p55_pool55Part0164
    gPool3p55_pool55Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0173 : BasePool := (.leaf ⟨((6385, -670, 3670), (-2942,
    3569, 5770), (-2294, -6442, 2815)), 3, 1,
    11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0174 : BasePool := (.leaf ⟨((4913, -5066, 2210), (-3866,
    -5263, -3470), (3950, 1150, -6145)), 3, 1, 13,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0175 : BasePool := (.node gPool3p55_pool55Part0173
    gPool3p55_pool55Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0176 : BasePool := (.leaf ⟨((-1711, -2030, 6902), (3598,
    -6385, -986), (6230, 3130, 2465)), 3, 2, 1,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0177 : BasePool := (.leaf ⟨((7009, 2270, -638), (562,
    335,
    7366), (2290, -7030, 145)), 3, 2, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0178 : BasePool := (.node gPool3p55_pool55Part0176
    gPool3p55_pool55Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0179 : BasePool := (.node gPool3p55_pool55Part0175
    gPool3p55_pool55Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0180 : BasePool := (.leaf ⟨((1297, 3170, -6554), (-5150,
    5105, 1450), (5146, 4310, 3103)), 3, 2, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0181 : BasePool := (.leaf ⟨((-881, -70, 7342), (2842,
    6815,
    406), (-6770, 2870, -785)), 3, 2, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0182 : BasePool := (.node gPool3p55_pool55Part0180
    gPool3p55_pool55Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0183 : BasePool := (.leaf ⟨((-7135, -230, -1930), (-1814,
    3425, 6298), (698, 6550, -3361)), 3, 2, 8, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0184 : BasePool := (.leaf ⟨((-4927, -2690, 4814), (-3470,
    -3505, -5510), (4286, -5930, 1073)), 3, 2, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0185 : BasePool := (.node gPool3p55_pool55Part0183
    gPool3p55_pool55Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0186 : BasePool := (.node gPool3p55_pool55Part0182
    gPool3p55_pool55Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0187 : BasePool := (.node gPool3p55_pool55Part0179
    gPool3p55_pool55Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0188 : BasePool := (.node gPool3p55_pool55Part0172
    gPool3p55_pool55Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0189 : BasePool := (.node gPool3p55_pool55Part0157
    gPool3p55_pool55Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0190 : BasePool := (.leaf ⟨((-1247, 7250, 754), (6830,
    895,
    2690), (2546, 1150,
    -6847)), 3, 2, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0191 : BasePool := (.leaf ⟨((-4145, -4270, 4390), (274,
    -5425, -5018), (6118, -2650,
    3199)), 3, 2, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0192 : BasePool := (.node gPool3p55_pool55Part0190
    gPool3p55_pool55Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0193 : BasePool := (.leaf ⟨((2129, -3950, -5878), (3778,
    5825, -2546), (5990,
    -2270, 3695)), 3, 2, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0194 : BasePool := (.leaf ⟨((-6785, 2570, -1430), (694,
    -2095, -7058), (-2858,
    -6610, 1681)), 3, 2, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0195 : BasePool := (.node gPool3p55_pool55Part0193
    gPool3p55_pool55Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0196 : BasePool := (.node gPool3p55_pool55Part0192
    gPool3p55_pool55Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0197 : BasePool := (.leaf ⟨((3185, -230, -6670), (4186,
    5825,
    1798), (5198, -4550, 2639)), 3, 2, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0198 : BasePool := (.leaf ⟨((6671, 2650, 1778), (2822,
    -2975, -6154),
    (-1490, 6230, -3695)), 3, 2, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0199 : BasePool := (.node gPool3p55_pool55Part0197
    gPool3p55_pool55Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0200 : BasePool := (.leaf ⟨((6239, 3970, 2), (-3298,
    5185,
    -4114),
    (-2210, 3470, 6145)), 3, 2, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0201 : BasePool := (.leaf ⟨((-799, 6610, 3218), (-782,
    -3295, 6574), (7310,
    370, 1055)), 3, 2, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0202 : BasePool := (.node gPool3p55_pool55Part0200
    gPool3p55_pool55Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0203 : BasePool := (.node gPool3p55_pool55Part0199
    gPool3p55_pool55Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0204 : BasePool := (.node gPool3p55_pool55Part0196
    gPool3p55_pool55Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0205 : BasePool := (.leaf ⟨((-7201, -782, 1490), (-1630,
    1615, -7030), (418, -7174, -1745)), 3, 4, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0206 : BasePool := (.leaf ⟨((-7201, -1682, 50), (1090,
    -4495,
    5770), (-1282, 5626, 4625)), 3, 4, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0207 : BasePool := (.node gPool3p55_pool55Part0205
    gPool3p55_pool55Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0208 : BasePool := (.leaf ⟨((5185, -4930, 1870), (2078,
    4321,
    5630), (-4846, -3422, 4415)), 3, 4, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0209 : BasePool := (.leaf ⟨((1393, -5974, -4130), (1574,
    -3857, 6110),
    (-7090, -2030, 545)), 3, 4, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0210 : BasePool := (.node gPool3p55_pool55Part0208
    gPool3p55_pool55Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0211 : BasePool := (.node gPool3p55_pool55Part0207
    gPool3p55_pool55Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0212 : BasePool := (.leaf ⟨((7105, 986, 1798), (1270,
    2975,
    -6650), (-1610, 6698, 2689)), 3, 5, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0213 : BasePool := (.leaf ⟨((3775, -6358, 106), (-4250,
    -2431, 5542),
    (-4730, -2890, -4895)), 3, 5, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0214 : BasePool := (.node gPool3p55_pool55Part0212
    gPool3p55_pool55Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0215 : BasePool := (.leaf ⟨((-1055, 3218, 6574), (-7310,
    -799,
    -782), (370, -6610, 3295)), 3, 5, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0216 : BasePool := (.leaf ⟨((-1055, 6110, 4030), (6110,
    2977, -2914),
    (-4030, 2914, -5473)), 3, 5, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0217 : BasePool := (.node gPool3p55_pool55Part0215
    gPool3p55_pool55Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0218 : BasePool := (.node gPool3p55_pool55Part0214
    gPool3p55_pool55Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0219 : BasePool := (.node gPool3p55_pool55Part0211
    gPool3p55_pool55Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0220 : BasePool := (.node gPool3p55_pool55Part0204
    gPool3p55_pool55Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0221 : BasePool := (.leaf ⟨((-7135, 1342,
    1406), (1870, 3281, 6358), (530, 6490, -3505)), 3, 5, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0222 : BasePool := (.leaf ⟨((-1745, 7166, 538),
    (6770, 1825, -2350), (-2410, -62, -6991)), 3, 5, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0223 : BasePool := (.node gPool3p55_pool55Part0221
    gPool3p55_pool55Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0224 : BasePool := (.leaf ⟨((-3535, 2806,
    5858), (6170, 3535, 2030), (-2030, 5858, -4031)), 3, 5, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0225 : BasePool := (.leaf ⟨((6145, 314, 4102),
    (2470, 5615, -4130), (-3290, 4802, 4561)), 3, 5, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0226 : BasePool := (.node gPool3p55_pool55Part0224
    gPool3p55_pool55Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0227 : BasePool := (.node gPool3p55_pool55Part0223
    gPool3p55_pool55Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0228 : BasePool := (.leaf ⟨((-7135,
    -1814, 698), (-230, 3425, 6550), (-1930, 6298, -3361)), 3, 5, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0229 : BasePool := (.leaf ⟨((-6545, -238,
    -3434), (-2290, 5809, 3962), (2570, 4570, -5215)), 3, 5, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0230 : BasePool := (.node gPool3p55_pool55Part0228
    gPool3p55_pool55Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0231 : BasePool := (.leaf ⟨((-7295,
    1142, 406), (1210, 6719, 2842), (70, 2870, -6815)), 3, 5, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0232 : BasePool := (.leaf ⟨((-7295, 782, -926),
    (-1010, -799, 7282), (670, 7310, 895)), 3, 6, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0233 : BasePool := (.node gPool3p55_pool55Part0231
    gPool3p55_pool55Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0234 : BasePool := (.node gPool3p55_pool55Part0230
    gPool3p55_pool55Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0235 : BasePool := (.node gPool3p55_pool55Part0227
    gPool3p55_pool55Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0236 : BasePool := (.leaf ⟨((6305,
    3298, -2014), (-2210, 6239, 3298), (3170, -2210, 6305)), 3, 6, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0237 : BasePool := (.leaf ⟨((385, 3434,
    6538), (-470, 6545, -3410), (-7370, -238, 559)), 3, 6, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0238 : BasePool := (.node gPool3p55_pool55Part0236
    gPool3p55_pool55Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0239 : BasePool := (.leaf ⟨((-3295, 2206,
    6242), (-6530, 65, -3470), (-1090, -7058, 1919)), 3, 6, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0240 : BasePool := (.leaf ⟨((-1105, 4954, 5378),
    (170, 5455, -4990), (-7310, -622, -929)), 3, 6, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0241 : BasePool := (.node gPool3p55_pool55Part0239
    gPool3p55_pool55Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0242 : BasePool := (.node gPool3p55_pool55Part0238
    gPool3p55_pool55Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0243 : BasePool := (.leaf ⟨((6545, 3010,
    1670), (1870, -97, -7154), (-2890, 6754, -847)), 3, 6, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0244 : BasePool := (.leaf ⟨((-5759, -3862, 2570),
    (-3590, 6305, 1430), (-2938, -134, -6785)), 4, 1, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0245 : BasePool := (.node gPool3p55_pool55Part0243
    gPool3p55_pool55Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0246 : BasePool := (.leaf ⟨((-7201, 1282,
    1090), (-50, 4625, -5770), (-1682, -5626, -4495)), 4, 1, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0247 : BasePool := (.leaf ⟨((6239, 3502, 1870),
    (3950, -5825, -2270), (398, 2914, -6785)), 4, 1, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0248 : BasePool := (.node gPool3p55_pool55Part0246
    gPool3p55_pool55Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0249 : BasePool := (.node gPool3p55_pool55Part0245
    gPool3p55_pool55Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0250 : BasePool := (.node gPool3p55_pool55Part0242
    gPool3p55_pool55Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0251 : BasePool := (.node gPool3p55_pool55Part0235
    gPool3p55_pool55Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0252 : BasePool := (.node gPool3p55_pool55Part0220
    gPool3p55_pool55Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0253 : BasePool := (.node gPool3p55_pool55Part0189
    gPool3p55_pool55Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0254 : BasePool := (.node gPool3p55_pool55Part0126
    gPool3p55_pool55Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0255 : BasePool := (.leaf ⟨((-4913, 3866, 3950), (5066,
    5263, 1150), (-2210, 3470, -6145)),
    4, 1, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0256 : BasePool := (.leaf ⟨((4607, -5774, -350), (5474,
    4207, 2650), (-1870, -1910, 6895)), 4, 1,
    18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0257 : BasePool := (.node gPool3p55_pool55Part0255
    gPool3p55_pool55Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0258 : BasePool := (.leaf ⟨((6127, 470, -4114), (1430,
    6655,
    2890), (3886, -3190, 5423)), 4, 2,
    4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0259 : BasePool := (.leaf ⟨((-7201, 1090, 1282), (-1682,
    -4495, -5626), (-50, -5770, 4625)), 4, 2, 9,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0260 : BasePool := (.node gPool3p55_pool55Part0258
    gPool3p55_pool55Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0261 : BasePool := (.node gPool3p55_pool55Part0257
    gPool3p55_pool55Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0262 : BasePool := (.leaf ⟨((4465, -1930, 5570), (-2074,
    -7055, -782), (5518, -1090,
    -4801)), 4, 2, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0263 : BasePool := (.leaf ⟨((383, -7250, -1406), (-6910,
    145, -2630), (2606, 1450,
    -6767)), 4, 2, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0264 : BasePool := (.node gPool3p55_pool55Part0262
    gPool3p55_pool55Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0265 : BasePool := (.leaf ⟨((-2431, 6970, 442), (1142,
    -65,
    7306), (6890, 2470,
    -1055)), 4, 2, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0266 : BasePool := (.leaf ⟨((-6847, 1150, -2546), (2690,
    895, -6830), (-754, -7250,
    -1247)), 4, 2, 15, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0267 : BasePool := (.node gPool3p55_pool55Part0265
    gPool3p55_pool55Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0268 : BasePool := (.node gPool3p55_pool55Part0264
    gPool3p55_pool55Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0269 : BasePool := (.node gPool3p55_pool55Part0261
    gPool3p55_pool55Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0270 : BasePool := (.leaf ⟨((-4913, 3950, 3866), (-2210,
    -6145,
    3470), (5066, 1150, 5263)), 4, 2, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0271 : BasePool := (.leaf ⟨((-911, 2210, 6998), (-7198,
    1105, -1286),
    (-1430, -6970, 2015)), 4, 3, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0272 : BasePool := (.node gPool3p55_pool55Part0270
    gPool3p55_pool55Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0273 : BasePool := (.leaf ⟨((-6127, -1430, 3886), (470,
    6655, 3190),
    (-4114, 2890, -5423)), 4, 3, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0274 : BasePool := (.leaf ⟨((4879, 3230, -4522), (4978,
    -5215, 1646), (-2470,
    -4130, -5615)), 4, 3, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0275 : BasePool := (.node gPool3p55_pool55Part0273
    gPool3p55_pool55Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0276 : BasePool := (.node gPool3p55_pool55Part0272
    gPool3p55_pool55Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0277 : BasePool := (.leaf ⟨((-5839, 4510, 502), (3698,
    4255,
    4786),
    (2630, 4030, -5615)), 4, 3, 9, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0278 : BasePool := (.leaf ⟨((-2975, 5270, 4250), (-5446,
    895, -4922), (-4022,
    -5110, 3521)), 4, 3, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0279 : BasePool := (.node gPool3p55_pool55Part0277
    gPool3p55_pool55Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0280 : BasePool := (.leaf ⟨((-2815, 5770, 3670), (-4006,
    1825, -5942),
    (-5542, -4250, 2431)), 4, 3, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0281 : BasePool := (.leaf ⟨((5185, -1870, -4930), (974,
    7135, -1682), (5182,
    530, 5249)), 4, 3, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0282 : BasePool := (.node gPool3p55_pool55Part0280
    gPool3p55_pool55Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0283 : BasePool := (.node gPool3p55_pool55Part0279
    gPool3p55_pool55Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0284 : BasePool := (.node gPool3p55_pool55Part0276
    gPool3p55_pool55Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0285 : BasePool := (.node gPool3p55_pool55Part0269
    gPool3p55_pool55Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0286 : BasePool := (.leaf ⟨((2591, -6110, 3262),
    (-6238, -545, 3934), (-3010, -4130, -5345)), 4, 3, 14, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0287 : BasePool := (.leaf ⟨((-5263, -3470, -3866),
    (-1150, 6145, -3950), (5066, -2210, -4913)), 4, 3, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0288 : BasePool := (.node gPool3p55_pool55Part0286
    gPool3p55_pool55Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0289 : BasePool := (.leaf ⟨((-911, 6998,
    2210), (1430, -2015, 6970), (7198, 1286, -1105)), 4, 4, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0290 : BasePool := (.leaf ⟨((-2975, 4250, 5270),
    (4022, -3521, 5110), (5446, 4922, -895)), 4, 4, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0291 : BasePool := (.node gPool3p55_pool55Part0289
    gPool3p55_pool55Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0292 : BasePool := (.node gPool3p55_pool55Part0288
    gPool3p55_pool55Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0293 : BasePool := (.leaf ⟨((-3679,
    -3878, 5110), (4550, 2575, 5230), (-4522, 5746, 1105)), 4, 4, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0294 : BasePool := (.leaf ⟨((-6127, 3886,
    -1430), (4114, 5423, -2890), (-470, -3190, -6655)), 4, 4, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0295 : BasePool := (.node gPool3p55_pool55Part0293
    gPool3p55_pool55Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0296 : BasePool := (.leaf ⟨((-1247,
    -754, 7250), (-2546, -6847, -1150), (6830, -2690, 895)), 4, 4, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0297 : BasePool := (.leaf ⟨((4879, -4522,
    3230), (2470, 5615, 4130), (-4978, -1646, 5215)), 4, 4, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0298 : BasePool := (.node gPool3p55_pool55Part0296
    gPool3p55_pool55Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0299 : BasePool := (.node gPool3p55_pool55Part0295
    gPool3p55_pool55Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0300 : BasePool := (.node gPool3p55_pool55Part0292
    gPool3p55_pool55Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0301 : BasePool := (.leaf ⟨((-5839, 502, 4510), (-2630,
    5615, -4030), (-3698, -4786, -4255)), 4, 4, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0302 : BasePool := (.leaf ⟨((-3617, 5606, -3190), (-1594,
    2767, 6670), (6250, 3950, -145)), 4, 4, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0303 : BasePool := (.node gPool3p55_pool55Part0301
    gPool3p55_pool55Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0304 : BasePool := (.leaf ⟨((-2849, 1982, 6530), (-290,
    -7105, 2030), (6818, 526, 2815)), 4, 4, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0305 : BasePool := (.leaf ⟨((-5263, -3866, -3470),
    (-5066,
    4913, 2210), (1150, 3950, -6145)), 4, 4, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0306 : BasePool := (.node gPool3p55_pool55Part0304
    gPool3p55_pool55Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0307 : BasePool := (.node gPool3p55_pool55Part0303
    gPool3p55_pool55Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0308 : BasePool := (.leaf ⟨((-2815, 3670, 5770), (-5542,
    2431, -4250), (-4006, -5942, 1825)), 4, 4, 15,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0309 : BasePool := (.leaf ⟨((2591, 3262, -6110), (3010,
    5345, 4130), (6238, -3934, 545)), 4, 4, 16, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0310 : BasePool := (.node gPool3p55_pool55Part0308
    gPool3p55_pool55Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0311 : BasePool := (.leaf ⟨((-5729, -1078, 4550), (1190,
    -7295, -230), (4522, 554, 5825)), 4, 4, 17, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0312 : BasePool := (.leaf ⟨((2465, -6902, -986), (-3130,
    -161, -6698), (6230, 2650, -2975)), 4, 5, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0313 : BasePool := (.node gPool3p55_pool55Part0311
    gPool3p55_pool55Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0314 : BasePool := (.node gPool3p55_pool55Part0310
    gPool3p55_pool55Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0315 : BasePool := (.node gPool3p55_pool55Part0307
    gPool3p55_pool55Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0316 : BasePool := (.node gPool3p55_pool55Part0300
    gPool3p55_pool55Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0317 : BasePool := (.node gPool3p55_pool55Part0285
    gPool3p55_pool55Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0318 : BasePool := (.leaf ⟨((145, -3190, -6670), (-4250,
    5423, -2686), (6050,
    3886, -1727)), 4, 5, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0319 : BasePool := (.leaf ⟨((-7295, 1010, -670), (-670,
    -6767, -2906), (-1010, -2806,
    6767)), 4, 5, 7, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0320 : BasePool := (.node gPool3p55_pool55Part0318
    gPool3p55_pool55Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0321 : BasePool := (.leaf ⟨((-3745, 4990, 3970), (-6370,
    -3137, -2066), (290,
    -4466, 5887)), 4, 5, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0322 : BasePool := (.leaf ⟨((1825, 2066, -6862), (-6770,
    -1825, -2350), (-2350, 6862,
    1441)), 4, 5, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0323 : BasePool := (.node gPool3p55_pool55Part0321
    gPool3p55_pool55Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0324 : BasePool := (.node gPool3p55_pool55Part0320
    gPool3p55_pool55Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0325 : BasePool := (.leaf ⟨((-1265, 7274, -418), (-5830,
    -1265, -4370),
    (-4370, -418, 5951)), 4, 5, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0326 : BasePool := (.leaf ⟨((-6545, 3434, -238), (470,
    385,
    -7370), (-3410,
    -6538, -559)), 4, 5, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0327 : BasePool := (.node gPool3p55_pool55Part0325
    gPool3p55_pool55Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0328 : BasePool := (.leaf ⟨((-1105, 4522, 5746), (5110,
    -3679, 3878),
    (5230, 4550, -2575)), 4, 5, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0329 : BasePool := (.leaf ⟨((5105, -4538, -2834), (4310,
    5809, -1538),
    (3170, -590, 6655)), 4, 5, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0330 : BasePool := (.node gPool3p55_pool55Part0328
    gPool3p55_pool55Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0331 : BasePool := (.node gPool3p55_pool55Part0327
    gPool3p55_pool55Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0332 : BasePool := (.node gPool3p55_pool55Part0324
    gPool3p55_pool55Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0333 : BasePool := (.leaf ⟨((6815, 2842, 406), (-2870,
    6719, 1142), (70, -1210, 7295)), 4, 5, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0334 : BasePool := (.leaf ⟨((6545, -1406, 3142), (-3230,
    -175,
    6650), (-1190, -7258, -769)), 4, 5, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0335 : BasePool := (.node gPool3p55_pool55Part0333
    gPool3p55_pool55Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0336 : BasePool := (.leaf ⟨((-7055, 782, -2074), (-2210,
    -1951, 6782), (170, 7090, 2095)), 4, 5, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0337 : BasePool := (.leaf ⟨((2465, -986, -6902), (6230,
    -2975,
    2650), (-3130, -6698, -161)), 4, 6, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0338 : BasePool := (.node gPool3p55_pool55Part0336
    gPool3p55_pool55Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0339 : BasePool := (.node gPool3p55_pool55Part0335
    gPool3p55_pool55Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0340 : BasePool := (.leaf ⟨((-4495, -1682, 5626),
    (1090, -7201, -1282), (5770, 50, 4625)), 4, 6, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0341 : BasePool := (.leaf ⟨((145, -6670, -3190), (-6050,
    1727, -3886), (4250, 2686, -5423)), 4, 6, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0342 : BasePool := (.node gPool3p55_pool55Part0340
    gPool3p55_pool55Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0343 : BasePool := (.leaf ⟨((1825, -6862, 2066), (-2350,
    1441, 6862), (-6770, -2350, -1825)), 4, 6, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0344 : BasePool := (.leaf ⟨((-7135, -1814, -698), (-230,
    3425, -6550), (1930, -6298, -3361)), 4, 6, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0345 : BasePool := (.node gPool3p55_pool55Part0343
    gPool3p55_pool55Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0346 : BasePool := (.node gPool3p55_pool55Part0342
    gPool3p55_pool55Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0347 : BasePool := (.node gPool3p55_pool55Part0339
    gPool3p55_pool55Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0348 : BasePool := (.node gPool3p55_pool55Part0332
    gPool3p55_pool55Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0349 : BasePool := (.leaf ⟨((5105, -2834, -4538), (3170,
    6655, -590), (4310, -1538, 5809)), 4, 6, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0350 : BasePool := (.leaf ⟨((5215, 5198, 686), (5230,
    -5089,
    -1198), (-370, 1330, -7265)), 4, 6, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0351 : BasePool := (.node gPool3p55_pool55Part0349
    gPool3p55_pool55Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0352 : BasePool := (.leaf ⟨((2975, 406, -6758), (5270,
    4495,
    2590), (4250, -5858, 1519)), 4, 6, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0353 : BasePool := (.leaf ⟨((2465,
    -4930, -4930), (6902, 2465, 986), (986, -4930, 5423)), 1, 2, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0354 : BasePool := (.node gPool3p55_pool55Part0352
    gPool3p55_pool55Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0355 : BasePool := (.node gPool3p55_pool55Part0351
    gPool3p55_pool55Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0356 : BasePool := (.leaf ⟨((2465, 6670, 2030), (4930,
    -145,
    -5510), (-4930, 3190, -4495)), 3, 0, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0357 : BasePool := (.leaf ⟨((2465, 4930, 4930), (-6970,
    1615, 1870), (170, -5270, 5185)), 4, 0, 0, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0358 : BasePool := (.node gPool3p55_pool55Part0356
    gPool3p55_pool55Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0359 : BasePool := (.leaf ⟨((-2805, 3060, 6120), (-6732,
    -51, -3060), (-1224, -6732, 2805)), 0, 1, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0360 : BasePool := (.leaf ⟨((7055, 1666, -1462), (2210,
    -4913, 5066), (170, -5270, -5185)), 3, 5, 0, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0361 : BasePool := (.node gPool3p55_pool55Part0359
    gPool3p55_pool55Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0362 : BasePool := (.node gPool3p55_pool55Part0358
    gPool3p55_pool55Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0363 : BasePool := (.node gPool3p55_pool55Part0355
    gPool3p55_pool55Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0364 : BasePool := (.leaf ⟨((-6645, 180, 3240), (-3060,
    -2805, -6120), (1080, -6840, 2595)), 0, 0,
    8, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0365 : BasePool := (.leaf ⟨((7055, 170, -2210), (-1462,
    -5185, -5066), (-1666, 5270, -4913)), 2, 2, 0,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0366 : BasePool := (.node gPool3p55_pool55Part0364
    gPool3p55_pool55Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0367 : BasePool := (.leaf ⟨((833, -7106, -1870), (-1870,
    1615, -6970), (7106, 1258, -1615)), 3, 1,
    0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0368 : BasePool := (.leaf ⟨((833, 1870, -7106), (-7106,
    -1615, -1258), (-1870, 6970, 1615)), 4, 2, 0,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0369 : BasePool := (.node gPool3p55_pool55Part0367
    gPool3p55_pool55Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0370 : BasePool := (.node gPool3p55_pool55Part0366
    gPool3p55_pool55Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0371 : BasePool := (.leaf ⟨((-2805, 2088, 6516), (-6120,
    -3915, -1380), (3060, -5916,
    3213)), 0, 6, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0372 : BasePool := (.leaf ⟨((3915, 3480, 5220), (1080,
    -6435, 3480), (6180, -1080, -3915)),
    0, 0, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0373 : BasePool := (.node gPool3p55_pool55Part0371
    gPool3p55_pool55Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0374 : BasePool := (.leaf ⟨((-6385, 3670, -670), (3730,
    6305, -1010), (70, -1210, -7295)),
    3, 0, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0375 : BasePool := (.leaf ⟨((-335, 6230, -3970), (-2270,
    3695, 5990), (7030, 1490, 1745)), 4, 0,
    8, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0376 : BasePool := (.node gPool3p55_pool55Part0374
    gPool3p55_pool55Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0377 : BasePool := (.node gPool3p55_pool55Part0373
    gPool3p55_pool55Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0378 : BasePool := (.node gPool3p55_pool55Part0370
    gPool3p55_pool55Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0379 : BasePool := (.node gPool3p55_pool55Part0363
    gPool3p55_pool55Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0380 : BasePool := (.node gPool3p55_pool55Part0348
    gPool3p55_pool55Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0381 : BasePool := (.node gPool3p55_pool55Part0317
    gPool3p55_pool55Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0382 : BasePool := (.leaf ⟨((5355, 4620, -2160), (5100,
    -4851, 2268), (0, -3132, -6699)), 0, 6, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0383 : BasePool := (.leaf ⟨((2095, 6970, 1310), (-6830,
    1615,
    2330), (1910, -1870, 6895)), 2, 0, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0384 : BasePool := (.node gPool3p55_pool55Part0382
    gPool3p55_pool55Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0385 : BasePool := (.leaf ⟨((4655, 3430, 4610), (1330,
    -6415,
    3430), (5590, -1330, -4655)), 3, 0, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0386 : BasePool := (.leaf ⟨((2095, -6610, 2570), (4790,
    3295, 4570),
    (-5230, 370, 5215)), 4, 0, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0387 : BasePool := (.node gPool3p55_pool55Part0385
    gPool3p55_pool55Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0388 : BasePool := (.node gPool3p55_pool55Part0384
    gPool3p55_pool55Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0389 : BasePool := (.leaf ⟨((-405, 7380, -240), (7308,
    435,
    1044), (1056, -180, -7317)), 0, 2, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0390 : BasePool := (.leaf ⟨((4275, -6012, -516), (-1980,
    -1995, 6840),
    (-5700, -3816, -2763)), 0, 5, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0391 : BasePool := (.node gPool3p55_pool55Part0389
    gPool3p55_pool55Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0392 : BasePool := (.leaf ⟨((-2255, -1010, 6970), (5570,
    4223,
    2414), (-4310, 5986, -527)), 1, 5, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0393 : BasePool := (.leaf ⟨((7055, -1462, -1666), (1190,
    -2191, 6962),
    (-1870, -6910, -1855)), 1, 5, 17, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0394 : BasePool := (.node gPool3p55_pool55Part0392
    gPool3p55_pool55Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0395 : BasePool := (.node gPool3p55_pool55Part0391
    gPool3p55_pool55Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0396 : BasePool := (.node gPool3p55_pool55Part0388
    gPool3p55_pool55Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0397 : BasePool := (.leaf ⟨((-5215, -2842, 4406),
    (2570, 4031, 5642), (-4570, 5510, -1855)), 1, 6, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0398 : BasePool := (.leaf ⟨((-5185, 5270, -170), (-5158,
    -5119, -1370), (-1094, -842, 7265)), 2, 1, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0399 : BasePool := (.node gPool3p55_pool55Part0397
    gPool3p55_pool55Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0400 : BasePool := (.leaf ⟨((385, -470, 7370), (7238,
    -1441, -470), (1466, 7238, 385)), 2, 1, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0401 : BasePool := (.leaf ⟨((1841, -7162, -50), (2870,
    785,
    -6770), (6562, 1666, 2975)), 2, 1, 14, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0402 : BasePool := (.node gPool3p55_pool55Part0400
    gPool3p55_pool55Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0403 : BasePool := (.node gPool3p55_pool55Part0399
    gPool3p55_pool55Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0404 : BasePool := (.leaf ⟨((-1217, -2030, -7006),
    (-50, 7105, -2050), (7294, -290, -1183)), 2, 2, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0405 : BasePool := (.leaf ⟨((1343, -6970, 2074), (6890,
    545, -2630), (2326, 2410, 6593)), 2, 2, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0406 : BasePool := (.node gPool3p55_pool55Part0404
    gPool3p55_pool55Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0407 : BasePool := (.leaf ⟨((-1105, -5950, -4250),
    (-5230, 3647, -3746), (5110, 2446, -4753)), 2, 6, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0408 : BasePool := (.leaf ⟨((-895, 7250, 1150),
    (-6830, -1247, 2546), (2690, -754, 6847)), 2, 6, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0409 : BasePool := (.node gPool3p55_pool55Part0407
    gPool3p55_pool55Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0410 : BasePool := (.node gPool3p55_pool55Part0406
    gPool3p55_pool55Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0411 : BasePool := (.node gPool3p55_pool55Part0403
    gPool3p55_pool55Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0412 : BasePool := (.node gPool3p55_pool55Part0396
    gPool3p55_pool55Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0413 : BasePool := (.leaf ⟨((-2543, 4226, -5510), (-3026,
    4607, 4930), (6250, 3950, 145)), 3, 1, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0414 : BasePool := (.leaf ⟨((1393, 1574, 7090), (5974,
    3857,
    -2030), (-4130, 6110, -545)), 3, 1, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0415 : BasePool := (.node gPool3p55_pool55Part0413
    gPool3p55_pool55Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0416 : BasePool := (.leaf ⟨((-4145, -2410, -5630), (5542,
    -4369, -2210), (-2606, -5458, 4255)), 3, 1, 16, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0417 : BasePool := (.leaf ⟨((-5185, -170, 5270), (1094,
    -7265, 842), (5158, 1370, 5119)), 3, 2, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0418 : BasePool := (.node gPool3p55_pool55Part0416
    gPool3p55_pool55Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0419 : BasePool := (.node gPool3p55_pool55Part0415
    gPool3p55_pool55Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0420 : BasePool := (.leaf ⟨((6673, -2470, 2014), (2470,
    1055, -6890), (2014, 6890, 1777)), 3, 2, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0421 : BasePool := (.leaf ⟨((1055, -1370, 7190), (5626,
    -4495, -1682), (4682, 5710, 401)), 3, 2, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0422 : BasePool := (.node gPool3p55_pool55Part0420
    gPool3p55_pool55Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0423 : BasePool := (.leaf ⟨((1841, -50, -7162), (6562,
    2975,
    1666), (2870, -6770, 785)), 3, 2, 16, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0424 : BasePool := (.leaf ⟨((-895,
    1150, 7250), (2690, 6847, -754), (-6830, 2546, -1247)), 3, 5, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0425 : BasePool := (.node gPool3p55_pool55Part0423
    gPool3p55_pool55Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0426 : BasePool := (.node gPool3p55_pool55Part0422
    gPool3p55_pool55Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0427 : BasePool := (.node gPool3p55_pool55Part0419
    gPool3p55_pool55Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0428 : BasePool := (.leaf ⟨((1135, 6974, 2182), (-5570,
    2255, -4310), (-4730, -982, 5599)), 3, 5, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0429 : BasePool := (.leaf ⟨((3313, 134, -6610), (-1034,
    7313, -370), (6530, 1090, 3295)), 4, 1, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0430 : BasePool := (.node gPool3p55_pool55Part0428
    gPool3p55_pool55Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0431 : BasePool := (.leaf ⟨((3313, -6610, 134), (6530,
    3295,
    1090), (-1034, -370, 7313)), 4, 2, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0432 : BasePool := (.leaf ⟨((6785,
    -134, 2938), (-1430, 6305, 3590), (-2570, -3862, 5759)), 4, 5, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0433 : BasePool := (.node gPool3p55_pool55Part0431
    gPool3p55_pool55Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0434 : BasePool := (.node gPool3p55_pool55Part0430
    gPool3p55_pool55Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0435 : BasePool := (.leaf ⟨((1105, -6550, -3250), (6970,
    1937, -1534), (2210, -2834, 6463)), 4, 5, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0436 : BasePool := (.leaf ⟨((-1615, 6862, -2234), (1870,
    2609, 6662), (6970, 890, -2305)), 4, 5, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0437 : BasePool := (.node gPool3p55_pool55Part0435
    gPool3p55_pool55Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0438 : BasePool := (.leaf ⟨((1105, -3250, -6550), (2210,
    6463, -2834), (6970, -1534, 1937)), 4, 6, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0439 : BasePool := (.leaf ⟨((-1615, -2234, 6862), (6970,
    -2305, 890), (1870, 6662, 2609)), 4, 6, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0440 : BasePool := (.node gPool3p55_pool55Part0438
    gPool3p55_pool55Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0441 : BasePool := (.node gPool3p55_pool55Part0437
    gPool3p55_pool55Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0442 : BasePool := (.node gPool3p55_pool55Part0434
    gPool3p55_pool55Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0443 : BasePool := (.node gPool3p55_pool55Part0427
    gPool3p55_pool55Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0444 : BasePool := (.node gPool3p55_pool55Part0412
    gPool3p55_pool55Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0445 : BasePool := (.leaf ⟨((2975, 238, 6766), (3230,
    -6545,
    -1190), (5950, 3434,
    -2737)), 4, 6, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0446 : BasePool := (.leaf ⟨((-7055, -170, 2210), (-2030,
    -2465, -6670), (890, -6970,
    2305)), 2, 0, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0447 : BasePool := (.node gPool3p55_pool55Part0445
    gPool3p55_pool55Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0448 : BasePool := (.leaf ⟨((-7055, -1090, -1930), (1190,
    -7295, -230), (-1870,
    -530, 7135)), 4, 0, 17, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0449 : BasePool := (.leaf ⟨((4705, 4730, 3190), (3190,
    1247,
    -6554), (-4730, 5546,
    -1247)), 3, 5, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0450 : BasePool := (.node gPool3p55_pool55Part0448
    gPool3p55_pool55Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0451 : BasePool := (.node gPool3p55_pool55Part0447
    gPool3p55_pool55Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0452 : BasePool := (.leaf ⟨((1855, 5642, 4406), (-5510,
    4031, -2842),
    (-4570, -2570, 5215)), 4, 5, 13, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0453 : BasePool := (.leaf ⟨((1855, 4406, 5642), (-4570,
    5215, -2570),
    (-5510, -2842, 4031)), 4, 6, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0454 : BasePool := (.node gPool3p55_pool55Part0452
    gPool3p55_pool55Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0455 : BasePool := (.leaf ⟨((5355, 5040, -780), (4896,
    -5397,
    -1260), (-1428, 396, -7245)), 0, 1, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0456 : BasePool := (.leaf ⟨((1035, -180, -7320), (-7308,
    435,
    -1044), (456, 7380, -117)), 0, 2, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0457 : BasePool := (.node gPool3p55_pool55Part0455
    gPool3p55_pool55Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0458 : BasePool := (.node gPool3p55_pool55Part0454
    gPool3p55_pool55Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0459 : BasePool := (.node gPool3p55_pool55Part0451
    gPool3p55_pool55Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0460 : BasePool := (.leaf ⟨((5355, 4620,
    -2160), (1428, -4365, -5796), (-4896, 3780, -4053)), 0, 2, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0461 : BasePool := (.leaf ⟨((929, -5878,
    4390), (-1930, -4465, -5570), (7078, -446, -2095)), 2, 1, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0462 : BasePool := (.node gPool3p55_pool55Part0460
    gPool3p55_pool55Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0463 : BasePool := (.leaf ⟨((929, 4390,
    -5878), (-7078, 2095, 446), (1930, 5570, 4465)), 3, 2, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0464 : BasePool := (.leaf ⟨((-5185, 670, 5230),
    (-3298, 5311, -3950), (-4114, -5102, -3425)), 4, 1, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0465 : BasePool := (.node gPool3p55_pool55Part0463
    gPool3p55_pool55Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0466 : BasePool := (.node gPool3p55_pool55Part0462
    gPool3p55_pool55Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0467 : BasePool := (.leaf ⟨((-1025,
    6230, -3850), (6986, -335, -2402), (-2198, -3970, -5839)), 4, 2, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0468 : BasePool := (.leaf ⟨((-1777, 1930,
    6914), (-5350, -5105, 50), (4786, -4990, 2623)), 3, 2, 13, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0469 : BasePool := (.node gPool3p55_pool55Part0467
    gPool3p55_pool55Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0470 : BasePool := (.leaf ⟨((4895, 5350,
    -1450), (5150, -5105, -1450), (-2050, -50, -7105)), 3, 0, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0471 : BasePool := (.leaf ⟨((3505, -3130, 5710),
    (-3470, -6385, -1370), (5510, -2030, -4495)), 3, 0, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0472 : BasePool := (.node gPool3p55_pool55Part0470
    gPool3p55_pool55Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0473 : BasePool := (.node gPool3p55_pool55Part0469
    gPool3p55_pool55Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0474 : BasePool := (.node gPool3p55_pool55Part0466
    gPool3p55_pool55Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0475 : BasePool := (.node gPool3p55_pool55Part0459
    gPool3p55_pool55Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0476 : BasePool := (.leaf ⟨((-1777, 6914, 1930), (-4786,
    -2623, 4990), (5350, -50, 5105)), 2, 1, 10, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0477 : BasePool := (.leaf ⟨((-6545, -1870, 2890), (-3010,
    97, -6754), (1670, -7154, -847)), 3, 5, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0478 : BasePool := (.node gPool3p55_pool55Part0476
    gPool3p55_pool55Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0479 : BasePool := (.leaf ⟨((-2975, 6698, -986), (-6650,
    -2689, 1798), (1270, 1610, 7105)), 3, 5, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0480 : BasePool := (.leaf ⟨((2465, 6670, -2030), (-6902,
    2639, 290), (986, 1798, 7105)), 4, 1, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0481 : BasePool := (.node gPool3p55_pool55Part0479
    gPool3p55_pool55Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0482 : BasePool := (.node gPool3p55_pool55Part0478
    gPool3p55_pool55Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0483 : BasePool := (.leaf ⟨((4495, 5510, -2030), (-5858,
    4031, -2030), (-406, 2842, 6815)), 3, 1, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0484 : BasePool := (.leaf ⟨((-4607, -3026, -4930),
    (-1870,
    -5185, 4930), (-5474, 4318, 2465)), 2, 1, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0485 : BasePool := (.node gPool3p55_pool55Part0483
    gPool3p55_pool55Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0486 : BasePool := (.leaf ⟨((-4607, -4930, -3026), (5474,
    -2465, -4318), (1870, -4930, 5185)), 3, 2, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0487 : BasePool := (.leaf ⟨((5423, -4930, -986), (2686,
    1615, 6698), (-4250, -5270, 2975)), 2, 2, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0488 : BasePool := (.node gPool3p55_pool55Part0486
    gPool3p55_pool55Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0489 : BasePool := (.node gPool3p55_pool55Part0485
    gPool3p55_pool55Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0490 : BasePool := (.node gPool3p55_pool55Part0482
    gPool3p55_pool55Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0491 : BasePool := (.leaf ⟨((-4913, -1666, -5270),
    (-2210,
    7055, -170), (5066, 1462,
    -5185)), 3, 4, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0492 : BasePool := (.leaf ⟨((-3295, 6610, -370), (4790,
    2095, -5230), (-4570, -2570,
    -5215)), 3, 0, 14, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0493 : BasePool := (.node gPool3p55_pool55Part0491
    gPool3p55_pool55Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0494 : BasePool := (.leaf ⟨((6315, 3780, 720), (1692,
    -1485,
    -7044), (-3456,
    6180, -2133)), 0, 2, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0495 : BasePool := (.leaf ⟨((6545, -2890, -1870), (-2290,
    -6655, 2270), (-2570,
    -1430, -6785)), 1, 0, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0496 : BasePool := (.node gPool3p55_pool55Part0494
    gPool3p55_pool55Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0497 : BasePool := (.node gPool3p55_pool55Part0493
    gPool3p55_pool55Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0498 : BasePool := (.leaf ⟨((-3905, -6070, 1610), (-4370,
    1265,
    -5830), (4510, -4030, -4255)), 4, 0, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0499 : BasePool := (.leaf ⟨((-5931, 1692, -4080), (3708,
    5619,
    -3060), (2400, -4500, -5355)), 0, 1, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0500 : BasePool := (.node gPool3p55_pool55Part0498
    gPool3p55_pool55Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0501 : BasePool := (.leaf ⟨((5517, 3156, 3780), (4020,
    -6165, -720), (2844, 2592, -6315)), 0, 1, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0502 : BasePool := (.leaf ⟨((-4437, 2784, 5220), (-4080,
    3285,
    -5220), (-4284, -6012, -435)), 0, 1, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0503 : BasePool := (.node gPool3p55_pool55Part0501
    gPool3p55_pool55Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0504 : BasePool := (.node gPool3p55_pool55Part0500
    gPool3p55_pool55Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0505 : BasePool := (.node gPool3p55_pool55Part0497
    gPool3p55_pool55Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0506 : BasePool := (.node gPool3p55_pool55Part0490
    gPool3p55_pool55Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0507 : BasePool := (.node gPool3p55_pool55Part0475
    gPool3p55_pool55Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0508 : BasePool := (.node gPool3p55_pool55Part0444
    gPool3p55_pool55Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0509 : BasePool := (.node gPool3p55_pool55Part0381
    gPool3p55_pool55Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p55_pool55Part0510 : BasePool := (.node gPool3p55_pool55Part0254
    gPool3p55_pool55Part0509)

/-- Generated certificate root. -/
noncomputable def pool55 : BasePool := gPool3p55_pool55Part0510

theorem pool55_ok : poolValid 17 29 dirs17 dirs29 pool55 = true := by
  decide +kernel

end Sun273568.Quad.Geo3
