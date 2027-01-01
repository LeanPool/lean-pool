/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable3

/-! # Quad Geo Pool3p64 -/

@[expose] public section

namespace Sun273568.Quad.Geo3
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool64` for the quad geo pool3p64 case. -/
noncomputable abbrev gPool3p64_pool64Part0000 : BasePool := (.leaf ⟨((-4625, 5770, 50), (-2806,
    -2305, 6442), (5042, 4010, 3631)), 2, 2, 9, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0001 : BasePool := (.leaf ⟨((7183, -1610, -706), (-1450,
    -7105,
    1450), (-994, -1270, -7217)), 2, 2, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0002 : BasePool := (.node gPool3p64_pool64Part0000
    gPool3p64_pool64Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0003 : BasePool := (.leaf ⟨((3535, -6170, 2030), (-2806,
    -3535, -5858), (5858, 2030, -4031)), 2, 2, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0004 : BasePool := (.leaf ⟨((-4655, 2290, 5270), (-4610,
    -5537, -1666), (3430, -4334, 4913)), 2, 5, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0005 : BasePool := (.node gPool3p64_pool64Part0003
    gPool3p64_pool64Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0006 : BasePool := (.node gPool3p64_pool64Part0002
    gPool3p64_pool64Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0007 : BasePool := (.leaf ⟨((-3535, 2078,
    6154), (-6370, -2479, -2822), (1270, -6650, 2975)), 2, 5, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0008 : BasePool := (.leaf ⟨((-145, 6050,
    -4250), (-6670, 1727, 2686), (3190, 3886, 5423)), 2, 5, 4, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0009 : BasePool := (.node gPool3p64_pool64Part0007
    gPool3p64_pool64Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0010 : BasePool := (.leaf ⟨((5665, -2462,
    -4066), (-4370, -209, -5962), (1870, 6970, -1615)), 2, 5, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0011 : BasePool := (.leaf ⟨((-4495, 1682,
    5626), (-1090, -7201, 1282), (5770, -50, 4625)), 2, 5, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0012 : BasePool := (.node gPool3p64_pool64Part0010
    gPool3p64_pool64Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0013 : BasePool := (.node gPool3p64_pool64Part0009
    gPool3p64_pool64Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0014 : BasePool := (.node gPool3p64_pool64Part0006
    gPool3p64_pool64Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0015 : BasePool := (.leaf ⟨((-1105, -5746, 4522), (1330,
    -4655, -5590), (7190, -22, 1729)), 2, 5, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0016 : BasePool := (.leaf ⟨((4145, -2410, -5630), (-950,
    6463, -3466), (6050, 2666, 3313)), 2, 5, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0017 : BasePool := (.node gPool3p64_pool64Part0015
    gPool3p64_pool64Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0018 : BasePool := (.leaf ⟨((-1265, -7286, 2), (-6070,
    1055,
    4090), (-4030, 698, -6161)), 2, 5, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0019 : BasePool := (.leaf ⟨((2465,
    6554, -2378), (6970, -2255, 1010), (170, -2578, -6929)), 2, 5, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0020 : BasePool := (.node gPool3p64_pool64Part0018
    gPool3p64_pool64Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0021 : BasePool := (.node gPool3p64_pool64Part0017
    gPool3p64_pool64Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0022 : BasePool := (.leaf ⟨((-6305, 2210, -3170), (-3298,
    -6239, 2210), (-2014, 3298, 6305)), 3, 1, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0023 : BasePool := (.leaf ⟨((4433, -4706, 3590), (5794,
    4367, -1430), (-1210, 3670, 6305)), 3, 1, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0024 : BasePool := (.node gPool3p64_pool64Part0022
    gPool3p64_pool64Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0025 : BasePool := (.leaf ⟨((-1679, 5378, -4790), (-3950,
    3425, 5230), (6022, 3746, 2095)), 3, 1, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0026 : BasePool := (.leaf ⟨((-625,
    5650, 4730), (958, 4769, -5570), (-7306, 142, -1135)), 3, 1, 9, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0027 : BasePool := (.node gPool3p64_pool64Part0025
    gPool3p64_pool64Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0028 : BasePool := (.node gPool3p64_pool64Part0024
    gPool3p64_pool64Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0029 : BasePool := (.node gPool3p64_pool64Part0021
    gPool3p64_pool64Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0030 : BasePool := (.node gPool3p64_pool64Part0014
    gPool3p64_pool64Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0031 : BasePool := (.leaf ⟨((3311, -6602, -370), (-4550,
    -2575, 5230), (-4798, -2114, -5215)), 3, 1, 10,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0032 : BasePool := (.leaf ⟨((209, 5962, 4370), (6970,
    -1615,
    1870), (2462, 4066, -5665)), 3, 1, 14, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0033 : BasePool := (.node gPool3p64_pool64Part0031
    gPool3p64_pool64Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0034 : BasePool := (.leaf ⟨((-6785, 2570, -1430), (-2938,
    -5759, 3590), (134, 3862, 6305)), 3, 1, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0035 : BasePool := (.leaf ⟨((5249, 4930, 1682), (782,
    1615,
    -7174), (-5150, 5270, 625)), 3, 2, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0036 : BasePool := (.node gPool3p64_pool64Part0034
    gPool3p64_pool64Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0037 : BasePool := (.node gPool3p64_pool64Part0033
    gPool3p64_pool64Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0038 : BasePool := (.leaf ⟨((-1247, 7250, 754), (-2210,
    -1105, 6970), (6946, 950, 2353)), 3, 2, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0039 : BasePool := (.leaf ⟨((-1153, -5630, -4654), (4510,
    -4255, 4030), (-5746, -2210, 4097)), 3, 2, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0040 : BasePool := (.node gPool3p64_pool64Part0038
    gPool3p64_pool64Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0041 : BasePool := (.leaf ⟨((-527, -6970, -2414), (4310,
    -2255, 5570), (-5986, -1010, 4223)), 3, 3, 6,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0042 : BasePool := (.leaf ⟨((-3487, -6050, -2434), (3890,
    -4145, 4730), (-5234, 950, 5137)), 3, 3, 13,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0043 : BasePool := (.node gPool3p64_pool64Part0041
    gPool3p64_pool64Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0044 : BasePool := (.node gPool3p64_pool64Part0040
    gPool3p64_pool64Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0045 : BasePool := (.node gPool3p64_pool64Part0037
    gPool3p64_pool64Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0046 : BasePool := (.leaf ⟨((2465, 6670, 2030), (-5474,
    3185, -3818), (-4318, -230,
    5999)), 3, 3, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0047 : BasePool := (.leaf ⟨((-2975, 6698, -986), (2650,
    161,
    -6902), (-6230, -3130,
    -2465)), 3, 5, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0048 : BasePool := (.node gPool3p64_pool64Part0046
    gPool3p64_pool64Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0049 : BasePool := (.leaf ⟨((-7055, 2210, -170), (1090,
    3953, 6154), (1930, 5846,
    -4097)), 3, 5, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0050 : BasePool := (.leaf ⟨((2785, 6302, 2686), (-530,
    3089,
    -6698), (-6830, 2330, 1615)),
    3, 5, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0051 : BasePool := (.node gPool3p64_pool64Part0049
    gPool3p64_pool64Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0052 : BasePool := (.node gPool3p64_pool64Part0048
    gPool3p64_pool64Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0053 : BasePool := (.leaf ⟨((-145, -6050, 4250), (6670,
    1727, 2686), (-3190, 3886,
    5423)), 3, 5, 1, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0054 : BasePool := (.leaf ⟨((-1745, 6518, -3026), (5990,
    -401, -4318), (-3970, -3470,
    -5185)), 3, 5, 4, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0055 : BasePool := (.node gPool3p64_pool64Part0053
    gPool3p64_pool64Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0056 : BasePool := (.leaf ⟨((5185, -4114, 3298), (5230,
    3425, -3950), (670, 5102,
    5311)), 3, 5, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0057 : BasePool := (.leaf ⟨((2015, -6434, 3038), (3170,
    -2015, -6370), (6370, 3038, 2209)),
    3, 5, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0058 : BasePool := (.node gPool3p64_pool64Part0056
    gPool3p64_pool64Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0059 : BasePool := (.node gPool3p64_pool64Part0055
    gPool3p64_pool64Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0060 : BasePool := (.node gPool3p64_pool64Part0052
    gPool3p64_pool64Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0061 : BasePool := (.node gPool3p64_pool64Part0045
    gPool3p64_pool64Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0062 : BasePool := (.node gPool3p64_pool64Part0030
    gPool3p64_pool64Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0063 : BasePool := (.leaf ⟨((-5185, 5158, 1094), (-5270,
    -5119, -842), (170, -1370, 7265)), 3, 5, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0064 : BasePool := (.leaf ⟨((5425, -3850, 3230), (-442,
    4369,
    5950), (-5006, -4558, 2975)), 4, 1, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0065 : BasePool := (.node gPool3p64_pool64Part0063
    gPool3p64_pool64Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0066 : BasePool := (.leaf ⟨((3521, 6178, -2030), (-3170,
    -385, -6670), (-5678, 4046, 2465)), 4, 1, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0067 : BasePool := (.leaf ⟨((-2465, -6970, 170), (-4118,
    1601,
    5930), (-5626, 1882, -4415)), 4, 1, 6, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0068 : BasePool := (.node gPool3p64_pool64Part0066
    gPool3p64_pool64Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0069 : BasePool := (.node gPool3p64_pool64Part0065
    gPool3p64_pool64Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0070 : BasePool := (.leaf ⟨((-1871, -2878, -6550),
    (2290, -6655, 2270), (-6778, -1454, 2575)), 4, 1, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0071 : BasePool := (.leaf ⟨((5423, 4114, 2890), (3886,
    -6127, 1430), (3190, 470, -6655)), 4, 1, 12, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0072 : BasePool := (.node gPool3p64_pool64Part0070
    gPool3p64_pool64Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0073 : BasePool := (.leaf ⟨((5345, 5110, 70), (4438,
    -4591, -3730), (-2534, 2738, -6385)), 4, 1, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0074 : BasePool := (.leaf ⟨((-1327, -6986, -2030),
    (-4886,
    -673, 5510), (-5390, 2330, -4495)), 4, 1, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0075 : BasePool := (.node gPool3p64_pool64Part0073
    gPool3p64_pool64Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0076 : BasePool := (.node gPool3p64_pool64Part0072
    gPool3p64_pool64Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0077 : BasePool := (.node gPool3p64_pool64Part0069
    gPool3p64_pool64Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0078 : BasePool := (.leaf ⟨((4223,
    5914, -1370), (-86, 1727, 7190), (6070, -4090, 1055)), 4, 1, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0079 : BasePool := (.leaf ⟨((5809, -4570,
    -238), (3962, 5215, -3434), (2290, 2570, 6545)), 4, 2, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0080 : BasePool := (.node gPool3p64_pool64Part0078
    gPool3p64_pool64Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0081 : BasePool := (.leaf ⟨((-3983, 6230,
    -94), (-6070, -3905, -1610), (-1406, -790, 7217)), 4, 2, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0082 : BasePool := (.leaf ⟨((145, -6670, -3190),
    (5774, 2095, -4118), (4618, -2410, 5249)), 4, 2, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0083 : BasePool := (.node gPool3p64_pool64Part0081
    gPool3p64_pool64Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0084 : BasePool := (.node gPool3p64_pool64Part0080
    gPool3p64_pool64Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0085 : BasePool := (.leaf ⟨((2527, -6490,
    2486), (-3850, 895, 6250), (-5786, -3430, -3073)), 4, 2, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0086 : BasePool := (.leaf ⟨((3535, 6170, 2030),
    (2806, -3535, 5858), (5858, -2030, -4031)), 4, 2, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0087 : BasePool := (.node gPool3p64_pool64Part0085
    gPool3p64_pool64Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0088 : BasePool := (.leaf ⟨((-1055, -6070,
    -4090), (-7286, 1265, 2), (698, 4030, -6161)), 4, 2, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0089 : BasePool := (.leaf ⟨((2975, -5270, -4250),
    (-5386, -4655, 2002), (-4102, 2290, -5711)), 4, 2, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0090 : BasePool := (.node gPool3p64_pool64Part0088
    gPool3p64_pool64Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0091 : BasePool := (.node gPool3p64_pool64Part0087
    gPool3p64_pool64Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0092 : BasePool := (.node gPool3p64_pool64Part0084
    gPool3p64_pool64Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0093 : BasePool := (.node gPool3p64_pool64Part0077
    gPool3p64_pool64Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0094 : BasePool := (.leaf ⟨((1393, -7090, 1574), (4130,
    -545, -6110), (5974, 2030, 3857)), 4, 2, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0095 : BasePool := (.leaf ⟨((1183, -2050, -7006), (290,
    7105, -2030), (7294, 50, 1217)), 4, 2, 13, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0096 : BasePool := (.node gPool3p64_pool64Part0094
    gPool3p64_pool64Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0097 : BasePool := (.leaf ⟨((-2785, -6830, -530), (-2686,
    1615, -6698), (6302, -2330, -3089)), 4, 2, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0098 : BasePool := (.leaf ⟨((-5663, 3290, 3434), (4250,
    1105, 5950), (2134, 6530, -2737)), 4, 3, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0099 : BasePool := (.node gPool3p64_pool64Part0097
    gPool3p64_pool64Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0100 : BasePool := (.node gPool3p64_pool64Part0096
    gPool3p64_pool64Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0101 : BasePool := (.leaf ⟨((-5825, 2270, 3950), (2914,
    6785, 398), (-3502, 1870, -6239)), 4, 3, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0102 : BasePool := (.leaf ⟨((1615, -1870, -6970), (-4066,
    5665, -2462), (5962, 4370, 209)), 4, 3, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0103 : BasePool := (.node gPool3p64_pool64Part0101
    gPool3p64_pool64Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0104 : BasePool := (.leaf ⟨((1055, -1370, -7190), (5626,
    -4495, 1682), (-4682, -5710, 401)), 4, 3, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0105 : BasePool := (.leaf ⟨((-4097, -4030, -4654), (2210,
    4255, -5630), (5746, -4510, -1153)), 4, 3, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0106 : BasePool := (.node gPool3p64_pool64Part0104
    gPool3p64_pool64Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0107 : BasePool := (.node gPool3p64_pool64Part0103
    gPool3p64_pool64Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0108 : BasePool := (.node gPool3p64_pool64Part0100
    gPool3p64_pool64Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0109 : BasePool := (.leaf ⟨((-3745, -3590, -5270),
    (-6170,
    497, 4046), (-1610, 6446, -3247)), 4, 5,
    4, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0110 : BasePool := (.leaf ⟨((-6545, 3434, -238), (-2570,
    -5215, -4570), (-2290, -3962, 5809)), 4, 5, 10,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0111 : BasePool := (.node gPool3p64_pool64Part0109
    gPool3p64_pool64Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0112 : BasePool := (.leaf ⟨((4145, 4390, 4270), (-1450,
    5713, -4466), (-5950, 1666, 4063)), 4, 5,
    10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0113 : BasePool := (.leaf ⟨((2465, -2378, -6554), (-6970,
    -671, -2378), (170, 6970, -2465)), 4, 5, 18,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0114 : BasePool := (.node gPool3p64_pool64Part0112
    gPool3p64_pool64Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0115 : BasePool := (.node gPool3p64_pool64Part0111
    gPool3p64_pool64Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0116 : BasePool := (.leaf ⟨((2849, 6182, 2890), (6790,
    -2255, -1870), (-682, 3374, -6545)),
    2, 1, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0117 : BasePool := (.leaf ⟨((-6545, 1190, -3230), (-2570,
    2927, 6286), (2290, 6686, -2177)), 3, 5,
    14, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0118 : BasePool := (.node gPool3p64_pool64Part0116
    gPool3p64_pool64Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0119 : BasePool := (.leaf ⟨((5999, -4010, -1618), (-682,
    1855, -7126), (4270, 5930, 1135)), 3,
    2, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0120 : BasePool := (.leaf ⟨((-3915, 348, 6264), (1380,
    -7155, 1260), (6120, 1836, 3723)), 0, 5, 5,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0121 : BasePool := (.node gPool3p64_pool64Part0119
    gPool3p64_pool64Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0122 : BasePool := (.node gPool3p64_pool64Part0118
    gPool3p64_pool64Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0123 : BasePool := (.node gPool3p64_pool64Part0115
    gPool3p64_pool64Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0124 : BasePool := (.node gPool3p64_pool64Part0108
    gPool3p64_pool64Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0125 : BasePool := (.node gPool3p64_pool64Part0093
    gPool3p64_pool64Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0126 : BasePool := (.node gPool3p64_pool64Part0062
    gPool3p64_pool64Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0127 : BasePool := (.leaf ⟨((5185, 670, 5230), (-5270,
    895,
    5110), (-170, -7310, 1105)), 1, 0, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0128 : BasePool := (.leaf ⟨((3535, -1270, -6370), (-2030,
    -7105, 290),
    (-6170, 1610, -3745)), 4, 0, 5, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0129 : BasePool := (.node gPool3p64_pool64Part0127
    gPool3p64_pool64Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0130 : BasePool := (.leaf ⟨((-765, -7344, 408), (720,
    -483,
    -7344),
    (7320, -720, 765)), 0, 5, 1, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0131 : BasePool := (.leaf ⟨((-765, 7344, -408), (-720,
    -483,
    -7344), (-7320,
    -720, 765)), 0, 5, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0132 : BasePool := (.node gPool3p64_pool64Part0130
    gPool3p64_pool64Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0133 : BasePool := (.node gPool3p64_pool64Part0129
    gPool3p64_pool64Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0134 : BasePool := (.leaf ⟨((-2805, -180, -6840), (-3060,
    -6579,
    1428), (-6120, 3372, 2421)), 0, 5, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0135 : BasePool := (.leaf ⟨((143, -6790, -2926), (4970,
    2255, -4990),
    (5474, -1870, 4607)), 1, 2, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0136 : BasePool := (.node gPool3p64_pool64Part0134
    gPool3p64_pool64Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0137 : BasePool := (.leaf ⟨((-3281, -4730, 4642), (6358,
    -785,
    3694), (-1870, 5630, 4415)), 1, 2, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0138 : BasePool := (.leaf ⟨((2785, -6302, -2686), (530,
    3089, -6698),
    (6830, 2330, 1615)), 2, 5, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0139 : BasePool := (.node gPool3p64_pool64Part0137
    gPool3p64_pool64Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0140 : BasePool := (.node gPool3p64_pool64Part0136
    gPool3p64_pool64Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0141 : BasePool := (.node gPool3p64_pool64Part0133
    gPool3p64_pool64Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0142 : BasePool := (.leaf ⟨((-5185, -5158, -1094),
    (5270, -5119, -842), (-170, -1370, 7265)), 2, 5, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0143 : BasePool := (.leaf ⟨((-5185, 3970, 3470), (3026,
    -1745, 6518), (4318, 5990, -401)), 3, 2, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0144 : BasePool := (.node gPool3p64_pool64Part0142
    gPool3p64_pool64Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0145 : BasePool := (.leaf ⟨((2191, -6910, 1462), (6962,
    1855, -1666), (1190, 1870, 7055)), 3, 3, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0146 : BasePool := (.leaf ⟨((5455, -4990, -170), (4930,
    5423,
    -986), (790, 614, 7327)), 3, 5, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0147 : BasePool := (.node gPool3p64_pool64Part0145
    gPool3p64_pool64Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0148 : BasePool := (.node gPool3p64_pool64Part0144
    gPool3p64_pool64Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0149 : BasePool := (.leaf ⟨((1055, 370, 7310), (4930,
    5423, -986), (-5410, 5014, 527)), 3, 5, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0150 : BasePool := (.leaf ⟨((-1265, 7286, -2), (6070,
    1055,
    4090), (4030, 698, -6161)), 3, 5, 11, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0151 : BasePool := (.node gPool3p64_pool64Part0149
    gPool3p64_pool64Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0152 : BasePool := (.leaf ⟨((2095, -6670, -2410), (5774,
    145,
    4618), (-4118, -3190, 5249)), 4, 3, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0153 : BasePool := (.leaf ⟨((-911, 2210, -6998), (-7198,
    1105, 1286),
    (1430, 6970, 2015)), 3, 2, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0154 : BasePool := (.node gPool3p64_pool64Part0152
    gPool3p64_pool64Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0155 : BasePool := (.node gPool3p64_pool64Part0151
    gPool3p64_pool64Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0156 : BasePool := (.node gPool3p64_pool64Part0148
    gPool3p64_pool64Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0157 : BasePool := (.node gPool3p64_pool64Part0141
    gPool3p64_pool64Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0158 : BasePool := (.leaf ⟨((-4275, 4020,
    4500), (5748, 1035, 4536), (1836, 6120, -3723)), 0, 3, 14, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0159 : BasePool := (.leaf ⟨((-2255, 1870, 6790),
    (6970, 1615, 1870), (-1010, 6970, -2255)), 1, 0, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0160 : BasePool := (.node gPool3p64_pool64Part0158
    gPool3p64_pool64Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0161 : BasePool := (.leaf ⟨((2205, 4080, 5760),
    (6672, 765, -3096), (-2304, 6120, -3453)), 0, 3, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0162 : BasePool := (.leaf ⟨((-3915, -348, -6264),
    (-1380, -7155, 1260), (-6120, 1836, 3723)), 0, 5, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0163 : BasePool := (.node gPool3p64_pool64Part0161
    gPool3p64_pool64Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0164 : BasePool := (.node gPool3p64_pool64Part0160
    gPool3p64_pool64Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0165 : BasePool := (.leaf ⟨((-2975,
    -6698, 986), (-2650, 161, -6902), (6230, -3130, -2465)), 2, 5, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0166 : BasePool := (.leaf ⟨((-4495, -3190,
    4930), (1370, -6607, -3026), (5710, -926, 4607)), 2, 5, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0167 : BasePool := (.node gPool3p64_pool64Part0165
    gPool3p64_pool64Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0168 : BasePool := (.leaf ⟨((1615, -4646,
    5522), (-5270, -4625, -2350), (4930, -3422, -4321)), 2, 5, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0169 : BasePool := (.leaf ⟨((-4495, 3190,
    -4930), (-1370, -6607, -3026), (-5710, -926, 4607)), 3, 5, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0170 : BasePool := (.node gPool3p64_pool64Part0168
    gPool3p64_pool64Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0171 : BasePool := (.node gPool3p64_pool64Part0167
    gPool3p64_pool64Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0172 : BasePool := (.node gPool3p64_pool64Part0164
    gPool3p64_pool64Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0173 : BasePool := (.leaf ⟨((-3905, 4370, 4510), (4930,
    5423, -986), (-3890, 2486, -5777)), 3, 5, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0174 : BasePool := (.leaf ⟨((1615, 4646, -5522), (5270,
    -4625, -2350), (-4930, -3422, -4321)), 3, 5, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0175 : BasePool := (.node gPool3p64_pool64Part0173
    gPool3p64_pool64Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0176 : BasePool := (.leaf ⟨((2815, 526, 6818), (2030,
    -7105,
    -290), (6530, 1982, -2849)), 2, 5, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0177 : BasePool := (.leaf ⟨((6145, 3290, 2470), (-1450,
    5887, -4234), (-3850, 3034, 5537)), 3, 5, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0178 : BasePool := (.node gPool3p64_pool64Part0176
    gPool3p64_pool64Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0179 : BasePool := (.node gPool3p64_pool64Part0175
    gPool3p64_pool64Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0180 : BasePool := (.leaf ⟨((1745, -7030, -1490), (-7174,
    -1615, -782), (418, 1630, -7201)), 2, 2, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0181 : BasePool := (.leaf ⟨((-4655, -2290, -5270), (4610,
    -5537, -1666), (-3430, -4334, 4913)), 3, 5, 1, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0182 : BasePool := (.node gPool3p64_pool64Part0180
    gPool3p64_pool64Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0183 : BasePool := (.leaf ⟨((5423, 3886, 3190), (-986,
    5423,
    -4930), (-4930, 3190, 4495)), 4, 4, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0184 : BasePool := (.leaf ⟨((5185, -4454, -2822), (-170,
    -4097, 6154), (-5270, -4250, -2975)), 1, 5, 0, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0185 : BasePool := (.node gPool3p64_pool64Part0183
    gPool3p64_pool64Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0186 : BasePool := (.node gPool3p64_pool64Part0182
    gPool3p64_pool64Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0187 : BasePool := (.node gPool3p64_pool64Part0179
    gPool3p64_pool64Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0188 : BasePool := (.node gPool3p64_pool64Part0172
    gPool3p64_pool64Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0189 : BasePool := (.node gPool3p64_pool64Part0157
    gPool3p64_pool64Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0190 : BasePool := (.leaf ⟨((-981, 7260, 1008), (-5700,
    -1395, 4500), (4608,
    -180, 5781)), 0, 3, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0191 : BasePool := (.leaf ⟨((-3915, -5916, -2088),
    (-1380,
    3213, -6516), (6120,
    -3060, -2805)), 0, 5, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0192 : BasePool := (.node gPool3p64_pool64Part0190
    gPool3p64_pool64Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0193 : BasePool := (.leaf ⟨((5215, -4970, -1670), (4130,
    5345, -3010),
    (3230, 1190, 6545)), 1, 0, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0194 : BasePool := (.leaf ⟨((-3425, -5230, -3950),
    (-6550,
    2575, 2270), (-230,
    4550, -5825)), 3, 0, 6, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0195 : BasePool := (.node gPool3p64_pool64Part0193
    gPool3p64_pool64Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0196 : BasePool := (.node gPool3p64_pool64Part0192
    gPool3p64_pool64Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0197 : BasePool := (.leaf ⟨((-6145, -2470, -3290),
    (-3470,
    -65,
    6530), (-2210, 6970, -1105)), 2, 0, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0198 : BasePool := (.leaf ⟨((6545, 2890, 1870), (3410,
    -4895, -4370),
    (-470, 4730, -5665)), 4, 0, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0199 : BasePool := (.node gPool3p64_pool64Part0197
    gPool3p64_pool64Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0200 : BasePool := (.leaf ⟨((-1077, 3780, 6264), (-7236,
    -1485,
    -348), (1080, -6180, 3915)), 0, 2, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0201 : BasePool := (.leaf ⟨((765, 6480, -3480), (-2448,
    -3075, -6264),
    (-6936, 1800, 1827)), 0, 2, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0202 : BasePool := (.node gPool3p64_pool64Part0200
    gPool3p64_pool64Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0203 : BasePool := (.node gPool3p64_pool64Part0199
    gPool3p64_pool64Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0204 : BasePool := (.node gPool3p64_pool64Part0196
    gPool3p64_pool64Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0205 : BasePool := (.leaf ⟨((-5355, -3060, -4080),
    (-4500, 5619, 1692), (2400, 3708, -5931)), 0, 5, 5, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0206 : BasePool := (.leaf ⟨((-5663, -3290, -3434),
    (-4250, 1105, 5950), (-2134, 6530, -2737)), 1, 2, 1, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0207 : BasePool := (.node gPool3p64_pool64Part0205
    gPool3p64_pool64Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0208 : BasePool := (.leaf ⟨((1055, 1370, 7190),
    (-5626, -4495, 1682), (4682, -5710, 401)), 1, 2, 10, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0209 : BasePool := (.leaf ⟨((-5825, -2270, -3950),
    (-2914, 6785, 398), (3502, 1870, -6239)), 1, 2, 16, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0210 : BasePool := (.node gPool3p64_pool64Part0208
    gPool3p64_pool64Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0211 : BasePool := (.node gPool3p64_pool64Part0207
    gPool3p64_pool64Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0212 : BasePool := (.leaf ⟨((-4097,
    4030, 4654), (-2210, 4255, -5630), (-5746, -4510, -1153)), 1, 2, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0213 : BasePool := (.leaf ⟨((5809,
    4570, 238), (-3962, 5215, -3434), (-2290, 2570, 6545)), 1, 3, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0214 : BasePool := (.node gPool3p64_pool64Part0212
    gPool3p64_pool64Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0215 : BasePool := (.leaf ⟨((145,
    6670, 3190), (-5774, 2095, -4118), (-4618, -2410, 5249)), 1, 3, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0216 : BasePool := (.leaf ⟨((-3983, -6230,
    94), (6070, -3905, -1610), (1406, -790, 7217)), 1, 3, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0217 : BasePool := (.node gPool3p64_pool64Part0215
    gPool3p64_pool64Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0218 : BasePool := (.node gPool3p64_pool64Part0214
    gPool3p64_pool64Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0219 : BasePool := (.node gPool3p64_pool64Part0211
    gPool3p64_pool64Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0220 : BasePool := (.node gPool3p64_pool64Part0204
    gPool3p64_pool64Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0221 : BasePool := (.leaf ⟨((-2785, 6830, 530), (2686,
    1615,
    -6698), (-6302, -2330, -3089)), 1, 3, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0222 : BasePool := (.leaf ⟨((1183, 2050, 7006), (-290,
    7105,
    -2030), (-7294, 50, 1217)), 1, 3, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0223 : BasePool := (.node gPool3p64_pool64Part0221
    gPool3p64_pool64Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0224 : BasePool := (.leaf ⟨((1393, 7090, -1574), (-4130,
    -545, -6110), (-5974, 2030, 3857)), 1, 3, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0225 : BasePool := (.leaf ⟨((3535, -6170, -2030), (-2806,
    -3535, 5858), (-5858, -2030, -4031)), 1, 3, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0226 : BasePool := (.node gPool3p64_pool64Part0224
    gPool3p64_pool64Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0227 : BasePool := (.node gPool3p64_pool64Part0223
    gPool3p64_pool64Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0228 : BasePool := (.leaf ⟨((-1055, 6070, 4090), (7286,
    1265, 2), (-698, 4030, -6161)), 1, 3, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0229 : BasePool := (.leaf ⟨((2975, 5270, 4250), (5386,
    -4655, 2002), (4102, 2290, -5711)), 1, 3, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0230 : BasePool := (.node gPool3p64_pool64Part0228
    gPool3p64_pool64Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0231 : BasePool := (.leaf ⟨((5425, 3850, -3230), (442,
    4369,
    5950), (5006, -4558, 2975)), 1, 4, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0232 : BasePool := (.leaf ⟨((-1871, 2878, 6550), (-2290,
    -6655, 2270), (6778, -1454, 2575)), 1, 4, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0233 : BasePool := (.node gPool3p64_pool64Part0231
    gPool3p64_pool64Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0234 : BasePool := (.node gPool3p64_pool64Part0230
    gPool3p64_pool64Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0235 : BasePool := (.node gPool3p64_pool64Part0227
    gPool3p64_pool64Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0236 : BasePool := (.leaf ⟨((3521, -6178, 2030), (3170,
    -385, -6670), (5678, 4046, 2465)), 1, 4, 7,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0237 : BasePool := (.leaf ⟨((-2465, 6970, -170), (4118,
    1601, 5930), (5626, 1882, -4415)), 1, 4, 7, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0238 : BasePool := (.node gPool3p64_pool64Part0236
    gPool3p64_pool64Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0239 : BasePool := (.leaf ⟨((4223, -5914, 1370), (86,
    1727,
    7190), (-6070, -4090, 1055)), 1, 4, 10, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0240 : BasePool := (.leaf ⟨((-1327, 6986, 2030), (4886,
    -673, 5510), (5390, 2330, -4495)), 1, 4, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0241 : BasePool := (.node gPool3p64_pool64Part0239
    gPool3p64_pool64Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0242 : BasePool := (.node gPool3p64_pool64Part0238
    gPool3p64_pool64Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0243 : BasePool := (.leaf ⟨((5345, -5110, -70), (-4438,
    -4591, -3730), (2534, 2738, -6385)), 1, 4, 12,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0244 : BasePool := (.leaf ⟨((5423, -4114, -2890), (-3886,
    -6127, 1430), (-3190, 470, -6655)), 1, 4, 13,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0245 : BasePool := (.node gPool3p64_pool64Part0243
    gPool3p64_pool64Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0246 : BasePool := (.leaf ⟨((-3745, 3590, 5270), (6170,
    497,
    4046), (1610, 6446, -3247)), 1, 5, 1,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0247 : BasePool := (.leaf ⟨((4145, -4390, -4270), (1450,
    5713, -4466), (5950, 1666, 4063)), 1, 5, 15,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0248 : BasePool := (.node gPool3p64_pool64Part0246
    gPool3p64_pool64Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0249 : BasePool := (.node gPool3p64_pool64Part0245
    gPool3p64_pool64Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0250 : BasePool := (.node gPool3p64_pool64Part0242
    gPool3p64_pool64Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0251 : BasePool := (.node gPool3p64_pool64Part0235
    gPool3p64_pool64Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0252 : BasePool := (.node gPool3p64_pool64Part0220
    gPool3p64_pool64Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0253 : BasePool := (.node gPool3p64_pool64Part0189
    gPool3p64_pool64Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0254 : BasePool := (.node gPool3p64_pool64Part0126
    gPool3p64_pool64Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0255 : BasePool := (.leaf ⟨((-6545, -3434, 238),
    (2570, -5215, -4570), (2290, -3962, 5809)), 1, 5, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0256 : BasePool := (.leaf ⟨((2465, 2378, 6554), (6970,
    -671, -2378), (-170, 6970, -2465)), 1, 5, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0257 : BasePool := (.node gPool3p64_pool64Part0255
    gPool3p64_pool64Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0258 : BasePool := (.leaf ⟨((-527, 6970, 2414), (-4310,
    -2255, 5570), (5986, -1010, 4223)), 2, 2, 7, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0259 : BasePool := (.leaf ⟨((-3487, 6050, 2434), (-3890,
    -4145,
    4730), (5234, 950, 5137)), 2, 2, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0260 : BasePool := (.node gPool3p64_pool64Part0258
    gPool3p64_pool64Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0261 : BasePool := (.node gPool3p64_pool64Part0257
    gPool3p64_pool64Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0262 : BasePool := (.leaf ⟨((2465, -6670, -2030),
    (5474, 3185, -3818), (4318, -230, 5999)), 2, 2, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0263 : BasePool := (.leaf ⟨((5249, -4930, -1682), (-782,
    1615, -7174), (5150, 5270, 625)), 2, 3, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0264 : BasePool := (.node gPool3p64_pool64Part0262
    gPool3p64_pool64Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0265 : BasePool := (.leaf ⟨((-5759, -3590, -2938), (3862,
    -6305, 134), (-2570, -1430, 6785)), 2, 3, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0266 : BasePool := (.leaf ⟨((-1153, 5630, 4654), (-4510,
    -4255,
    4030), (5746, -2210, 4097)), 2, 3, 11, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0267 : BasePool := (.node gPool3p64_pool64Part0265
    gPool3p64_pool64Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0268 : BasePool := (.node gPool3p64_pool64Part0264
    gPool3p64_pool64Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0269 : BasePool := (.node gPool3p64_pool64Part0261
    gPool3p64_pool64Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0270 : BasePool := (.leaf ⟨((-1247, -7250,
    -754), (2210, -1105, 6970), (-6946, 950, 2353)), 2, 3, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0271 : BasePool := (.leaf ⟨((-6305, -2210, 3170),
    (3298, -6239, 2210), (2014, 3298, 6305)), 2, 4, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0272 : BasePool := (.node gPool3p64_pool64Part0270
    gPool3p64_pool64Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0273 : BasePool := (.leaf ⟨((4433, 4706, -3590),
    (-5794, 4367, -1430), (1210, 3670, 6305)), 2, 4, 8, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0274 : BasePool := (.leaf ⟨((-6785, -2570, 1430), (2938,
    -5759, 3590), (-134, 3862, 6305)), 2, 4, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0275 : BasePool := (.node gPool3p64_pool64Part0273
    gPool3p64_pool64Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0276 : BasePool := (.node gPool3p64_pool64Part0272
    gPool3p64_pool64Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0277 : BasePool := (.leaf ⟨((209, -5962,
    -4370), (-6970, -1615, 1870), (-2462, 4066, -5665)), 2, 4, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0278 : BasePool := (.leaf ⟨((3311, 6602,
    370), (4550, -2575, 5230), (4798, -2114, -5215)), 2, 4, 15, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0279 : BasePool := (.node gPool3p64_pool64Part0277
    gPool3p64_pool64Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0280 : BasePool := (.leaf ⟨((-1679,
    -5378, 4790), (3950, 3425, 5230), (-6022, 3746, 2095)), 2, 4, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0281 : BasePool := (.leaf ⟨((-625, -5650,
    -4730), (-958, 4769, -5570), (7306, 142, -1135)), 2, 4, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0282 : BasePool := (.node gPool3p64_pool64Part0280
    gPool3p64_pool64Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0283 : BasePool := (.node gPool3p64_pool64Part0279
    gPool3p64_pool64Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0284 : BasePool := (.node gPool3p64_pool64Part0276
    gPool3p64_pool64Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0285 : BasePool := (.node gPool3p64_pool64Part0269
    gPool3p64_pool64Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0286 : BasePool := (.leaf ⟨((-1745, -6518, 3026), (-5990,
    -401, -4318), (3970, -3470, -5185)), 2, 5, 1,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0287 : BasePool := (.leaf ⟨((2095, 4318, -5626), (-1310,
    6001, 4118), (6970, -170, 2465)), 2, 5, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0288 : BasePool := (.node gPool3p64_pool64Part0286
    gPool3p64_pool64Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0289 : BasePool := (.leaf ⟨((-7055, -2210, 170), (-1090,
    3953, 6154), (-1930, 5846, -4097)), 2, 5, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0290 : BasePool := (.leaf ⟨((2015, 6434, -3038), (-3170,
    -2015, -6370), (-6370, 3038, 2209)), 2, 5, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0291 : BasePool := (.node gPool3p64_pool64Part0289
    gPool3p64_pool64Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0292 : BasePool := (.node gPool3p64_pool64Part0288
    gPool3p64_pool64Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0293 : BasePool := (.leaf ⟨((5185, 4114, -3298), (-5230,
    3425, -3950), (-670, 5102, 5311)), 2, 5,
    16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0294 : BasePool := (.leaf ⟨((-4079, -2410, -5678),
    (-5878,
    -545, 4454), (-1870, 6970, -1615)), 3, 3, 4,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0295 : BasePool := (.node gPool3p64_pool64Part0293
    gPool3p64_pool64Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0296 : BasePool := (.leaf ⟨((3535, 6170, -2030), (2806,
    -3535, -5858), (-5858, 2030, -4031)), 3, 3,
    12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0297 : BasePool := (.leaf ⟨((7183, 1610, 706), (1450,
    -7105,
    1450), (994, -1270, -7217)), 3, 3, 15,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0298 : BasePool := (.node gPool3p64_pool64Part0296
    gPool3p64_pool64Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0299 : BasePool := (.node gPool3p64_pool64Part0295
    gPool3p64_pool64Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0300 : BasePool := (.node gPool3p64_pool64Part0292
    gPool3p64_pool64Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0301 : BasePool := (.leaf ⟨((5615, 4030, 2630), (4786,
    -4255, -3698), (-502, 4510,
    -5839)), 3, 3, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0302 : BasePool := (.leaf ⟨((-4625, -5770, -50), (2806,
    -2305, 6442), (-5042, 4010,
    3631)), 3, 3, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0303 : BasePool := (.node gPool3p64_pool64Part0301
    gPool3p64_pool64Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0304 : BasePool := (.leaf ⟨((-2639, 6902, -290), (3590,
    1105, -6370), (-5902,
    -2414, -3745)), 3, 4, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0305 : BasePool := (.leaf ⟨((2927, -6686, 1190), (-6286,
    -2177, 3230), (-2570,
    -2290, -6545)), 3, 4, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0306 : BasePool := (.node gPool3p64_pool64Part0304
    gPool3p64_pool64Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0307 : BasePool := (.node gPool3p64_pool64Part0303
    gPool3p64_pool64Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0308 : BasePool := (.leaf ⟨((-911, 6998, -2210), (1430,
    -2015,
    -6970), (-7198, -1286, -1105)), 3, 4, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0309 : BasePool := (.leaf ⟨((5423, 2686, 4250), (-4814,
    4577,
    3250), (-1450, -5150, 5105)), 3, 4, 10, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0310 : BasePool := (.node gPool3p64_pool64Part0308
    gPool3p64_pool64Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0311 : BasePool := (.leaf ⟨((-545, -7090, -2030), (7022,
    -1121, 2030), (-2254, -1778, 6815)), 3, 4, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0312 : BasePool := (.leaf ⟨((-5567, -3694, -3170), (4306,
    -5983, -590), (-2270, -2290, 6655)), 3, 4, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0313 : BasePool := (.node gPool3p64_pool64Part0311
    gPool3p64_pool64Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0314 : BasePool := (.node gPool3p64_pool64Part0310
    gPool3p64_pool64Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0315 : BasePool := (.node gPool3p64_pool64Part0307
    gPool3p64_pool64Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0316 : BasePool := (.node gPool3p64_pool64Part0300
    gPool3p64_pool64Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0317 : BasePool := (.node gPool3p64_pool64Part0285
    gPool3p64_pool64Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0318 : BasePool := (.leaf ⟨((2465, 4930, -4930), (-6242,
    -769, -3890), (-3106, 5458, 3905)), 3, 4, 16, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0319 : BasePool := (.leaf ⟨((4097, -5846, -1930), (-6154,
    -3953, -1090), (-170, 2210, -7055)), 3, 4, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0320 : BasePool := (.node gPool3p64_pool64Part0318
    gPool3p64_pool64Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0321 : BasePool := (.leaf ⟨((-5729, -1078, -4550), (1190,
    -7295, 230), (-4522, -554, 5825)), 3, 4, 18,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0322 : BasePool := (.leaf ⟨((2465, 3130, 6230), (6902,
    -161,
    -2650), (-986, 6698, -2975)), 3, 4, 18, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0323 : BasePool := (.node gPool3p64_pool64Part0321
    gPool3p64_pool64Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0324 : BasePool := (.node gPool3p64_pool64Part0320
    gPool3p64_pool64Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0325 : BasePool := (.leaf ⟨((-3535, -2078, -6154), (6370,
    -2479, -2822), (-1270, -6650, 2975)), 3,
    5, 1, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0326 : BasePool := (.leaf ⟨((-4495, -1682, -5626), (1090,
    -7201, 1282), (-5770, -50, 4625)), 3, 5, 5,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0327 : BasePool := (.node gPool3p64_pool64Part0325
    gPool3p64_pool64Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0328 : BasePool := (.leaf ⟨((-1105, 5746, -4522), (-1330,
    -4655, -5590), (-7190, -22, 1729)), 3, 5,
    5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0329 : BasePool := (.leaf ⟨((5665, 2462, 4066), (4370,
    -209,
    -5962), (-1870, 6970, -1615)), 3, 5, 6,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0330 : BasePool := (.node gPool3p64_pool64Part0328
    gPool3p64_pool64Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0331 : BasePool := (.node gPool3p64_pool64Part0327
    gPool3p64_pool64Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0332 : BasePool := (.node gPool3p64_pool64Part0324
    gPool3p64_pool64Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0333 : BasePool := (.leaf ⟨((4145, 2410, 5630), (950,
    6463,
    -3466), (-6050, 2666,
    3313)), 3, 5, 16, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0334 : BasePool := (.leaf ⟨((2465, -6554, 2378), (-6970,
    -2255, 1010), (-170, -2578,
    -6929)), 3, 5, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0335 : BasePool := (.node gPool3p64_pool64Part0333
    gPool3p64_pool64Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0336 : BasePool := (.leaf ⟨((-1615, -2234, -6862), (6970,
    -2305, -890), (-1870,
    -6662, 2609)), 3, 5, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0337 : BasePool := (.leaf ⟨((3521, -4250, -4922), (4022,
    -2975, 5446), (-5110,
    -5270, 895)), 4, 2, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0338 : BasePool := (.node gPool3p64_pool64Part0336
    gPool3p64_pool64Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0339 : BasePool := (.node gPool3p64_pool64Part0335
    gPool3p64_pool64Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0340 : BasePool := (.leaf ⟨((-769, -3890, -6242), (5458,
    3905,
    -3106), (4930, -4930, 2465)), 4, 2, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0341 : BasePool := (.leaf ⟨((-3377, 6230, 2114), (3430,
    3695, -5410),
    (-5614, -1490, -4577)), 4, 2, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0342 : BasePool := (.node gPool3p64_pool64Part0340
    gPool3p64_pool64Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0343 : BasePool := (.leaf ⟨((5423, 2890, 4114), (3190,
    -6655,
    470), (3886, 1430, -6127)), 4, 2, 15, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0344 : BasePool := (.leaf ⟨((1105, -6370, 3590), (-2414,
    -3745,
    -5902), (6902, -290, -2639)), 4, 2, 18, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0345 : BasePool := (.node gPool3p64_pool64Part0343
    gPool3p64_pool64Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0346 : BasePool := (.node gPool3p64_pool64Part0342
    gPool3p64_pool64Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0347 : BasePool := (.node gPool3p64_pool64Part0339
    gPool3p64_pool64Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0348 : BasePool := (.node gPool3p64_pool64Part0332
    gPool3p64_pool64Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0349 : BasePool := (.leaf ⟨((-1951,
    -2210, -6782), (782, -7055, 2074), (-7090, -170, 2095)), 4, 3, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0350 : BasePool := (.leaf ⟨((-143, 4970,
    5474), (-6790, -2255, 1870), (2926, -4990, 4607)), 4, 3, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0351 : BasePool := (.node gPool3p64_pool64Part0349
    gPool3p64_pool64Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0352 : BasePool := (.leaf ⟨((527, 5410,
    5014), (-7310, 1055, -370), (-986, -4930, 5423)), 4, 3, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0353 : BasePool := (.leaf ⟨((1937, 1534, 6970),
    (-2834, -6463, 2210), (6550, -3250, -1105)), 4, 4, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0354 : BasePool := (.node gPool3p64_pool64Part0352
    gPool3p64_pool64Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0355 : BasePool := (.node gPool3p64_pool64Part0351
    gPool3p64_pool64Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0356 : BasePool := (.leaf ⟨((2609,
    -6662, 1870), (890, 2305, 6970), (-6862, -2234, 1615)), 4, 4, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0357 : BasePool := (.leaf ⟨((1025, 5950,
    4270), (658, -4369, 5930), (7294, -442, -1135)), 4, 4, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0358 : BasePool := (.node gPool3p64_pool64Part0356
    gPool3p64_pool64Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0359 : BasePool := (.leaf ⟨((1055, 5410,
    4930), (2402, -4961, 4930), (6914, 898, -2465)), 4, 4, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0360 : BasePool := (.leaf ⟨((6719, 2158, -2210),
    (-2210, 7055, 170), (2158, 506, 7055)), 4, 4, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0361 : BasePool := (.node gPool3p64_pool64Part0359
    gPool3p64_pool64Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0362 : BasePool := (.node gPool3p64_pool64Part0358
    gPool3p64_pool64Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0363 : BasePool := (.node gPool3p64_pool64Part0355
    gPool3p64_pool64Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0364 : BasePool := (.leaf ⟨((-2479,
    -2078, -6650), (6370, -3535, -1270), (-2822, -6154, 2975)), 4, 4, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0365 : BasePool := (.leaf ⟨((1855,
    4010, 5930), (-682, -5999, 4270), (7126, -1618, -1135)), 4, 4, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0366 : BasePool := (.node gPool3p64_pool64Part0364
    gPool3p64_pool64Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0367 : BasePool := (.leaf ⟨((-4097, -4654, -4030),
    (-5746,
    1153, 4510), (-2210, 5630, -4255)), 4, 4, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0368 : BasePool := (.leaf ⟨((-5185, -3970, -3470),
    (-3026,
    -1745, 6518), (-4318, 5990, -401)), 2, 3, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0369 : BasePool := (.node gPool3p64_pool64Part0367
    gPool3p64_pool64Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0370 : BasePool := (.node gPool3p64_pool64Part0366
    gPool3p64_pool64Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0371 : BasePool := (.leaf ⟨((6145, -3290, -2470), (1450,
    5887, -4234), (3850, 3034, 5537)), 2, 5, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0372 : BasePool := (.leaf ⟨((-4655, 5510, 1630), (-5590,
    -3857, -2926), (-1330, -3074, 6593)), 3, 5, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0373 : BasePool := (.node gPool3p64_pool64Part0371
    gPool3p64_pool64Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0374 : BasePool := (.leaf ⟨((-1105, 6970, 2210), (-6550,
    -1937, 2834), (3250, -1534, 6463)), 3, 5, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0375 : BasePool := (.leaf ⟨((1105, 3290, -6530), (4250,
    -5663, -2134), (-5950, -3434, -2737)), 3, 5, 17,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0376 : BasePool := (.node gPool3p64_pool64Part0374
    gPool3p64_pool64Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0377 : BasePool := (.node gPool3p64_pool64Part0373
    gPool3p64_pool64Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0378 : BasePool := (.node gPool3p64_pool64Part0370
    gPool3p64_pool64Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0379 : BasePool := (.node gPool3p64_pool64Part0363
    gPool3p64_pool64Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0380 : BasePool := (.node gPool3p64_pool64Part0348
    gPool3p64_pool64Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0381 : BasePool := (.node gPool3p64_pool64Part0317
    gPool3p64_pool64Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0382 : BasePool := (.leaf ⟨((2191, 6910, -1462), (-6962,
    1855, -1666), (-1190, 1870, 7055)), 2, 2, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0383 : BasePool := (.leaf ⟨((1745, 7030, 1490), (7174,
    -1615,
    -782), (-418, 1630, -7201)), 3, 3, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0384 : BasePool := (.node gPool3p64_pool64Part0382
    gPool3p64_pool64Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0385 : BasePool := (.leaf ⟨((-6895, 1870, 1910), (350,
    -4607,
    5774), (2650, 5474, 4207)), 3, 5, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0386 : BasePool := (.leaf ⟨((3535, 1270, 6370), (2030,
    -7105, 290),
    (6170, 1610, -3745)), 1, 0, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0387 : BasePool := (.node gPool3p64_pool64Part0385
    gPool3p64_pool64Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0388 : BasePool := (.node gPool3p64_pool64Part0384
    gPool3p64_pool64Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0389 : BasePool := (.leaf ⟨((-2805, 180, 6840), (3060,
    -6579,
    1428), (6120, 3372, 2421)), 0, 5, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0390 : BasePool := (.leaf ⟨((2095, 6670, 2410), (-5774,
    145,
    4618),
    (4118, -3190, 5249)), 1, 2, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0391 : BasePool := (.node gPool3p64_pool64Part0389
    gPool3p64_pool64Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0392 : BasePool := (.leaf ⟨((5455, 4990, 170), (-4930,
    5423,
    -986),
    (-790, 614, 7327)), 2, 5, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0393 : BasePool := (.leaf ⟨((1055, -370, -7310), (-4930,
    5423, -986), (5410,
    5014, 527)), 2, 5, 4, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0394 : BasePool := (.node gPool3p64_pool64Part0392
    gPool3p64_pool64Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0395 : BasePool := (.node gPool3p64_pool64Part0391
    gPool3p64_pool64Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0396 : BasePool := (.node gPool3p64_pool64Part0388
    gPool3p64_pool64Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0397 : BasePool := (.leaf ⟨((143, 6790, 2926), (-4970,
    2255,
    -4990), (-5474, -1870, 4607)), 4, 3, 11, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0398 : BasePool := (.leaf ⟨((-3281, 4730, -4642), (-6358,
    -785,
    3694), (1870, 5630, 4415)), 4, 3, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0399 : BasePool := (.node gPool3p64_pool64Part0397
    gPool3p64_pool64Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0400 : BasePool := (.leaf ⟨((-2255, -1870, -6790),
    (-6970,
    1615, 1870), (1010, 6970, -2255)), 4, 0, 2, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0401 : BasePool := (.leaf ⟨((2205, -4080, -5760), (-6672,
    765,
    -3096), (2304, 6120, -3453)), 0, 2, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0402 : BasePool := (.node gPool3p64_pool64Part0400
    gPool3p64_pool64Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0403 : BasePool := (.node gPool3p64_pool64Part0399
    gPool3p64_pool64Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0404 : BasePool := (.leaf ⟨((-4275, -4020, -4500),
    (-5748, 1035, 4536), (-1836, 6120, -3723)), 0, 2, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0405 : BasePool := (.leaf ⟨((-911, -2210, 6998),
    (7198, 1105, 1286), (-1430, 6970, 2015)), 2, 3, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0406 : BasePool := (.node gPool3p64_pool64Part0404
    gPool3p64_pool64Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0407 : BasePool := (.leaf ⟨((5999, 4010, 1618),
    (682, 1855, -7126), (-4270, 5930, 1135)), 2, 3, 12, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0408 : BasePool := (.leaf ⟨((-1825, -5770, -4250),
    (6826, -2735, 782), (-2182, -3730, 6001)), 2, 3, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0409 : BasePool := (.node gPool3p64_pool64Part0407
    gPool3p64_pool64Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0410 : BasePool := (.node gPool3p64_pool64Part0406
    gPool3p64_pool64Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0411 : BasePool := (.node gPool3p64_pool64Part0403
    gPool3p64_pool64Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0412 : BasePool := (.node gPool3p64_pool64Part0396
    gPool3p64_pool64Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0413 : BasePool := (.leaf ⟨((-6545, -1190, 3230), (2570,
    2927, 6286), (-2290, 6686, -2177)), 2, 5, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0414 : BasePool := (.leaf ⟨((2849, -6182, -2890), (-6790,
    -2255, -1870), (682, 3374, -6545)), 3, 4, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0415 : BasePool := (.node gPool3p64_pool64Part0413
    gPool3p64_pool64Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0416 : BasePool := (.leaf ⟨((-785, -6770, 2870), (-4730,
    -1745, -5410), (5630, -2410, -4145)), 2, 0, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0417 : BasePool := (.leaf ⟨((2465, -170, -6970), (-2030,
    7055, -890), (6670, 2210, 2305)), 3, 0, 2, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0418 : BasePool := (.node gPool3p64_pool64Part0416
    gPool3p64_pool64Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0419 : BasePool := (.node gPool3p64_pool64Part0415
    gPool3p64_pool64Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0420 : BasePool := (.leaf ⟨((3695, 2270, -5990), (-6230,
    -335, -3970), (-1490, 7030, 1745)), 2, 0, 10,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0421 : BasePool := (.leaf ⟨((-867, 7344, 0), (6480, 765,
    -3480), (-3456, -408, -6525)), 0, 1, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0422 : BasePool := (.node gPool3p64_pool64Part0420
    gPool3p64_pool64Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0423 : BasePool := (.leaf ⟨((-1395, 6732, 2724), (-180,
    -2805, 6840), (7260, 1224, 693)), 0, 6, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0424 : BasePool := (.leaf ⟨((-6525, -408, 3456), (3480,
    -765, 6480), (0, 7344, 867)), 0, 5, 2, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0425 : BasePool := (.node gPool3p64_pool64Part0423
    gPool3p64_pool64Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0426 : BasePool := (.node gPool3p64_pool64Part0422
    gPool3p64_pool64Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0427 : BasePool := (.node gPool3p64_pool64Part0419
    gPool3p64_pool64Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0428 : BasePool := (.leaf ⟨((1247, 5546, -4730), (-6554,
    -1247, -3190), (-3190, 4730, 4705)), 2, 1, 6,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0429 : BasePool := (.leaf ⟨((-2815, 6530, -2030), (-6818,
    -2849, 290), (-526, 1982, 7105)), 2, 1, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0430 : BasePool := (.node gPool3p64_pool64Part0428
    gPool3p64_pool64Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0431 : BasePool := (.leaf ⟨((2111, -6202, 3430), (-1610,
    -3905, -6070), (6902, 986, -2465)), 2, 1, 11,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0432 : BasePool := (.leaf ⟨((-5713, -4234, -2030),
    (-4234,
    3263, 5110), (-2030, 5110, -4945)), 2, 1, 12,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0433 : BasePool := (.node gPool3p64_pool64Part0431
    gPool3p64_pool64Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0434 : BasePool := (.node gPool3p64_pool64Part0430
    gPool3p64_pool64Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0435 : BasePool := (.leaf ⟨((5777, 4586, -530), (4486,
    -5777, -1090), (-1090, 530, -7295)),
    2, 1, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0436 : BasePool := (.leaf ⟨((607, -7370, 26), (-1450,
    -145,
    -7250), (7226, 590, -1457)), 2, 2, 6,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0437 : BasePool := (.node gPool3p64_pool64Part0435
    gPool3p64_pool64Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0438 : BasePool := (.leaf ⟨((1855, -5930, 4010), (7126,
    1135, -1618), (682, 4270, 5999)), 2, 3, 10,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0439 : BasePool := (.leaf ⟨((-401, -3470, 6518), (4318,
    5185, 3026), (-5990, 3970, 1745)), 2, 3, 15,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0440 : BasePool := (.node gPool3p64_pool64Part0438
    gPool3p64_pool64Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0441 : BasePool := (.node gPool3p64_pool64Part0437
    gPool3p64_pool64Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0442 : BasePool := (.node gPool3p64_pool64Part0434
    gPool3p64_pool64Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0443 : BasePool := (.node gPool3p64_pool64Part0427
    gPool3p64_pool64Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0444 : BasePool := (.node gPool3p64_pool64Part0412
    gPool3p64_pool64Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0445 : BasePool := (.leaf ⟨((-1343, -6890, -2326), (6970,
    -545,
    -2410), (2074, -2630, 6593)), 2, 3, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0446 : BasePool := (.leaf ⟨((-2255, -4310, 5570), (982,
    5599, 4730),
    (-6974, 2182, -1135)), 2, 4, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0447 : BasePool := (.node gPool3p64_pool64Part0445
    gPool3p64_pool64Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0448 : BasePool := (.leaf ⟨((4625, 4646, -3422), (5270,
    -1615,
    4930), (2350, -5522, -4321)), 2, 5, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0449 : BasePool := (.leaf ⟨((6545, 3374, 682), (-1870,
    2255,
    6790),
    (2890, -6182, 2849)), 2, 5, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0450 : BasePool := (.node gPool3p64_pool64Part0448
    gPool3p64_pool64Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0451 : BasePool := (.node gPool3p64_pool64Part0447
    gPool3p64_pool64Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0452 : BasePool := (.leaf ⟨((-3535, -6154, -2078),
    (-1270,
    2975, -6650), (6370, -2822, -2479)), 2, 6, 2, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0453 : BasePool := (.leaf ⟨((-7105, -1954, 622), (2030,
    -6385,
    3130), (-290, 3178, 6671)), 2, 6, 11, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0454 : BasePool := (.node gPool3p64_pool64Part0452
    gPool3p64_pool64Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0455 : BasePool := (.leaf ⟨((1025, -658, 7294), (-5950,
    -4369,
    442), (4270, -5930, -1135)), 2, 6, 12, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0456 : BasePool := (.leaf ⟨((2255, 4970, 4990), (-6790,
    143,
    2926),
    (1870, -5474, 4607)), 2, 6, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0457 : BasePool := (.node gPool3p64_pool64Part0455
    gPool3p64_pool64Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0458 : BasePool := (.node gPool3p64_pool64Part0454
    gPool3p64_pool64Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0459 : BasePool := (.node gPool3p64_pool64Part0451
    gPool3p64_pool64Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0460 : BasePool := (.leaf ⟨((-1055, 4090, -6070),
    (7190, 1727, -86), (1370, -5914, -4223)), 2, 6, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0461 : BasePool := (.leaf ⟨((-2177, -6286, -3230),
    (-6686, 2927, -1190), (2290, 2570, -6545)), 3, 1, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0462 : BasePool := (.node gPool3p64_pool64Part0460
    gPool3p64_pool64Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0463 : BasePool := (.leaf ⟨((-5215, 5230,
    -370), (-5198, -5089, 1330), (686, 1198, 7265)), 3, 1, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0464 : BasePool := (.leaf ⟨((3745, 5270, -3590),
    (-6374, 2975, -2282), (-182, 4250, 6049)), 3, 2, 2, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0465 : BasePool := (.node gPool3p64_pool64Part0463
    gPool3p64_pool64Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0466 : BasePool := (.node gPool3p64_pool64Part0462
    gPool3p64_pool64Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0467 : BasePool := (.leaf ⟨((3775, 4730,
    -4250), (-6074, 4145, -782), (1882, 3890, 6001)), 3, 2, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0468 : BasePool := (.leaf ⟨((4769, -5570, -958),
    (-142, 1135, -7306), (5650, 4730, 625)), 3, 2, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0469 : BasePool := (.node gPool3p64_pool64Part0467
    gPool3p64_pool64Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0470 : BasePool := (.leaf ⟨((-5455, -3470, 3590),
    (4094, -65, 6158), (-2858, 6530, 1969)), 3, 3, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0471 : BasePool := (.leaf ⟨((-2161, 1198, -6970), (2270,
    -6785, -1870), (-6698, -2686, 1615)), 3, 4, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0472 : BasePool := (.node gPool3p64_pool64Part0470
    gPool3p64_pool64Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0473 : BasePool := (.node gPool3p64_pool64Part0469
    gPool3p64_pool64Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0474 : BasePool := (.node gPool3p64_pool64Part0466
    gPool3p64_pool64Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0475 : BasePool := (.node gPool3p64_pool64Part0459
    gPool3p64_pool64Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0476 : BasePool := (.leaf ⟨((5729, 3178, -3430), (-1190,
    -4255, -5930), (-4522, 5146, -2785)), 3, 4, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0477 : BasePool := (.leaf ⟨((-6239, -3298, -2210), (2210,
    -6305, 3170), (-3298, 2014, 6305)), 3, 4, 18, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0478 : BasePool := (.node gPool3p64_pool64Part0476
    gPool3p64_pool64Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0479 : BasePool := (.leaf ⟨((6655, -442, -3194), (-2890,
    2431, -6358), (1430, 6970, 2015)), 3, 6, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0480 : BasePool := (.leaf ⟨((2095, -6610, -2570), (1310,
    -2273, 6914), (-6970, -2414, 527)), 3, 6, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0481 : BasePool := (.node gPool3p64_pool64Part0479
    gPool3p64_pool64Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0482 : BasePool := (.node gPool3p64_pool64Part0478
    gPool3p64_pool64Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0483 : BasePool := (.leaf ⟨((1855, 6650, 2650), (-4570,
    -1007, 5726), (5510, -3074, 3857)), 3, 6, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0484 : BasePool := (.leaf ⟨((-2975, -4558, -5006),
    (-5950,
    4369, -442), (3230, 3850, -5425)), 3, 6, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0485 : BasePool := (.node gPool3p64_pool64Part0483
    gPool3p64_pool64Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0486 : BasePool := (.leaf ⟨((117, 7320, -1044), (456,
    1035,
    7308), (7380, -180, -435)), 0, 2, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0487 : BasePool := (.leaf ⟨((1937, -6550, -2834), (6970,
    1105, 2210), (-1534, -3250, 6463)), 2, 2, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0488 : BasePool := (.node gPool3p64_pool64Part0486
    gPool3p64_pool64Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0489 : BasePool := (.node gPool3p64_pool64Part0485
    gPool3p64_pool64Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0490 : BasePool := (.node gPool3p64_pool64Part0482
    gPool3p64_pool64Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0491 : BasePool := (.leaf ⟨((-2305, 2210, 6670), (-6110,
    -4097, -754), (3470, -5746, 3103)),
    2, 6, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0492 : BasePool := (.leaf ⟨((-7295, -1010, -670), (670,
    -6767, 2906), (-1010, 2806, 6767)), 2, 6, 5,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0493 : BasePool := (.node gPool3p64_pool64Part0491
    gPool3p64_pool64Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0494 : BasePool := (.leaf ⟨((-3505, 3470, -5510), (2690,
    -4927, -4814), (-5930, -4286, 1073)), 2, 6,
    7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0495 : BasePool := (.leaf ⟨((-4207, 2650, 5474), (-1910,
    -6895, 1870), (5774, -350, 4607)), 3, 2, 1,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0496 : BasePool := (.node gPool3p64_pool64Part0494
    gPool3p64_pool64Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0497 : BasePool := (.node gPool3p64_pool64Part0493
    gPool3p64_pool64Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0498 : BasePool := (.leaf ⟨((-4255, -1610, -5830), (5930,
    -2513, -3634), (-1190, -6766,
    2737)), 3, 5, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0499 : BasePool := (.leaf ⟨((-4945, -2030, -5110),
    (-2030,
    -5713, 4234), (-5110, 4234,
    3263)), 3, 6, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0500 : BasePool := (.node gPool3p64_pool64Part0498
    gPool3p64_pool64Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0501 : BasePool := (.leaf ⟨((2639, 4550, -5198), (-1798,
    5825, 4186), (6670, -230,
    3185)), 2, 2, 15, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0502 : BasePool := (.leaf ⟨((-5345, -1498, -4886), (1190,
    6511, -3298), (4970, -3170,
    -4465)), 3, 6, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0503 : BasePool := (.node gPool3p64_pool64Part0501
    gPool3p64_pool64Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0504 : BasePool := (.node gPool3p64_pool64Part0500
    gPool3p64_pool64Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0505 : BasePool := (.node gPool3p64_pool64Part0497
    gPool3p64_pool64Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0506 : BasePool := (.node gPool3p64_pool64Part0490
    gPool3p64_pool64Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0507 : BasePool := (.node gPool3p64_pool64Part0475
    gPool3p64_pool64Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0508 : BasePool := (.node gPool3p64_pool64Part0444
    gPool3p64_pool64Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0509 : BasePool := (.node gPool3p64_pool64Part0381
    gPool3p64_pool64Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p64_pool64Part0510 : BasePool := (.node gPool3p64_pool64Part0254
    gPool3p64_pool64Part0509)

/-- Generated certificate root. -/
noncomputable def pool64 : BasePool := gPool3p64_pool64Part0510

theorem pool64_ok : poolValid 17 29 dirs17 dirs29 pool64 = true := by
  decide +kernel

end Sun273568.Quad.Geo3
