/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable3

/-! # Quad Geo Pool3p41 -/

@[expose] public section

namespace Sun273568.Quad.Geo3
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool41` for the quad geo pool3p41 case. -/
noncomputable abbrev gPool3p41_pool41Part0000 : BasePool := (.leaf ⟨((3185, -230, 6670), (3818,
    -5999, -2030), (5474, 4318, -2465)), 4, 4, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0001 : BasePool := (.leaf ⟨((-3425, -6550, 230), (22,
    -271,
    -7390), (6554, -3422, 145)), 4, 4, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0002 : BasePool := (.node gPool3p41_pool41Part0000
    gPool3p41_pool41Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0003 : BasePool := (.leaf ⟨((4223, -5714, 2050), (-3214,
    -4223, -5150), (5150, 2050, -4895)), 4, 4, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0004 : BasePool := (.leaf ⟨((2465, -6242, 3106), (4930,
    -769,
    -5458), (4930, 3890, 3905)), 4, 6, 17, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0005 : BasePool := (.node gPool3p41_pool41Part0003
    gPool3p41_pool41Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0006 : BasePool := (.node gPool3p41_pool41Part0002
    gPool3p41_pool41Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0007 : BasePool := (.leaf ⟨((2465, 4930, -4930),
    (-6670, 145, -3190), (-2030, 5510, 4495)), 3, 0, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0008 : BasePool := (.leaf ⟨((-435, 7308, -1044), (-5220,
    435, 5220), (5220, 1044, 5133)), 0, 6, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0009 : BasePool := (.node gPool3p41_pool41Part0007
    gPool3p41_pool41Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0010 : BasePool := (.leaf ⟨((6545, -1870, -2890), (-3298,
    -5185, -4114), (-986, 4930, -5423)), 1, 2, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0011 : BasePool := (.leaf ⟨((-1615, 5270, -4930), (-4454,
    3247,
    4930), (5678, 4046, 2465)), 1, 4, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0012 : BasePool := (.node gPool3p41_pool41Part0010
    gPool3p41_pool41Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0013 : BasePool := (.node gPool3p41_pool41Part0009
    gPool3p41_pool41Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0014 : BasePool := (.node gPool3p41_pool41Part0006
    gPool3p41_pool41Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0015 : BasePool := (.leaf ⟨((4365, 3780, -4620),
    (4620, 1485, 5580), (3780, -6180, -1485)), 0, 0, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0016 : BasePool := (.leaf ⟨((-5455, 3470, 3590), (170,
    -5185, 5270), (4990, 3970, 3745)), 1, 0, 11, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0017 : BasePool := (.node gPool3p41_pool41Part0015
    gPool3p41_pool41Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0018 : BasePool := (.leaf ⟨((-3905, 6070, 1610), (4370,
    1265, 5830), (4510, 4030, -4255)), 2, 0, 16, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0019 : BasePool := (.leaf ⟨((6511, 3298, 1190), (-3502,
    6239,
    1870), (-170, -2210, 7055)), 2, 1, 0, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0020 : BasePool := (.node gPool3p41_pool41Part0018
    gPool3p41_pool41Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0021 : BasePool := (.node gPool3p41_pool41Part0017
    gPool3p41_pool41Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0022 : BasePool := (.leaf ⟨((6511, -3502, -170),
    (-3298, -6239, 2210), (-1190, -1870, -7055)), 3, 1, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0023 : BasePool := (.leaf ⟨((7265, 1370, 170), (-370,
    1055, 7310), (1330, -7190, 1105)), 1, 0, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0024 : BasePool := (.node gPool3p41_pool41Part0022
    gPool3p41_pool41Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0025 : BasePool := (.leaf ⟨((145, 7390, 230), (3190,
    145, -6670), (-6670, 230, -3185)), 2, 0, 15, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0026 : BasePool := (.leaf ⟨((-5781, 1008, -4500), (-4608,
    -981,
    5700), (180, 7260, 1395)), 0, 4, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0027 : BasePool := (.node gPool3p41_pool41Part0025
    gPool3p41_pool41Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0028 : BasePool := (.node gPool3p41_pool41Part0024
    gPool3p41_pool41Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0029 : BasePool := (.node gPool3p41_pool41Part0021
    gPool3p41_pool41Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0030 : BasePool := (.node gPool3p41_pool41Part0014
    gPool3p41_pool41Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0031 : BasePool := (.leaf ⟨((4769, 2042,
    5270), (-5510, 145, 4930), (1258, -7106, 1615)), 1, 1, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0032 : BasePool := (.leaf ⟨((-5537, 3850, 3034),
    (-2470, -6145, 3290), (4234, 1450, 5887)), 1, 2, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0033 : BasePool := (.node gPool3p41_pool41Part0031
    gPool3p41_pool41Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0034 : BasePool := (.leaf ⟨((3887, 3170, -5434),
    (-3730, 6305, 1010), (5066, 2210, 4913)), 1, 2, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0035 : BasePool := (.leaf ⟨((6433, -2506, 2650), (2806,
    6833, -350), (-2330, 1310, 6895)), 3, 1, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0036 : BasePool := (.node gPool3p41_pool41Part0034
    gPool3p41_pool41Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0037 : BasePool := (.node gPool3p41_pool41Part0033
    gPool3p41_pool41Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0038 : BasePool := (.leaf ⟨((-7055, -1090,
    1930), (782, 4801, 5570), (-2074, 5518, -4465)), 3, 1, 18, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0039 : BasePool := (.leaf ⟨((-6645, -3240, 180),
    (-1080, 2595, 6840), (-3060, 6120, -2805)), 0, 0, 6, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0040 : BasePool := (.node gPool3p41_pool41Part0038
    gPool3p41_pool41Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0041 : BasePool := (.leaf ⟨((-2095, -5930,
    3890), (-5570, -1135, -4730), (4390, -4270, -4145)), 3, 0, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0042 : BasePool := (.leaf ⟨((5713, 4466,
    1450), (-4466, 4463, 3850), (1450, -3850, 6145)), 3, 4, 6, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0043 : BasePool := (.node gPool3p41_pool41Part0041
    gPool3p41_pool41Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0044 : BasePool := (.node gPool3p41_pool41Part0040
    gPool3p41_pool41Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0045 : BasePool := (.node gPool3p41_pool41Part0037
    gPool3p41_pool41Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0046 : BasePool := (.leaf ⟨((-2609, 362, 6910), (-6890,
    545,
    -2630), (-638, -7366, 145)), 3, 4, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0047 : BasePool := (.leaf ⟨((765,
    6120, -4080), (7320, -1035, -180), (-720, -4020, -6165)), 0, 0, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0048 : BasePool := (.node gPool3p41_pool41Part0046
    gPool3p41_pool41Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0049 : BasePool := (.leaf ⟨((5423, -2686, 4250), (4930,
    1615, -5270), (986, 6698, 2975)), 1, 1, 0, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0050 : BasePool := (.leaf ⟨((-3695,
    3430, 5410), (4930, -2465, 4930), (4090, 6070, -1055)), 1, 0, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0051 : BasePool := (.node gPool3p41_pool41Part0049
    gPool3p41_pool41Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0052 : BasePool := (.node gPool3p41_pool41Part0048
    gPool3p41_pool41Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0053 : BasePool := (.leaf ⟨((-2465, -4046, 5678), (4930,
    3247, 4454), (-4930, 5270, 1615)), 2, 6, 0, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0054 : BasePool := (.leaf ⟨((4275, -5700, 1980), (-5916,
    -4437, 0), (1188, -1584, -7125)), 0, 4, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0055 : BasePool := (.node gPool3p41_pool41Part0053
    gPool3p41_pool41Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0056 : BasePool := (.leaf ⟨((405, -3540, -6480), (4236,
    5427, -2700), (6048, -3564, 2325)), 0, 4, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0057 : BasePool := (.leaf ⟨((-2465, 4046, -5678), (-4930,
    3247, 4454), (4930, 5270, 1615)), 3, 6, 0, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0058 : BasePool := (.node gPool3p41_pool41Part0056
    gPool3p41_pool41Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0059 : BasePool := (.node gPool3p41_pool41Part0055
    gPool3p41_pool41Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0060 : BasePool := (.node gPool3p41_pool41Part0052
    gPool3p41_pool41Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0061 : BasePool := (.node gPool3p41_pool41Part0045
    gPool3p41_pool41Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0062 : BasePool := (.node gPool3p41_pool41Part0030
    gPool3p41_pool41Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0063 : BasePool := (.leaf ⟨((-3295, 6530, -1090), (3670,
    2815, 5770), (5510, 2030,
    -4495)), 1, 0, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0064 : BasePool := (.leaf ⟨((-2465, -3130, -6230),
    (-4930,
    5455, -790), (4930, 3890,
    -3905)), 3, 0, 18, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0065 : BasePool := (.node gPool3p41_pool41Part0063
    gPool3p41_pool41Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0066 : BasePool := (.leaf ⟨((3285, 1380, 6480), (132,
    -7245,
    1476), (6624, -540,
    -3243)), 0, 2, 8, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0067 : BasePool := (.leaf ⟨((-3075, -6480, -1800),
    (-5328,
    3555, -3696), (4104, -240,
    -6147)), 0, 3, 15, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0068 : BasePool := (.node gPool3p41_pool41Part0066
    gPool3p41_pool41Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0069 : BasePool := (.node gPool3p41_pool41Part0065
    gPool3p41_pool41Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0070 : BasePool := (.leaf ⟨((-4275, -5700, 1980), (-516,
    2763, 6840),
    (-6012, 3816, -1995)), 0, 4, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0071 : BasePool := (.leaf ⟨((5713, 4390, 1666), (-1450,
    4145, -5950),
    (-4466, 4270, 4063)), 1, 3, 4, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0072 : BasePool := (.node gPool3p41_pool41Part0070
    gPool3p41_pool41Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0073 : BasePool := (.leaf ⟨((4705, 5698, 286), (5390,
    -4561,
    2198),
    (1870, -1190, -7055)), 1, 6, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0074 : BasePool := (.leaf ⟨((5665, 4370, -1870), (-3214,
    5665, 3502), (3502,
    -1870, 6239)), 4, 3, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0075 : BasePool := (.node gPool3p41_pool41Part0073
    gPool3p41_pool41Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0076 : BasePool := (.node gPool3p41_pool41Part0072
    gPool3p41_pool41Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0077 : BasePool := (.node gPool3p41_pool41Part0069
    gPool3p41_pool41Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0078 : BasePool := (.leaf ⟨((-2465, -6070, -3430), (-986,
    3905, -6202), (6902, -1610, -2111)), 4, 3, 17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0079 : BasePool := (.leaf ⟨((5633, 4790, -106), (1910,
    -2095,
    6830), (4394, -5230, -2833)), 1, 2, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0080 : BasePool := (.node gPool3p41_pool41Part0078
    gPool3p41_pool41Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0081 : BasePool := (.leaf ⟨((4753, -2446, 5110), (-3746,
    3647, 5230), (-4250, -5950, 1105)), 3, 1, 15, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0082 : BasePool := (.leaf ⟨((-3745, 6370, 290), (4990,
    3137,
    -4466), (-3970, -2066, -5887)), 3, 6, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0083 : BasePool := (.node gPool3p41_pool41Part0081
    gPool3p41_pool41Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0084 : BasePool := (.node gPool3p41_pool41Part0080
    gPool3p41_pool41Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0085 : BasePool := (.leaf ⟨((145, -638, 7366),
    (3190, -6641, -638), (6670, 3190, 145)), 1, 5, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0086 : BasePool := (.leaf ⟨((1247, -754, -7250), (6554,
    -3103, 1450), (-3190, -6670, 145)), 2, 1, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0087 : BasePool := (.node gPool3p41_pool41Part0085
    gPool3p41_pool41Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0088 : BasePool := (.leaf ⟨((5423, -4930, -986),
    (-3190, -4495, 4930), (-3886, -3190, -5423)), 2, 2, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0089 : BasePool := (.leaf ⟨((-2465, 986, -6902),
    (6670, 2465, -2030), (2030, -6902, -1711)), 3, 5, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0090 : BasePool := (.node gPool3p41_pool41Part0088
    gPool3p41_pool41Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0091 : BasePool := (.node gPool3p41_pool41Part0087
    gPool3p41_pool41Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0092 : BasePool := (.node gPool3p41_pool41Part0084
    gPool3p41_pool41Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0093 : BasePool := (.node gPool3p41_pool41Part0077
    gPool3p41_pool41Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0094 : BasePool := (.leaf ⟨((-2465, -5626, -4118),
    (-4930,
    4495, -3190), (4930, 1682, -5249)), 3, 5, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0095 : BasePool := (.leaf ⟨((5423, -986, -4930), (2890,
    6545, 1870), (4114, -3298, 5185)), 3, 1, 0, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0096 : BasePool := (.node gPool3p41_pool41Part0094
    gPool3p41_pool41Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0097 : BasePool := (.leaf ⟨((-2975, -4250, 5270), (986,
    5423, 4930), (-6698, 2686, -1615)), 2, 1, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0098 : BasePool := (.leaf ⟨((1615, 1258, 7106), (6970,
    1615,
    -1870), (-1870, 7106, -833)), 2, 6, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0099 : BasePool := (.node gPool3p41_pool41Part0097
    gPool3p41_pool41Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0100 : BasePool := (.node gPool3p41_pool41Part0096
    gPool3p41_pool41Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0101 : BasePool := (.leaf ⟨((-2805, -3060, 6120), (180,
    -6645, -3240), (6840, -1080, 2595)), 0, 0, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0102 : BasePool := (.leaf ⟨((-4097, -4250, 4454), (-6154,
    2975, -2822), (-170, -5270, -5185)), 2, 2, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0103 : BasePool := (.node gPool3p41_pool41Part0101
    gPool3p41_pool41Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0104 : BasePool := (.leaf ⟨((-2465, 170, -6970), (-6902,
    -1105, 2414), (-986, 7310, 527)), 4, 2, 0, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0105 : BasePool := (.leaf ⟨((5355, -5040, -780), (4080,
    3555, 5040), (-3060, -4080, 5355)), 0, 0, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0106 : BasePool := (.node gPool3p41_pool41Part0104
    gPool3p41_pool41Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0107 : BasePool := (.node gPool3p41_pool41Part0103
    gPool3p41_pool41Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0108 : BasePool := (.node gPool3p41_pool41Part0100
    gPool3p41_pool41Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0109 : BasePool := (.leaf ⟨((405, 3060, 6720), (-4620,
    5355,
    -2160), (-5760, -4080, 2205)),
    0, 0, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0110 : BasePool := (.leaf ⟨((-6545, 3410, 470), (-2890,
    -4895, -4730), (-1870, -4370, 5665)), 4, 0,
    17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0111 : BasePool := (.node gPool3p41_pool41Part0109
    gPool3p41_pool41Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0112 : BasePool := (.leaf ⟨((1395, -1860, 7020), (-5700,
    4149, 2232), (-4500, -5832, -651)), 0,
    5, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0113 : BasePool := (.leaf ⟨((-1485, -7044, -1692),
    (-6180,
    2133, -3456), (3780, 720, -6315)), 0, 5,
    11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0114 : BasePool := (.node gPool3p41_pool41Part0112
    gPool3p41_pool41Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0115 : BasePool := (.node gPool3p41_pool41Part0111
    gPool3p41_pool41Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0116 : BasePool := (.leaf ⟨((-3505, 5930, 2690), (530,
    -2785, 6830), (6490, 3430, 895)),
    1, 0, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0117 : BasePool := (.leaf ⟨((-895, -1150, 7250), (-3850,
    -6145, -1450), (6250, -3950, 145)), 1, 0,
    12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0118 : BasePool := (.node gPool3p41_pool41Part0116
    gPool3p41_pool41Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0119 : BasePool := (.leaf ⟨((5185, -2330, -4730), (4930,
    4495, 3190), (1870, -5390, 4705)), 1, 0,
    18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0120 : BasePool := (.leaf ⟨((-2015, -3170, -6370),
    (-1430,
    -6305, 3590), (-6970, 2210, 1105)), 2, 0, 14,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0121 : BasePool := (.node gPool3p41_pool41Part0119
    gPool3p41_pool41Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0122 : BasePool := (.node gPool3p41_pool41Part0118
    gPool3p41_pool41Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0123 : BasePool := (.node gPool3p41_pool41Part0115
    gPool3p41_pool41Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0124 : BasePool := (.node gPool3p41_pool41Part0108
    gPool3p41_pool41Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0125 : BasePool := (.node gPool3p41_pool41Part0093
    gPool3p41_pool41Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0126 : BasePool := (.node gPool3p41_pool41Part0062
    gPool3p41_pool41Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0127 : BasePool := (.leaf ⟨((1265, 5830, 4370), (4030,
    -4255, 4510), (6070, 1610, -3905)), 3, 0, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0128 : BasePool := (.leaf ⟨((-145, 1450, 7250), (-3950,
    -6145,
    1150), (6250, -3850, 895)), 3, 0, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0129 : BasePool := (.node gPool3p41_pool41Part0127
    gPool3p41_pool41Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0130 : BasePool := (.leaf ⟨((6305, -3170, -2210), (1430,
    -2015, 6970), (-3590, -6370, -1105)), 4, 0, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0131 : BasePool := (.leaf ⟨((175, 6650, 3230), (-3230,
    2975,
    -5950), (-6650, -1270, 2975)), 4, 0, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0132 : BasePool := (.node gPool3p41_pool41Part0130
    gPool3p41_pool41Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0133 : BasePool := (.node gPool3p41_pool41Part0129
    gPool3p41_pool41Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0134 : BasePool := (.leaf ⟨((4495, 2030, 5510),
    (1370, 6385, -3470), (-5710, 3130, 3505)), 4, 0, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0135 : BasePool := (.leaf ⟨((-545, 4130, 6110), (2630,
    -5615, 4030), (6890, 2470, -1055)), 4, 0, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0136 : BasePool := (.node gPool3p41_pool41Part0134
    gPool3p41_pool41Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0137 : BasePool := (.leaf ⟨((-477, -936, -7320),
    (-2520, 6915, -720), (6936, 2448, -765)), 0, 1, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0138 : BasePool := (.leaf ⟨((6699, 2160, -2268), (0,
    5355, 5100), (3132, -4620, 4851)), 0, 2, 11, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0139 : BasePool := (.node gPool3p41_pool41Part0137
    gPool3p41_pool41Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0140 : BasePool := (.node gPool3p41_pool41Part0136
    gPool3p41_pool41Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0141 : BasePool := (.node gPool3p41_pool41Part0133
    gPool3p41_pool41Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0142 : BasePool := (.leaf ⟨((-2997,
    -3480, -5796), (4296, 3915, -4572), (5220, -5220, 435)), 0, 2, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0143 : BasePool := (.leaf ⟨((2805, -6120,
    -3060), (6840, 2421, 1428), (-180, -3372, 6579)), 0, 5, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0144 : BasePool := (.node gPool3p41_pool41Part0142
    gPool3p41_pool41Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0145 : BasePool := (.leaf ⟨((-765, 2448,
    -6936), (720, -6915, -2520), (-7320, -936, 477)), 0, 5, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0146 : BasePool := (.leaf ⟨((6645, 180, -3240),
    (2700, 3789, 5748), (1800, -6348, 3339)), 0, 6, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0147 : BasePool := (.node gPool3p41_pool41Part0145
    gPool3p41_pool41Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0148 : BasePool := (.node gPool3p41_pool41Part0144
    gPool3p41_pool41Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0149 : BasePool := (.leaf ⟨((6525, -2784,
    -2088), (-2400, -6813, 1584), (-2520, -720, -6915)), 0, 6, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0150 : BasePool := (.leaf ⟨((-3915, 4296,
    4572), (-3480, 2997, -5796), (-5220, -5220, 435)), 0, 6, 12, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0151 : BasePool := (.node gPool3p41_pool41Part0149
    gPool3p41_pool41Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0152 : BasePool := (.leaf ⟨((3285,
    -4356, -4992), (5220, 5133, -1044), (4080, -3060, 5355)), 0, 6, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0153 : BasePool := (.leaf ⟨((-1025,
    3850, -6230), (4270, 5425, 2650), (5950, -3230, -2975)), 1, 0, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0154 : BasePool := (.node gPool3p41_pool41Part0152
    gPool3p41_pool41Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0155 : BasePool := (.node gPool3p41_pool41Part0151
    gPool3p41_pool41Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0156 : BasePool := (.node gPool3p41_pool41Part0148
    gPool3p41_pool41Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0157 : BasePool := (.node gPool3p41_pool41Part0141
    gPool3p41_pool41Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0158 : BasePool := (.leaf ⟨((-1105, 2210, -6970), (3290,
    -6145, -2470), (-6530, -3470, -65)), 1, 0,
    12, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0159 : BasePool := (.leaf ⟨((1055, -7310, -370), (7190,
    1105, -1330), (1370, -170, 7265)), 3, 0, 3,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0160 : BasePool := (.node gPool3p41_pool41Part0158
    gPool3p41_pool41Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0161 : BasePool := (.leaf ⟨((7105, 1190, -1670), (290,
    -6545, -3430), (-2030, 3230, -6335)), 3, 0,
    3, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0162 : BasePool := (.leaf ⟨((-1055, -4090, 6070), (-5410,
    -3695, -3430), (4930, -4930, -2465)), 3, 0, 10,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0163 : BasePool := (.node gPool3p41_pool41Part0161
    gPool3p41_pool41Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0164 : BasePool := (.node gPool3p41_pool41Part0160
    gPool3p41_pool41Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0165 : BasePool := (.leaf ⟨((-1615, -5270, -4930),
    (-4930,
    4495, -3190), (5270, 2590,
    -4495)), 3, 0, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0166 : BasePool := (.leaf ⟨((-1855, -4010, -5930),
    (-6110,
    -2305, 3470), (-3730, 5770,
    -2735)), 4, 0, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0167 : BasePool := (.node gPool3p41_pool41Part0165
    gPool3p41_pool41Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0168 : BasePool := (.leaf ⟨((-651, 2232, -7020), (-5832,
    4149, 1860), (4500,
    5700, 1395)), 0, 1, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0169 : BasePool := (.leaf ⟨((-2997, -4296, -5220),
    (-3480,
    -3915, 5220), (-5796,
    4572, -435)), 0, 1, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0170 : BasePool := (.node gPool3p41_pool41Part0168
    gPool3p41_pool41Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0171 : BasePool := (.node gPool3p41_pool41Part0167
    gPool3p41_pool41Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0172 : BasePool := (.node gPool3p41_pool41Part0164
    gPool3p41_pool41Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0173 : BasePool := (.leaf ⟨((-867, 0, 7344), (-3456,
    -6525,
    -408), (6480, -3480, 765)), 0, 2, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0174 : BasePool := (.leaf ⟨((-2805, 6120, 3060), (-2088,
    -3915, 5916),
    (6516, 1380, 3213)), 0, 2, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0175 : BasePool := (.node gPool3p41_pool41Part0173
    gPool3p41_pool41Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0176 : BasePool := (.leaf ⟨((-2781, -3960, 5592), (-6840,
    1245,
    -2520), (408, -6120, -4131)), 0, 2, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0177 : BasePool := (.leaf ⟨((-2547, -2700, -6396),
    (-6804,
    2325,
    1728), (1380, 6480, -3285)), 0, 2, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0178 : BasePool := (.node gPool3p41_pool41Part0176
    gPool3p41_pool41Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0179 : BasePool := (.node gPool3p41_pool41Part0175
    gPool3p41_pool41Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0180 : BasePool := (.leaf ⟨((6165, -1836, -3648),
    (180, -6477, 3564), (-4080, -3060, -5355)), 0, 5, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0181 : BasePool := (.leaf ⟨((-1995, -2520, -6660),
    (-2520, -6219, 3108), (-6660, 3108, 819)), 0, 5, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0182 : BasePool := (.node gPool3p41_pool41Part0180
    gPool3p41_pool41Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0183 : BasePool := (.leaf ⟨((6165, -2988, -2784),
    (180, 5235, -5220), (4080, 4284, 4437)), 0, 5, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0184 : BasePool := (.leaf ⟨((-405, -1584, -7212), (-5760,
    4587, -684), (4620, 5580, -1485)), 0, 5, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0185 : BasePool := (.node gPool3p41_pool41Part0183
    gPool3p41_pool41Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0186 : BasePool := (.node gPool3p41_pool41Part0182
    gPool3p41_pool41Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0187 : BasePool := (.node gPool3p41_pool41Part0179
    gPool3p41_pool41Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0188 : BasePool := (.node gPool3p41_pool41Part0172
    gPool3p41_pool41Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0189 : BasePool := (.node gPool3p41_pool41Part0157
    gPool3p41_pool41Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0190 : BasePool := (.leaf ⟨((-5355, -3564, 3648), (3060,
    -6477, -1836), (4080, 180, 6165)), 0, 5, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0191 : BasePool := (.leaf ⟨((-6915, 2448, 936), (-720,
    765,
    -7320), (-2520, -6936, -477)), 0, 6, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0192 : BasePool := (.node gPool3p41_pool41Part0190
    gPool3p41_pool41Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0193 : BasePool := (.leaf ⟨((6385, -3470, -1370), (-3130,
    -3505, -5710), (2030, 5510, -4495)), 1, 0, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0194 : BasePool := (.leaf ⟨((175, 3230, -6650), (-6650,
    2975, 1270), (3230, 5950, 2975)), 3, 0, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0195 : BasePool := (.node gPool3p41_pool41Part0193
    gPool3p41_pool41Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0196 : BasePool := (.node gPool3p41_pool41Part0192
    gPool3p41_pool41Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0197 : BasePool := (.leaf ⟨((2975, -6650, -1270), (3230,
    175, 6650), (-5950, -3230, 2975)), 3, 0, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0198 : BasePool := (.leaf ⟨((-6579, 1428, 3060), (3372,
    2421, 6120), (180, 6840, -2805)), 0, 1, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0199 : BasePool := (.node gPool3p41_pool41Part0197
    gPool3p41_pool41Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0200 : BasePool := (.leaf ⟨((-981, -1008, -7260), (-4608,
    5781, -180), (5700, 4500, -1395)), 0, 1, 13, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0201 : BasePool := (.leaf ⟨((6915, 720, -2520), (1584,
    -6813, 2400), (-2088, -2784, -6525)), 0, 1, 15, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0202 : BasePool := (.node gPool3p41_pool41Part0200
    gPool3p41_pool41Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0203 : BasePool := (.node gPool3p41_pool41Part0199
    gPool3p41_pool41Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0204 : BasePool := (.node gPool3p41_pool41Part0196
    gPool3p41_pool41Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0205 : BasePool := (.leaf ⟨((-405, 6720, 3060), (-7152,
    405,
    -1836), (-1836, -3060, 6477)), 0, 2,
    1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0206 : BasePool := (.leaf ⟨((-765, -3480, 6480), (408,
    -6525, -3456), (7344, 0, 867)), 0, 2, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0207 : BasePool := (.node gPool3p41_pool41Part0205
    gPool3p41_pool41Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0208 : BasePool := (.leaf ⟨((-7245, 396, 1428), (1260,
    5397,
    4896), (-780, 5040, -5355)), 0, 5, 4, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0209 : BasePool := (.leaf ⟨((5355, -5040, 780), (0,
    -1131,
    -7308), (5100, 5292, -819)), 0, 5, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0210 : BasePool := (.node gPool3p41_pool41Part0208
    gPool3p41_pool41Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0211 : BasePool := (.node gPool3p41_pool41Part0207
    gPool3p41_pool41Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0212 : BasePool := (.leaf ⟨((-5215, 4130, 3230), (1646,
    5615, -4522), (-4978, -2470, -4879)), 1, 2, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0213 : BasePool := (.leaf ⟨((-5903, 3250, 3046), (-50,
    -5105, 5350), (4454, 4250, 4097)), 1, 2, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0214 : BasePool := (.node gPool3p41_pool41Part0212
    gPool3p41_pool41Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0215 : BasePool := (.leaf ⟨((-1055, 2470, -6890), (-7306,
    65, 1142), (442, 6970, 2431)), 1, 2, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0216 : BasePool := (.leaf ⟨((-4975, 4730, 2750), (-2134,
    1745, -6862), (-5038, -5410, 191)), 1, 2, 6, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0217 : BasePool := (.node gPool3p41_pool41Part0215
    gPool3p41_pool41Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0218 : BasePool := (.node gPool3p41_pool41Part0214
    gPool3p41_pool41Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0219 : BasePool := (.node gPool3p41_pool41Part0211
    gPool3p41_pool41Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0220 : BasePool := (.node gPool3p41_pool41Part0204
    gPool3p41_pool41Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0221 : BasePool := (.leaf ⟨((5345, 2030, -4690), (4046,
    2465, 5678), (3122, -6670, 671)), 1,
    2, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0222 : BasePool := (.leaf ⟨((527, 7310, 986), (-1150,
    -895,
    7250), (7286, -670, 1073)), 1, 2, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0223 : BasePool := (.node gPool3p41_pool41Part0221
    gPool3p41_pool41Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0224 : BasePool := (.leaf ⟨((-3505, 530, -6490), (1406,
    -7135, -1342), (-6358, -1870, 3281)), 1, 2, 13,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0225 : BasePool := (.leaf ⟨((1601, 5930, 4118), (-1882,
    4415, -5626), (-6970, 170, 2465)), 1, 2, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0226 : BasePool := (.node gPool3p41_pool41Part0224
    gPool3p41_pool41Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0227 : BasePool := (.node gPool3p41_pool41Part0223
    gPool3p41_pool41Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0228 : BasePool := (.leaf ⟨((-2639, 6670, 1798), (-5198,
    -3185, 4186), (4550, 230, 5825)), 1, 2,
    15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0229 : BasePool := (.leaf ⟨((5729, -3430, -3178), (4522,
    2785, 5146), (-1190, -5930, 4255)), 1, 2, 17,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0230 : BasePool := (.node gPool3p41_pool41Part0228
    gPool3p41_pool41Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0231 : BasePool := (.leaf ⟨((-1055, 5410, 4930), (7310,
    527,
    986), (370, 5014, -5423)), 1, 5, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0232 : BasePool := (.leaf ⟨((1745, -418, -7174), (1490,
    -7201, 782), (-7030, -1630, -1615)), 1, 5, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0233 : BasePool := (.node gPool3p41_pool41Part0231
    gPool3p41_pool41Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0234 : BasePool := (.node gPool3p41_pool41Part0230
    gPool3p41_pool41Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0235 : BasePool := (.node gPool3p41_pool41Part0227
    gPool3p41_pool41Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0236 : BasePool := (.leaf ⟨((2785, 2686, -6302), (-6830,
    1615, -2330), (530, 6698, 3089)),
    1, 5, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0237 : BasePool := (.leaf ⟨((1055, -442, -7306), (-6890,
    2431, -1142), (2470, 6970, -65)), 1, 5, 3,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0238 : BasePool := (.node gPool3p41_pool41Part0236
    gPool3p41_pool41Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0239 : BasePool := (.leaf ⟨((-4465, -1798, -5614),
    (-4970,
    -2639, 4798), (-3170, 6670, 385)), 1, 5,
    6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0240 : BasePool := (.leaf ⟨((2785, 814, 6802), (530,
    7295,
    -1090), (-6830, 898, 2689)), 1, 5, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0241 : BasePool := (.node gPool3p41_pool41Part0239
    gPool3p41_pool41Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0242 : BasePool := (.node gPool3p41_pool41Part0238
    gPool3p41_pool41Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0243 : BasePool := (.leaf ⟨((4895, -1450, -5350), (-5350,
    -3103, -4054), (-1450, 6554, -3103)), 1,
    5, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0244 : BasePool := (.leaf ⟨((-3505, 3470, 5510), (2690,
    -4927, 4814), (5930, 4286, 1073)), 1, 5, 8,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0245 : BasePool := (.node gPool3p41_pool41Part0243
    gPool3p41_pool41Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0246 : BasePool := (.leaf ⟨((65, -6694, -3142), (6970,
    1105,
    -2210), (2470, -2942, 6319)), 1, 5, 10,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0247 : BasePool := (.leaf ⟨((-3505, -6082, -2326), (5710,
    -1601, -4418), (3130, -3890, 5455)), 1, 5, 10,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0248 : BasePool := (.node gPool3p41_pool41Part0246
    gPool3p41_pool41Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0249 : BasePool := (.node gPool3p41_pool41Part0245
    gPool3p41_pool41Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0250 : BasePool := (.node gPool3p41_pool41Part0242
    gPool3p41_pool41Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0251 : BasePool := (.node gPool3p41_pool41Part0235
    gPool3p41_pool41Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0252 : BasePool := (.node gPool3p41_pool41Part0220
    gPool3p41_pool41Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0253 : BasePool := (.node gPool3p41_pool41Part0189
    gPool3p41_pool41Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0254 : BasePool := (.node gPool3p41_pool41Part0126
    gPool3p41_pool41Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0255 : BasePool := (.leaf ⟨((1615, -782, 7174),
    (-4930, 5249, 1682), (-5270, -5150, 625)), 1, 5, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0256 : BasePool := (.leaf ⟨((6545, 2570, -2290), (1190,
    2927, 6686), (3230, -6286, 2177)), 1, 5, 17, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0257 : BasePool := (.node gPool3p41_pool41Part0255
    gPool3p41_pool41Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0258 : BasePool := (.leaf ⟨((2465, 6386, 2798), (-4930,
    3695, -4090), (-4930, -502, 5489)), 1, 5, 18, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0259 : BasePool := (.leaf ⟨((3695, -4090, -4930), (5990,
    4223,
    986), (2270, -4486, 5423)), 1, 6, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0260 : BasePool := (.node gPool3p41_pool41Part0258
    gPool3p41_pool41Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0261 : BasePool := (.node gPool3p41_pool41Part0257
    gPool3p41_pool41Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0262 : BasePool := (.leaf ⟨((785, -406, -7342), (2870,
    6815, -70), (6770, -2842, 881)), 1, 6, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0263 : BasePool := (.leaf ⟨((5825, 2546, -3778), (2270,
    3695,
    5990), (3950, -5878, 2129)), 1, 6, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0264 : BasePool := (.node gPool3p41_pool41Part0262
    gPool3p41_pool41Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0265 : BasePool := (.leaf ⟨((1855, -5930, -4010), (-2650,
    -4417, 5306), (-6650, 106, -3233)), 1, 6, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0266 : BasePool := (.leaf ⟨((895, 6250, 3850), (-5270,
    3247,
    -4046), (-5110, -2254, 4847)), 1, 6, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0267 : BasePool := (.node gPool3p41_pool41Part0265
    gPool3p41_pool41Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0268 : BasePool := (.node gPool3p41_pool41Part0264
    gPool3p41_pool41Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0269 : BasePool := (.node gPool3p41_pool41Part0261
    gPool3p41_pool41Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0270 : BasePool := (.leaf ⟨((-4255, 2606,
    -5458), (5630, 4145, -2410), (2210, -5542, -4369)), 1, 6, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0271 : BasePool := (.leaf ⟨((625, 1126, 7282),
    (-4730, 5665, -470), (-5650, -4618, 1199)), 1, 6, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0272 : BasePool := (.node gPool3p41_pool41Part0270
    gPool3p41_pool41Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0273 : BasePool := (.leaf ⟨((545, 2030,
    -7090), (-6110, -3857, -1574), (-4130, 5974, 1393)), 1, 6, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0274 : BasePool := (.leaf ⟨((1105, 1330,
    -7190), (-5950, -4063, -1666), (-4250, 6034, 463)), 1, 6, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0275 : BasePool := (.node gPool3p41_pool41Part0273
    gPool3p41_pool41Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0276 : BasePool := (.node gPool3p41_pool41Part0272
    gPool3p41_pool41Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0277 : BasePool := (.leaf ⟨((-1105, -6550, -3250), (-170,
    -3263, 6634), (-7310, 1066, 337)), 1, 6, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0278 : BasePool := (.leaf ⟨((-97, 7154, 1870), (6754,
    847,
    -2890), (-3010, 1670, -6545)), 2, 1, 1, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0279 : BasePool := (.node gPool3p41_pool41Part0277
    gPool3p41_pool41Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0280 : BasePool := (.leaf ⟨((-2095, -6610, -2570),
    (-7058,
    1681, 1430), (-694, 2858, -6785)), 2, 1, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0281 : BasePool := (.leaf ⟨((3647, 3746, 5230), (2446,
    4753,
    -5110), (-5950, 4250, 1105)), 2, 1, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0282 : BasePool := (.node gPool3p41_pool41Part0280
    gPool3p41_pool41Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0283 : BasePool := (.node gPool3p41_pool41Part0279
    gPool3p41_pool41Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0284 : BasePool := (.node gPool3p41_pool41Part0276
    gPool3p41_pool41Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0285 : BasePool := (.node gPool3p41_pool41Part0269
    gPool3p41_pool41Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0286 : BasePool := (.leaf ⟨((335, 6230, 3970), (-4262,
    3409,
    -4990), (-6034, -2062, 3745)),
    2, 1, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0287 : BasePool := (.leaf ⟨((961, -6602, -3190), (5270,
    -1615, 4930), (-5098, -2914, 4495)), 2, 1,
    7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0288 : BasePool := (.node gPool3p41_pool41Part0286
    gPool3p41_pool41Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0289 : BasePool := (.leaf ⟨((-3295, 4790, 4570), (-4262,
    -5441, 2630), (5066, -1462, 5185)), 2, 1,
    10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0290 : BasePool := (.leaf ⟨((-3631, 2042, -6110), (6070,
    -1265, -4030), (-2158, -6994, -1055)), 2, 1,
    10, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0291 : BasePool := (.node gPool3p41_pool41Part0289
    gPool3p41_pool41Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0292 : BasePool := (.node gPool3p41_pool41Part0288
    gPool3p41_pool41Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0293 : BasePool := (.leaf ⟨((2017, -1094, -7030), (-6694,
    -2767, -1490), (-2410, 6770,
    -1745)), 2, 1, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0294 : BasePool := (.leaf ⟨((-3775, 5150, 3730), (-562,
    -4591, 5770), (6334, 2662, 2735)),
    2, 1, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0295 : BasePool := (.node gPool3p41_pool41Part0293
    gPool3p41_pool41Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0296 : BasePool := (.leaf ⟨((-2849, -1982, 6530), (290,
    -7105, -2030), (6818, -526, 2815)),
    2, 1, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0297 : BasePool := (.leaf ⟨((4367, -5794, -1430), (4706,
    4433, -3590), (3670, 1210, 6305)), 2, 1,
    15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0298 : BasePool := (.node gPool3p41_pool41Part0296
    gPool3p41_pool41Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0299 : BasePool := (.node gPool3p41_pool41Part0295
    gPool3p41_pool41Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0300 : BasePool := (.node gPool3p41_pool41Part0292
    gPool3p41_pool41Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0301 : BasePool := (.leaf ⟨((2305, -4010, -5770), (6442,
    3631, 50), (2806, -5042,
    4625)), 2, 1, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0302 : BasePool := (.leaf ⟨((4417, 2650, 5306), (5930,
    -1855, -4010), (-106, 6650,
    -3233)), 2, 2, 6, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0303 : BasePool := (.node gPool3p41_pool41Part0301
    gPool3p41_pool41Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0304 : BasePool := (.leaf ⟨((-1073, 670, 7286), (-7250,
    895,
    -1150), (-986, -7310,
    527)), 2, 2, 7, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0305 : BasePool := (.leaf ⟨((-5887, 3290, 3034), (-1450,
    -6145, 3850), (4234, 2470, 5537)),
    2, 2, 7, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0306 : BasePool := (.node gPool3p41_pool41Part0304
    gPool3p41_pool41Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0307 : BasePool := (.node gPool3p41_pool41Part0303
    gPool3p41_pool41Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0308 : BasePool := (.leaf ⟨((-5489, 4090, 2798), (502,
    -3695, 6386), (4930, 4930,
    2465)), 2, 2, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0309 : BasePool := (.leaf ⟨((-6721, 1910, 2422), (-1078,
    -6895, 2446), (2890, 1870, 6545)),
    2, 2, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0310 : BasePool := (.node gPool3p41_pool41Part0308
    gPool3p41_pool41Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0311 : BasePool := (.leaf ⟨((5249, -3190, -4118), (-4618,
    -145, -5774), (2410, 6670,
    -2095)), 2, 2, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0312 : BasePool := (.leaf ⟨((-1679, -3950, -6022),
    (-5378,
    -3425, 3746), (-4790, 5230,
    -2095)), 2, 2, 16, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0313 : BasePool := (.node gPool3p41_pool41Part0311
    gPool3p41_pool41Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0314 : BasePool := (.node gPool3p41_pool41Part0310
    gPool3p41_pool41Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0315 : BasePool := (.node gPool3p41_pool41Part0307
    gPool3p41_pool41Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0316 : BasePool := (.node gPool3p41_pool41Part0300
    gPool3p41_pool41Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0317 : BasePool := (.node gPool3p41_pool41Part0285
    gPool3p41_pool41Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0318 : BasePool := (.leaf ⟨((4705, -5390, -1870),
    (1870, -833, 7106), (-5390, -4994, 833)), 2, 5, 1, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0319 : BasePool := (.leaf ⟨((-2255, 1870, -6790), (-4990,
    4607, 2926), (4970, 5474, -143)), 2, 5, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0320 : BasePool := (.node gPool3p41_pool41Part0318
    gPool3p41_pool41Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0321 : BasePool := (.leaf ⟨((895, -5270, -5110), (-6250,
    -3247, 2254), (-3850, 4046, -4847)), 2, 5, 2, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0322 : BasePool := (.leaf ⟨((-6385, -1954, 3178), (2030,
    -7105, -290), (3130, 622, 6671)), 2, 5, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0323 : BasePool := (.node gPool3p41_pool41Part0321
    gPool3p41_pool41Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0324 : BasePool := (.node gPool3p41_pool41Part0320
    gPool3p41_pool41Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0325 : BasePool := (.leaf ⟨((2465, 986, -6902),
    (-6070, 3905, -1610), (3430, 6202, 2111)), 2, 5, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0326 : BasePool := (.leaf ⟨((-2305, -5770, -4010),
    (6970, -1343, -2074), (890, -4426, 5857)), 2, 5, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0327 : BasePool := (.node gPool3p41_pool41Part0325
    gPool3p41_pool41Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0328 : BasePool := (.leaf ⟨((1855, -4406,
    5642), (4570, 5215, 2570), (-5510, 2842, 4031)), 2, 5, 16, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0329 : BasePool := (.leaf ⟨((145, 2290, -7030),
    (-7250, 1423, 314), (1450, 6886, 2273)), 2, 5, 16, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0330 : BasePool := (.node gPool3p41_pool41Part0328
    gPool3p41_pool41Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0331 : BasePool := (.node gPool3p41_pool41Part0327
    gPool3p41_pool41Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0332 : BasePool := (.node gPool3p41_pool41Part0324
    gPool3p41_pool41Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0333 : BasePool := (.leaf ⟨((2465, 6242, 3106), (-4930,
    -769, 5458), (4930, -3890, 3905)), 2, 5, 18, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0334 : BasePool := (.leaf ⟨((1055, -2470, -6890), (2470,
    6673, -2014), (6890, -2014, 1777)), 2, 6, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0335 : BasePool := (.node gPool3p41_pool41Part0333
    gPool3p41_pool41Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0336 : BasePool := (.leaf ⟨((-2575, 2114, -6602), (-5230,
    -5215, 370), (-4550, 4798, 3311)), 2, 6, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0337 : BasePool := (.leaf ⟨((2785, 5782, 3674), (-5930,
    49,
    4418), (3430, -4610, 4655)), 2, 6, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0338 : BasePool := (.node gPool3p41_pool41Part0336
    gPool3p41_pool41Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0339 : BasePool := (.node gPool3p41_pool41Part0335
    gPool3p41_pool41Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0340 : BasePool := (.leaf ⟨((3905, 1610, 6070), (-790,
    7217,
    -1406), (-6230, 94, 3983)), 2, 6, 11, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0341 : BasePool := (.leaf ⟨((-4945, 1442, -5306), (4690,
    4831, -3058), (2870, -5410, -4145)), 2, 6, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0342 : BasePool := (.node gPool3p41_pool41Part0340
    gPool3p41_pool41Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0343 : BasePool := (.leaf ⟨((-545, -2410, 6970), (5878,
    4079, 1870), (-4454, 5678, 1615)), 3, 1, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0344 : BasePool := (.leaf ⟨((1247, 6946, 2210), (754,
    -2353,
    6970), (7250, -950, -1105)), 3, 1, 1, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0345 : BasePool := (.node gPool3p41_pool41Part0343
    gPool3p41_pool41Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0346 : BasePool := (.node gPool3p41_pool41Part0342
    gPool3p41_pool41Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0347 : BasePool := (.node gPool3p41_pool41Part0339
    gPool3p41_pool41Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0348 : BasePool := (.node gPool3p41_pool41Part0332
    gPool3p41_pool41Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0349 : BasePool := (.leaf ⟨((335, -2270, -7030), (-562,
    7009, -2290), (7366, 638, 145)), 3,
    1, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0350 : BasePool := (.leaf ⟨((-1423, -314, 7250), (6886,
    2273, 1450), (-2290, 7030, -145)), 3, 1, 6,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0351 : BasePool := (.node gPool3p41_pool41Part0349
    gPool3p41_pool41Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0352 : BasePool := (.leaf ⟨((4655, -5510, -1630), (2842,
    4031, -5510), (4994, 2842, 4655)), 3, 1, 6,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0353 : BasePool := (.leaf ⟨((-3793, -2774, -5710), (6326,
    -2207, -3130), (-530, -6490, 3505)), 3, 1, 10,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0354 : BasePool := (.node gPool3p41_pool41Part0352
    gPool3p41_pool41Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0355 : BasePool := (.node gPool3p41_pool41Part0351
    gPool3p41_pool41Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0356 : BasePool := (.leaf ⟨((-3103, 5146, 4310), (6554,
    1297, 3170), (1450, 5150, -5105)),
    3, 1, 10, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0357 : BasePool := (.leaf ⟨((7009, 362, -2330), (1850,
    -5375, 4730), (-1462, -5066, -5185)), 3, 1,
    11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0358 : BasePool := (.node gPool3p41_pool41Part0356
    gPool3p41_pool41Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0359 : BasePool := (.leaf ⟨((785, -2870, 6770), (7162,
    1841,
    -50), (-1666, 6562, 2975)), 3, 1,
    12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0360 : BasePool := (.leaf ⟨((-4961, -898, 5410), (4930,
    2465, 4930), (-2402, 6914, -1055)), 3, 1, 12,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0361 : BasePool := (.node gPool3p41_pool41Part0359
    gPool3p41_pool41Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0362 : BasePool := (.node gPool3p41_pool41Part0358
    gPool3p41_pool41Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0363 : BasePool := (.node gPool3p41_pool41Part0355
    gPool3p41_pool41Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0364 : BasePool := (.leaf ⟨((5249, -4118, -3190), (-4730,
    -5665, -470), (-2182,
    2374, -6655)), 3, 1, 12, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0365 : BasePool := (.leaf ⟨((7105, 290, -2030), (-622,
    -6671, -3130), (-1954, 3178,
    -6385)), 3, 1, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0366 : BasePool := (.node gPool3p41_pool41Part0364
    gPool3p41_pool41Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0367 : BasePool := (.leaf ⟨((-6161, 2, 4090), (4030,
    1265,
    6070), (-698, 7286,
    -1055)), 3, 1, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0368 : BasePool := (.leaf ⟨((3409, 4262, 4990), (-6230,
    335,
    3970), (2062, -6034, 3745)),
    3, 1, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0369 : BasePool := (.node gPool3p41_pool41Part0367
    gPool3p41_pool41Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0370 : BasePool := (.node gPool3p41_pool41Part0366
    gPool3p41_pool41Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0371 : BasePool := (.leaf ⟨((2513, 3634, 5930), (-6766,
    2737, 1190), (-1610,
    -5830, 4255)), 3, 1, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0372 : BasePool := (.leaf ⟨((5185, 2330, -4730), (1462,
    -7009, -1850), (-5066, 362,
    -5375)), 3, 1, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0373 : BasePool := (.node gPool3p41_pool41Part0371
    gPool3p41_pool41Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0374 : BasePool := (.leaf ⟨((4097, 3046, -5350), (4454,
    -5903, 50), (-4250, -3250,
    -5105)), 3, 1, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0375 : BasePool := (.leaf ⟨((545, -362, -7366), (-6890,
    2609, -638), (2630, 6910, -145)),
    3, 5, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0376 : BasePool := (.node gPool3p41_pool41Part0374
    gPool3p41_pool41Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0377 : BasePool := (.node gPool3p41_pool41Part0373
    gPool3p41_pool41Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0378 : BasePool := (.node gPool3p41_pool41Part0370
    gPool3p41_pool41Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0379 : BasePool := (.node gPool3p41_pool41Part0363
    gPool3p41_pool41Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0380 : BasePool := (.node gPool3p41_pool41Part0348
    gPool3p41_pool41Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0381 : BasePool := (.node gPool3p41_pool41Part0317
    gPool3p41_pool41Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0382 : BasePool := (.leaf ⟨((1055, -2402, 6914),
    (5410, 4961, 898), (-4930, 4930, 2465)), 3, 5, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0383 : BasePool := (.leaf ⟨((3905, -6230, -790), (-6070,
    -3983, 1406), (-1610, -94, -7217)), 3, 5, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0384 : BasePool := (.node gPool3p41_pool41Part0382
    gPool3p41_pool41Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0385 : BasePool := (.leaf ⟨((-2975, -6154, -2822),
    (-1270, 3535, -6370), (6650, -2078, -2479)), 3, 5, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0386 : BasePool := (.leaf ⟨((5345, -2030, -4690),
    (-4130, -5713, -2234), (-3010, 4234, -5263)), 3, 5, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0387 : BasePool := (.node gPool3p41_pool41Part0385
    gPool3p41_pool41Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0388 : BasePool := (.node gPool3p41_pool41Part0384
    gPool3p41_pool41Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0389 : BasePool := (.leaf ⟨((-175,
    3382, -6574), (6650, -2801, -1618), (-3230, -5950, -2975)), 3, 5, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0390 : BasePool := (.leaf ⟨((-4945,
    -518, 5474), (5110, -3151, 4318), (2030, 6670, 2465)), 3, 6, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0391 : BasePool := (.node gPool3p41_pool41Part0389
    gPool3p41_pool41Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0392 : BasePool := (.leaf ⟨((3695,
    4930, -4090), (-2270, 5423, 4486), (5990, -986, 4223)), 3, 6, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0393 : BasePool := (.leaf ⟨((-2095, -5930,
    3890), (170, -4097, -6154), (7090, -1654, 1297)), 3, 6, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0394 : BasePool := (.node gPool3p41_pool41Part0392
    gPool3p41_pool41Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0395 : BasePool := (.node gPool3p41_pool41Part0391
    gPool3p41_pool41Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0396 : BasePool := (.node gPool3p41_pool41Part0388
    gPool3p41_pool41Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0397 : BasePool := (.leaf ⟨((-895, -926, -7282), (670,
    7295,
    -1010), (7310, -782, -799)), 3, 6, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0398 : BasePool := (.leaf ⟨((-145,
    -638, -7366), (-6910, -2609, 362), (-2630, 6890, -545)), 3, 6, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0399 : BasePool := (.node gPool3p41_pool41Part0397
    gPool3p41_pool41Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0400 : BasePool := (.leaf ⟨((3425, 22, 6554), (6550,
    -271,
    -3422), (230, 7390, -145)), 3, 6, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0401 : BasePool := (.leaf ⟨((-7055,
    -1930, 1090), (170, -4097, -6154), (2210, -5846, 3953)), 3, 6, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0402 : BasePool := (.node gPool3p41_pool41Part0400
    gPool3p41_pool41Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0403 : BasePool := (.node gPool3p41_pool41Part0399
    gPool3p41_pool41Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0404 : BasePool := (.leaf ⟨((-3647, -2446, -5950), (3746,
    4753, -4250), (5230, -5110, -1105)), 4, 1, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0405 : BasePool := (.leaf ⟨((-2015, 1430, -6970), (6998,
    -911, -2210), (-1286, -7198, -1105)), 4, 1, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0406 : BasePool := (.node gPool3p41_pool41Part0404
    gPool3p41_pool41Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0407 : BasePool := (.leaf ⟨((-6815, 2030, 2030), (-1778,
    1121, -7090), (-2254, -7022, -545)), 4, 1, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0408 : BasePool := (.leaf ⟨((-4769, -142, -5650), (5570,
    1135, -4730), (958, -7306, -625)), 4, 1, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0409 : BasePool := (.node gPool3p41_pool41Part0407
    gPool3p41_pool41Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0410 : BasePool := (.node gPool3p41_pool41Part0406
    gPool3p41_pool41Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0411 : BasePool := (.node gPool3p41_pool41Part0403
    gPool3p41_pool41Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0412 : BasePool := (.node gPool3p41_pool41Part0396
    gPool3p41_pool41Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0413 : BasePool := (.leaf ⟨((-3535, 6370, 1270), (-2078,
    -2479, 6650), (6154, 2822, 2975)),
    4, 1, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0414 : BasePool := (.leaf ⟨((3745, -4990, -3970), (2062,
    -3409, 6230), (-6034, -4262, -335)), 4, 1,
    8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0415 : BasePool := (.node gPool3p41_pool41Part0413
    gPool3p41_pool41Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0416 : BasePool := (.leaf ⟨((1135, 5930, -4270), (-442,
    4369, 5950), (7294, -658, 1025)), 4, 1, 8,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0417 : BasePool := (.leaf ⟨((4927, 4286, 3470), (-4814,
    1073, 5510), (2690, -5930, 3505)), 4, 1, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0418 : BasePool := (.node gPool3p41_pool41Part0416
    gPool3p41_pool41Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0419 : BasePool := (.node gPool3p41_pool41Part0415
    gPool3p41_pool41Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0420 : BasePool := (.leaf ⟨((2527, 2486, -6490), (5786,
    3073, 3430), (3850, -6250, -895)), 4, 1, 8,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0421 : BasePool := (.leaf ⟨((1073, -4286, -5930), (4814,
    4927, -2690), (5510, -3470, 3505)), 4, 1, 13, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0422 : BasePool := (.node gPool3p41_pool41Part0420
    gPool3p41_pool41Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0423 : BasePool := (.leaf ⟨((-2927, 4814, 4790), (5714,
    -1073, 4570), (3670, 5510, -3295)), 4, 1, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0424 : BasePool := (.leaf ⟨((-527, 2414, -6970), (6914,
    -2273, -1310), (-2570, -6610, -2095)), 4, 1, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0425 : BasePool := (.node gPool3p41_pool41Part0423
    gPool3p41_pool41Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0426 : BasePool := (.node gPool3p41_pool41Part0422
    gPool3p41_pool41Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0427 : BasePool := (.node gPool3p41_pool41Part0419
    gPool3p41_pool41Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0428 : BasePool := (.leaf ⟨((3409, 4262, -4990), (-6230,
    335, -3970), (-2062, 6034, 3745)),
    4, 1, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0429 : BasePool := (.leaf ⟨((-4097, 4454, 4250), (-3046,
    -5903, 3250), (5350, 50, 5105)), 4, 1,
    16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0430 : BasePool := (.node gPool3p41_pool41Part0428
    gPool3p41_pool41Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0431 : BasePool := (.leaf ⟨((1105, -5110, -5230), (4522,
    -3679, 4550), (-5746, -3878, 2575)), 4,
    1, 17, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0432 : BasePool := (.leaf ⟨((-271, -4730, -5678), (-2822,
    -5185, 4454), (-6830, 2330, -1615)), 4, 2,
    1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0433 : BasePool := (.node gPool3p41_pool41Part0431
    gPool3p41_pool41Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0434 : BasePool := (.node gPool3p41_pool41Part0430
    gPool3p41_pool41Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0435 : BasePool := (.leaf ⟨((4063, -5950, -1666), (1330,
    -1105, 7190), (-6034, -4250,
    463)), 4, 2, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0436 : BasePool := (.leaf ⟨((2975, -5270, -4250), (-406,
    4495, -5858), (6758, 2590, 1519)),
    4, 2, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0437 : BasePool := (.node gPool3p41_pool41Part0435
    gPool3p41_pool41Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0438 : BasePool := (.leaf ⟨((-1265, -4030, -6070), (6994,
    1055, -2158), (2042, -6110,
    3631)), 4, 2, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0439 : BasePool := (.leaf ⟨((-5887, 1450, 4234), (2870,
    -4145, 5410), (3434, 5950, 2737)),
    4, 2, 13, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0440 : BasePool := (.node gPool3p41_pool41Part0438
    gPool3p41_pool41Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0441 : BasePool := (.node gPool3p41_pool41Part0437
    gPool3p41_pool41Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0442 : BasePool := (.node gPool3p41_pool41Part0434
    gPool3p41_pool41Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0443 : BasePool := (.node gPool3p41_pool41Part0427
    gPool3p41_pool41Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0444 : BasePool := (.node gPool3p41_pool41Part0412
    gPool3p41_pool41Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0445 : BasePool := (.leaf ⟨((-5215, 370, 5230), (-686,
    7265, -1198), (-5198, -1330, -5089)), 4, 2, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0446 : BasePool := (.leaf ⟨((-6337, 1150, 3634), (1150,
    -6145, 3950), (3634, 3950, 5087)), 4, 2, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0447 : BasePool := (.node gPool3p41_pool41Part0445
    gPool3p41_pool41Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0448 : BasePool := (.leaf ⟨((-527, 4310, -5986), (6970,
    2255, 1010), (2414, -5570, -4223)), 4, 2, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0449 : BasePool := (.leaf ⟨((6001, -3730, -2182), (-782,
    2735,
    -6826), (4250, 5770, 1825)), 4, 2, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0450 : BasePool := (.node gPool3p41_pool41Part0448
    gPool3p41_pool41Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0451 : BasePool := (.node gPool3p41_pool41Part0447
    gPool3p41_pool41Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0452 : BasePool := (.leaf ⟨((785, 7162, 1666),
    (-2870, 1841, -6562), (-6770, 50, 2975)), 4, 5, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0453 : BasePool := (.leaf ⟨((-2095, 694, -7058), (2570,
    -6785, -1430), (-6610, -2858, 1681)), 4, 5, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0454 : BasePool := (.node gPool3p41_pool41Part0452
    gPool3p41_pool41Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0455 : BasePool := (.leaf ⟨((-1265, 6866, 2438),
    (-4370, 1265, -5830), (-5830, -2438, 3841)), 4, 5, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0456 : BasePool := (.leaf ⟨((-1055, -5626, 4682),
    (1370, 4495, 5710), (-7190, 1682, 401)), 4, 5, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0457 : BasePool := (.node gPool3p41_pool41Part0455
    gPool3p41_pool41Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0458 : BasePool := (.node gPool3p41_pool41Part0454
    gPool3p41_pool41Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0459 : BasePool := (.node gPool3p41_pool41Part0451
    gPool3p41_pool41Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0460 : BasePool := (.leaf ⟨((-7105, 1954, 622), (-2030,
    -6385, -3130), (-290, -3178, 6671)), 4, 5, 13, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0461 : BasePool := (.leaf ⟨((-145, -2630, 6910), (-1450,
    -6767, -2606), (7250, -1406, -383)), 4, 5, 15, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0462 : BasePool := (.node gPool3p41_pool41Part0460
    gPool3p41_pool41Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0463 : BasePool := (.leaf ⟨((-7265, -1198, 686), (1330,
    -5089, 5198), (-370, 5230, 5215)), 4, 5, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0464 : BasePool := (.leaf ⟨((-2975, -4558, 5006), (-5950,
    4369, 442), (-3230, -3850, -5425)), 4, 5, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0465 : BasePool := (.node gPool3p41_pool41Part0463
    gPool3p41_pool41Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0466 : BasePool := (.node gPool3p41_pool41Part0462
    gPool3p41_pool41Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0467 : BasePool := (.leaf ⟨((-2815, -2294, 6442), (3670,
    -6385, -670), (5770, 2942, 3569)), 4, 6, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0468 : BasePool := (.leaf ⟨((7265, 502, -1286), (170,
    6511,
    3502), (1370, -3470, 6385)), 4, 6, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0469 : BasePool := (.node gPool3p41_pool41Part0467
    gPool3p41_pool41Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0470 : BasePool := (.leaf ⟨((-7105, 622, 1954), (-290,
    6671,
    -3178), (-2030, -3130, -6385)), 4, 6, 10, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0471 : BasePool := (.leaf ⟨((1055, -698, -7286), (4090,
    6161, 2), (6070, -4030, 1265)), 4, 6, 14, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0472 : BasePool := (.node gPool3p41_pool41Part0470
    gPool3p41_pool41Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0473 : BasePool := (.node gPool3p41_pool41Part0469
    gPool3p41_pool41Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0474 : BasePool := (.node gPool3p41_pool41Part0466
    gPool3p41_pool41Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0475 : BasePool := (.node gPool3p41_pool41Part0459
    gPool3p41_pool41Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0476 : BasePool := (.leaf ⟨((7055, 286, -2198), (1870,
    -4705, 5390), (-1190, -5698, -4561)),
    4, 6, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0477 : BasePool := (.leaf ⟨((-145, -6670, 3190), (-7366,
    -145, -638), (638, -3190, -6641)), 2, 2,
    5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0478 : BasePool := (.node gPool3p41_pool41Part0476
    gPool3p41_pool41Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0479 : BasePool := (.leaf ⟨((4495, -1682, -5626), (3190,
    -5249, 4118), (-4930, -4930, -2465)), 2,
    5, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0480 : BasePool := (.leaf ⟨((5887, 1450, -4234), (290,
    -7105, -2030), (-4466, 1450, -5713)), 2, 2, 11,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0481 : BasePool := (.node gPool3p41_pool41Part0479
    gPool3p41_pool41Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0482 : BasePool := (.node gPool3p41_pool41Part0478
    gPool3p41_pool41Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0483 : BasePool := (.leaf ⟨((1105, -4250, 5950), (170,
    -6001, -4318), (7310, 782, -799)), 1,
    5, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0484 : BasePool := (.leaf ⟨((5423, -4930, -986), (-4114,
    -5185, 3298), (-2890, -1870, -6545)), 2, 2,
    0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0485 : BasePool := (.node gPool3p41_pool41Part0483
    gPool3p41_pool41Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0486 : BasePool := (.leaf ⟨((-1105, 950, 7250), (5950,
    -4145, 1450), (4250, 6050, -145)), 1, 0,
    17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0487 : BasePool := (.leaf ⟨((-785, 5630, 4730), (2870,
    -4145, 5410), (6770, 2410, -1745)), 4, 0, 13,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0488 : BasePool := (.node gPool3p41_pool41Part0486
    gPool3p41_pool41Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0489 : BasePool := (.node gPool3p41_pool41Part0485
    gPool3p41_pool41Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0490 : BasePool := (.node gPool3p41_pool41Part0482
    gPool3p41_pool41Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0491 : BasePool := (.leaf ⟨((-6785, 1430, 2570), (-2270,
    -6655, -2290), (1870,
    -2890, 6545)), 4, 0, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0492 : BasePool := (.leaf ⟨((-4725, 5484, 1512), (5100,
    3213, 4284), (2520, 3780,
    -5835)), 0, 5, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0493 : BasePool := (.node gPool3p41_pool41Part0491
    gPool3p41_pool41Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0494 : BasePool := (.leaf ⟨((3075, 1800, 6480), (-1800,
    -6645, 2700), (6480,
    -2700, -2325)), 0, 0, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0495 : BasePool := (.leaf ⟨((7295, -1210, -70), (-1010,
    -6305, 3730), (-670,
    -3670, -6385)), 1, 0, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0496 : BasePool := (.node gPool3p41_pool41Part0494
    gPool3p41_pool41Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0497 : BasePool := (.node gPool3p41_pool41Part0493
    gPool3p41_pool41Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0498 : BasePool := (.leaf ⟨((-545, -4130, 6110), (-2630,
    -5615,
    -4030), (6890, -2470, -1055)), 2, 0, 13, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0499 : BasePool := (.leaf ⟨((-625, -5650, -4730), (-5270,
    -2975,
    4250), (-5150, 3730, -3775)), 2, 0, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0500 : BasePool := (.node gPool3p41_pool41Part0498
    gPool3p41_pool41Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0501 : BasePool := (.leaf ⟨((-145, -7250, -1450), (6250,
    -895, 3850), (-3950, -1150, 6145)), 3, 0, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0502 : BasePool := (.leaf ⟨((-6655, 3190, -470), (-590,
    -145,
    7370), (3170, 6670, 385)), 4, 0, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0503 : BasePool := (.node gPool3p41_pool41Part0501
    gPool3p41_pool41Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0504 : BasePool := (.node gPool3p41_pool41Part0500
    gPool3p41_pool41Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0505 : BasePool := (.node gPool3p41_pool41Part0497
    gPool3p41_pool41Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0506 : BasePool := (.node gPool3p41_pool41Part0490
    gPool3p41_pool41Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0507 : BasePool := (.node gPool3p41_pool41Part0475
    gPool3p41_pool41Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0508 : BasePool := (.node gPool3p41_pool41Part0444
    gPool3p41_pool41Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0509 : BasePool := (.node gPool3p41_pool41Part0381
    gPool3p41_pool41Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p41_pool41Part0510 : BasePool := (.node gPool3p41_pool41Part0254
    gPool3p41_pool41Part0509)

/-- Generated certificate root. -/
noncomputable def pool41 : BasePool := gPool3p41_pool41Part0510

theorem pool41_ok : poolValid 17 29 dirs17 dirs29 pool41 = true := by
  decide +kernel

end Sun273568.Quad.Geo3
