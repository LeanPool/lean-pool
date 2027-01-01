/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable3

/-! # Quad Geo Pool3p44 -/

@[expose] public section

namespace Sun273568.Quad.Geo3
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool44` for the quad geo pool3p44 case. -/
noncomputable abbrev gPool3p44_pool44_part_0000 : BasePool := (.leaf ⟨((-1055, -4930, -5410), (370,
    5423, -5014), (7310, -986, -527)), 4, 6, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0001 : BasePool := (.leaf ⟨((-175, -1406, 7258), (3230,
    -6545,
    -1190), (6650, 3142, 769)), 4, 6, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0002 : BasePool := (.node gPool3p44_pool44_part_0000
    gPool3p44_pool44_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0003 : BasePool := (.leaf ⟨((2465, 170, 6970), (6670,
    2095,
    -2410), (-2030, 7090, 545)), 2, 0, 5, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0004 : BasePool := (.leaf ⟨((-1055, -4930, -5410),
    (-6070,
    -2465,
    3430), (-4090, 4930, -3695)), 4, 0, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0005 : BasePool := (.node gPool3p44_pool44_part_0003
    gPool3p44_pool44_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0006 : BasePool := (.node gPool3p44_pool44_part_0002
    gPool3p44_pool44_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0007 : BasePool := (.leaf ⟨((-1245, 6120, -3960),
    (7272, 765, -1104), (-504, -4080, -6147)), 0, 2, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0008 : BasePool := (.leaf ⟨((3285, -1728, -6396), (6480,
    2325, 2700), (1380, -6804, 2547)), 0, 6, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0009 : BasePool := (.node gPool3p44_pool44_part_0007
    gPool3p44_pool44_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0010 : BasePool := (.leaf ⟨((-5455, 4418, 2326), (3890,
    1601, 6082), (3130, 5710, -3505)), 2, 6, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0011 : BasePool := (.leaf ⟨((1055, -6110, -4030), (2158,
    -3631,
    6070), (-6994, -2042, 1265)), 3, 1, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0012 : BasePool := (.node gPool3p44_pool44_part_0010
    gPool3p44_pool44_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0013 : BasePool := (.node gPool3p44_pool44_part_0009
    gPool3p44_pool44_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0014 : BasePool := (.node gPool3p44_pool44_part_0006
    gPool3p44_pool44_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0015 : BasePool := (.leaf ⟨((-2737, -5950,
    3434), (-6766, 2975, -238), (-1190, -3230, -6545)), 1, 2, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0016 : BasePool := (.leaf ⟨((-5185, -170,
    -5270), (4454, -4097, -4250), (-2822, -6154, 2975)), 4, 4, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0017 : BasePool := (.node gPool3p44_pool44_part_0015
    gPool3p44_pool44_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0018 : BasePool := (.leaf ⟨((-6305,
    -3590, -1430), (-2210, 1105, 6970), (-3170, 6370, -2015)), 1, 0, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0019 : BasePool := (.leaf ⟨((1105, 1330,
    7190), (170, 7265, -1370), (-7310, 370, 1055)), 2, 0, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0020 : BasePool := (.node gPool3p44_pool44_part_0018
    gPool3p44_pool44_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0021 : BasePool := (.node gPool3p44_pool44_part_0017
    gPool3p44_pool44_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0022 : BasePool := (.leaf ⟨((-4655, 5510, -1630), (2290,
    -145, -7030), (-5270, -4930, -1615)), 4, 0, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0023 : BasePool := (.leaf ⟨((4465, -1930, 5570), (-3170,
    5105, 4310), (-4970, -4990, 2255)), 4, 0, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0024 : BasePool := (.node gPool3p44_pool44_part_0022
    gPool3p44_pool44_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0025 : BasePool := (.leaf ⟨((1485, 5580, -4620), (684,
    4587,
    5760), (7212, -1584, 405)), 0, 1, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0026 : BasePool := (.leaf ⟨((6435, 3480, -1080), (3432,
    -6525, -576), (-1224, 0, -7293)), 0, 3, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0027 : BasePool := (.node gPool3p44_pool44_part_0025
    gPool3p44_pool44_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0028 : BasePool := (.node gPool3p44_pool44_part_0024
    gPool3p44_pool44_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0029 : BasePool := (.node gPool3p44_pool44_part_0021
    gPool3p44_pool44_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0030 : BasePool := (.node gPool3p44_pool44_part_0014
    gPool3p44_pool44_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0031 : BasePool := (.leaf ⟨((4063, 5950, -1666), (-4270,
    4145, 4390), (4466, -1450, 5713)),
    2, 2, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0032 : BasePool := (.leaf ⟨((4591, 5770, -562), (-2662,
    2735, 6334), (5150, -3730, 3775)), 2, 2,
    16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0033 : BasePool := (.node gPool3p44_pool44_part_0031
    gPool3p44_pool44_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0034 : BasePool := (.leaf ⟨((-5825, -4550, 230), (-1798,
    2639, 6670), (-4186, 5198, -3185)), 2,
    4, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0035 : BasePool := (.leaf ⟨((6385, 3470, -1370), (-3502,
    6511, 170), (1286, 502, 7265)), 3, 4, 16,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0036 : BasePool := (.node gPool3p44_pool44_part_0034
    gPool3p44_pool44_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0037 : BasePool := (.node gPool3p44_pool44_part_0033
    gPool3p44_pool44_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0038 : BasePool := (.leaf ⟨((1105, 2414, -6902), (-6530,
    -2815, -2030), (-3290, 6398,
    1711)), 3, 6, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0039 : BasePool := (.leaf ⟨((-5489, -4090, 2798), (-502,
    -3695, -6386), (4930, -4930,
    2465)), 4, 2, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0040 : BasePool := (.node gPool3p44_pool44_part_0038
    gPool3p44_pool44_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0041 : BasePool := (.leaf ⟨((-5551, 1270, -4718), (3718,
    -3535, -5326), (-3170,
    -6370, 2015)), 4, 2, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0042 : BasePool := (.leaf ⟨((5713, 4234, 2030), (-4466,
    5887, 290), (-1450, -1450,
    7105)), 2, 1, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0043 : BasePool := (.node gPool3p44_pool44_part_0041
    gPool3p44_pool44_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0044 : BasePool := (.node gPool3p44_pool44_part_0040
    gPool3p44_pool44_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0045 : BasePool := (.node gPool3p44_pool44_part_0037
    gPool3p44_pool44_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0046 : BasePool := (.leaf ⟨((-4097, 6154, 170), (4250,
    2975,
    -5270), (-4454, -2822, -5185)), 2, 1, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0047 : BasePool := (.leaf ⟨((-1105, 2210, 6970), (3590,
    6305,
    -1430), (-6370, 3170, -2015)), 2, 0, 8, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0048 : BasePool := (.node gPool3p44_pool44_part_0046
    gPool3p44_pool44_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0049 : BasePool := (.leaf ⟨((-7295, 1090, 530), (1190,
    7055,
    1870), (-230, 1930, -7135)), 2, 0, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0050 : BasePool := (.leaf ⟨((6463, 1534, -3250), (2834,
    1937, 6550),
    (2210, -6970, 1105)), 2, 1, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0051 : BasePool := (.node gPool3p44_pool44_part_0049
    gPool3p44_pool44_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0052 : BasePool := (.node gPool3p44_pool44_part_0048
    gPool3p44_pool44_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0053 : BasePool := (.leaf ⟨((-4145, 4390, -4270), (-6118,
    -3199, 2650), (-274, 5018, 5425)), 2, 1, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0054 : BasePool := (.leaf ⟨((-1969, 6158, -3590), (-6530,
    -65,
    3470), (2858, 4094, 5455)), 2, 1, 16, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0055 : BasePool := (.node gPool3p44_pool44_part_0053
    gPool3p44_pool44_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0056 : BasePool := (.leaf ⟨((5521, 4570, -1822), (-2822,
    5185,
    4454), (4030, -2630, 5615)), 2, 2, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0057 : BasePool := (.leaf ⟨((6385, 3338, 1666), (-70,
    3409,
    -6562),
    (-3730, 5650, 2975)), 3, 6, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0058 : BasePool := (.node gPool3p44_pool44_part_0056
    gPool3p44_pool44_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0059 : BasePool := (.node gPool3p44_pool44_part_0055
    gPool3p44_pool44_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0060 : BasePool := (.node gPool3p44_pool44_part_0052
    gPool3p44_pool44_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0061 : BasePool := (.node gPool3p44_pool44_part_0045
    gPool3p44_pool44_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0062 : BasePool := (.node gPool3p44_pool44_part_0030
    gPool3p44_pool44_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0063 : BasePool := (.leaf ⟨((-6287,
    3890, -166), (3470, 5455, -3590), (-1766, -3130, -6463)), 4, 2, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0064 : BasePool := (.leaf ⟨((-7327,
    -170, 986), (-986, 2465, -6902), (-170, -6970, -2465)), 3, 3, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0065 : BasePool := (.node gPool3p44_pool44_part_0063
    gPool3p44_pool44_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0066 : BasePool := (.leaf ⟨((1745,
    7030, -1490), (-3970, -335, -6230), (-5990, 2270, 3695)), 4, 0, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0067 : BasePool := (.leaf ⟨((-7055,
    1190, 1870), (2074, 1343, 6970), (782, 7174, -1615)), 3, 4, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0068 : BasePool := (.node gPool3p44_pool44_part_0066
    gPool3p44_pool44_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0069 : BasePool := (.node gPool3p44_pool44_part_0065
    gPool3p44_pool44_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0070 : BasePool := (.leaf ⟨((1343, 6970, 2074), (7174,
    -1615, 782), (1190, 1870, -7055)), 4, 2, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0071 : BasePool := (.leaf ⟨((2015,
    -6370, -3170), (-3038, 2209, -6370), (6434, 3038, -2015)), 2, 4, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0072 : BasePool := (.node gPool3p44_pool44_part_0070
    gPool3p44_pool44_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0073 : BasePool := (.leaf ⟨((-1919, -7058, -1090), (3470,
    65, -6530), (6242, -2206, 3295)), 2, 4, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0074 : BasePool := (.leaf ⟨((-3551, 3782, -5270), (-5270,
    -5185, -170), (-3782, 3674, 5185)), 3, 1, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0075 : BasePool := (.node gPool3p44_pool44_part_0073
    gPool3p44_pool44_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0076 : BasePool := (.node gPool3p44_pool44_part_0072
    gPool3p44_pool44_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0077 : BasePool := (.node gPool3p44_pool44_part_0069
    gPool3p44_pool44_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0078 : BasePool := (.leaf ⟨((-5423, -4930, -986), (2270,
    -3695, 5990), (-4486, 4090, 4223)), 3, 3,
    7, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0079 : BasePool := (.leaf ⟨((5423, -614, -4990), (-986,
    -7327, -170), (-4930, 790, -5455)), 3, 4, 17,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0080 : BasePool := (.node gPool3p44_pool44_part_0078
    gPool3p44_pool44_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0081 : BasePool := (.leaf ⟨((7009, 2330, 362), (1462,
    -5185,
    5066), (1850, -4730, -5375)), 4, 2, 15,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0082 : BasePool := (.leaf ⟨((-5215, -3230, -4130),
    (-4978,
    4879, 2470), (1646, 4522, -5615)), 4, 4, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0083 : BasePool := (.node gPool3p44_pool44_part_0081
    gPool3p44_pool44_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0084 : BasePool := (.node gPool3p44_pool44_part_0080
    gPool3p44_pool44_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0085 : BasePool := (.leaf ⟨((-1825, 2350, -6770), (-5770,
    -4625, -50), (-4250, 5270, 2975)), 4, 0,
    7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0086 : BasePool := (.leaf ⟨((-4437, -5616, 1860), (0,
    -2325,
    -7020), (5916, -4212, 1395)), 0, 1, 17, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0087 : BasePool := (.node gPool3p44_pool44_part_0085
    gPool3p44_pool44_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0088 : BasePool := (.leaf ⟨((-1827, 1800, -6936), (6264,
    -3075, -2448), (-3480, -6480, -765)), 0, 2, 1,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0089 : BasePool := (.leaf ⟨((-3339, -5748, -3240),
    (-6348,
    3789, -180), (1800, 2700, -6645)), 0, 4, 10,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0090 : BasePool := (.node gPool3p44_pool44_part_0088
    gPool3p44_pool44_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0091 : BasePool := (.node gPool3p44_pool44_part_0087
    gPool3p44_pool44_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0092 : BasePool := (.node gPool3p44_pool44_part_0084
    gPool3p44_pool44_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0093 : BasePool := (.node gPool3p44_pool44_part_0077
    gPool3p44_pool44_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0094 : BasePool := (.leaf ⟨((3453, -3096, 5760), (-6120,
    765, 4080), (-2304,
    -6672, -2205)), 0, 1, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0095 : BasePool := (.leaf ⟨((-1899, 4080, 5868), (2400,
    -5355, 4500), (6732, 3060,
    51)), 0, 2, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0096 : BasePool := (.node gPool3p44_pool44_part_0094
    gPool3p44_pool44_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0097 : BasePool := (.leaf ⟨((2133, 720, -7044), (-3456,
    -6315, -1692), (-6180, 3780,
    -1485)), 0, 3, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0098 : BasePool := (.leaf ⟨((335, 6230, -3970), (-4262,
    3409, 4990), (6034, 2062, 3745)),
    1, 1, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0099 : BasePool := (.node gPool3p44_pool44_part_0097
    gPool3p44_pool44_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0100 : BasePool := (.node gPool3p44_pool44_part_0096
    gPool3p44_pool44_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0101 : BasePool := (.leaf ⟨((4223, 5714, -2050), (3214,
    -4223, -5150), (-5150,
    2050, -4895)), 1, 1, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0102 : BasePool := (.leaf ⟨((3185, 230, -6670), (-3818,
    -5999, -2030), (-5474, 4318,
    -2465)), 1, 1, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0103 : BasePool := (.node gPool3p44_pool44_part_0101
    gPool3p44_pool44_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0104 : BasePool := (.leaf ⟨((-5711, -4250, 2002), (-4102,
    2975, -5386), (2290,
    -5270, -4655)), 1, 2, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0105 : BasePool := (.leaf ⟨((-6049, 4250, 182), (-2282,
    -2975, -6374), (-3590,
    -5270, 3745)), 1, 3, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0106 : BasePool := (.node gPool3p44_pool44_part_0104
    gPool3p44_pool44_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0107 : BasePool := (.node gPool3p44_pool44_part_0103
    gPool3p44_pool44_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0108 : BasePool := (.node gPool3p44_pool44_part_0100
    gPool3p44_pool44_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0109 : BasePool := (.leaf ⟨((-4159, 6110, -238), (-2338,
    -1855, -6766), (-5650, -3730, 2975)), 1, 3, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0110 : BasePool := (.leaf ⟨((-5249, -530, 5182), (-1682,
    7135,
    -974), (-4930, -1870, -5185)), 1, 3, 5, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0111 : BasePool := (.node gPool3p44_pool44_part_0109
    gPool3p44_pool44_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0112 : BasePool := (.leaf ⟨((1745, -7030, 1490), (-7174,
    -1615, 782), (-418, -1630, -7201)), 1, 3, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0113 : BasePool := (.leaf ⟨((-1247, 3190, -6554), (5770,
    4495,
    1090), (4454, -4930, -3247)), 1, 3, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0114 : BasePool := (.node gPool3p44_pool44_part_0112
    gPool3p44_pool44_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0115 : BasePool := (.node gPool3p44_pool44_part_0111
    gPool3p44_pool44_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0116 : BasePool := (.leaf ⟨((2513, -3634, 5930),
    (6766, 2737, -1190), (-1610, 5830, 4255)), 1, 4, 9, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0117 : BasePool := (.leaf ⟨((-3425, 6550, -230), (-6298,
    -3361, -1930), (-1814, -698, 7135)), 1, 4, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0118 : BasePool := (.node gPool3p44_pool44_part_0116
    gPool3p44_pool44_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0119 : BasePool := (.leaf ⟨((4913, -5434, 1010),
    (-5066, -3887, 3730), (-2210, -3170, -6305)), 1, 4, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0120 : BasePool := (.leaf ⟨((-2239, -2602, 6550),
    (7030, -335, 2270), (-502, 6914, 2575)), 2, 1, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0121 : BasePool := (.node gPool3p44_pool44_part_0119
    gPool3p44_pool44_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0122 : BasePool := (.node gPool3p44_pool44_part_0118
    gPool3p44_pool44_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0123 : BasePool := (.node gPool3p44_pool44_part_0115
    gPool3p44_pool44_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0124 : BasePool := (.node gPool3p44_pool44_part_0108
    gPool3p44_pool44_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0125 : BasePool := (.node gPool3p44_pool44_part_0093
    gPool3p44_pool44_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0126 : BasePool := (.node gPool3p44_pool44_part_0062
    gPool3p44_pool44_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0127 : BasePool := (.leaf ⟨((5551, 3718, 3170), (-1270,
    -3535, 6370), (4718, -5326, -2015)), 2, 1,
    16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0128 : BasePool := (.leaf ⟨((-6049, 3590, -2282), (-182,
    3745, 6374), (4250, 5270, -2975)), 2, 2, 11,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0129 : BasePool := (.node gPool3p44_pool44_part_0127
    gPool3p44_pool44_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0130 : BasePool := (.leaf ⟨((-1393, -7150, -1274), (6110,
    -1855, 3730), (-3926, -350, 6257)), 2, 2,
    15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0131 : BasePool := (.leaf ⟨((-4577, -2114, -5410),
    (-5614,
    3377, 3430), (1490, 6230, -3695)), 2, 4, 9,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0132 : BasePool := (.node gPool3p44_pool44_part_0130
    gPool3p44_pool44_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0133 : BasePool := (.node gPool3p44_pool44_part_0129
    gPool3p44_pool44_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0134 : BasePool := (.leaf ⟨((-3487, 2434, 6050), (5234,
    5137, 950), (-3890, 4730, -4145)),
    3, 1, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0135 : BasePool := (.leaf ⟨((-5185, 670, -5230), (-3298,
    5311, 3950), (4114, 5102, -3425)), 3, 1,
    17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0136 : BasePool := (.node gPool3p44_pool44_part_0134
    gPool3p44_pool44_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0137 : BasePool := (.leaf ⟨((5089, -1198, -5230), (-1330,
    -7265, 370), (-5198, 686, -5215)), 4,
    1, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0138 : BasePool := (.leaf ⟨((-7055, -1090, -1930), (782,
    4801, -5570), (2074, -5518, -4465)), 4, 1,
    17, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0139 : BasePool := (.node gPool3p44_pool44_part_0137
    gPool3p44_pool44_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0140 : BasePool := (.node gPool3p44_pool44_part_0136
    gPool3p44_pool44_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0141 : BasePool := (.node gPool3p44_pool44_part_0133
    gPool3p44_pool44_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0142 : BasePool := (.leaf ⟨((-401, 7190, 1682), (-4682,
    1055, -5626), (-5710,
    -1370, 4495)), 4, 2, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0143 : BasePool := (.leaf ⟨((2785, 530, 6830), (-814,
    -7295,
    898), (6802, -1090,
    -2689)), 4, 2, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0144 : BasePool := (.node gPool3p44_pool44_part_0142
    gPool3p44_pool44_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0145 : BasePool := (.leaf ⟨((5615, 4030, -2630), (4786,
    -4255, 3698), (502, -4510,
    -5839)), 4, 2, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0146 : BasePool := (.leaf ⟨((-7135, -230, 1930), (-1814,
    3425, -6298), (-698, -6550,
    -3361)), 4, 3, 7, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0147 : BasePool := (.node gPool3p44_pool44_part_0145
    gPool3p44_pool44_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0148 : BasePool := (.node gPool3p44_pool44_part_0144
    gPool3p44_pool44_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0149 : BasePool := (.leaf ⟨((-4625, -5770, 50), (5626,
    -4495, 1682),
    (-1282, 1090, 7201)), 4, 3, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0150 : BasePool := (.leaf ⟨((6239, 3970, -2), (-3298,
    5185,
    4114), (2210,
    -3470, 6145)), 4, 3, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0151 : BasePool := (.node gPool3p44_pool44_part_0149
    gPool3p44_pool44_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0152 : BasePool := (.leaf ⟨((-4321, -3422, 4930), (-2350,
    -4625, -5270),
    (5522, -4646, 1615)), 4, 4, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0153 : BasePool := (.leaf ⟨((-1073, 5714, -4570), (4814,
    -2927, -4790),
    (-5510, -3670, -3295)), 4, 4, 14, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0154 : BasePool := (.node gPool3p44_pool44_part_0152
    gPool3p44_pool44_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0155 : BasePool := (.node gPool3p44_pool44_part_0151
    gPool3p44_pool44_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0156 : BasePool := (.node gPool3p44_pool44_part_0148
    gPool3p44_pool44_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0157 : BasePool := (.node gPool3p44_pool44_part_0141
    gPool3p44_pool44_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0158 : BasePool := (.leaf ⟨((5423, 2686,
    -4250), (-4930, 1615, -5270), (-986, 6698, 2975)), 4, 4, 0, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0159 : BasePool := (.leaf ⟨((4275, 5700, -1980),
    (5916, -4437, 0), (-1188, -1584, -7125)), 0, 1, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0160 : BasePool := (.node gPool3p44_pool44_part_0158
    gPool3p44_pool44_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0161 : BasePool := (.leaf ⟨((6433, 2506, -2650),
    (-2806, 6833, -350), (2330, 1310, 6895)), 2, 4, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0162 : BasePool := (.leaf ⟨((5713, -4390, -1666), (1450,
    4145, -5950), (4466, 4270, 4063)), 4, 2, 1, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0163 : BasePool := (.node gPool3p44_pool44_part_0161
    gPool3p44_pool44_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0164 : BasePool := (.node gPool3p44_pool44_part_0160
    gPool3p44_pool44_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0165 : BasePool := (.leaf ⟨((4769, -2042,
    -5270), (5510, 145, 4930), (-1258, -7106, 1615)), 4, 4, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0166 : BasePool := (.leaf ⟨((6545, 1870, 2890),
    (3298, -5185, -4114), (986, 4930, -5423)), 4, 3, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0167 : BasePool := (.node gPool3p44_pool44_part_0165
    gPool3p44_pool44_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0168 : BasePool := (.leaf ⟨((-2609, -362,
    -6910), (6890, 545, -2630), (638, -7366, 145)), 2, 1, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0169 : BasePool := (.leaf ⟨((-3745, -6370, -290),
    (-4990, 3137, -4466), (3970, -2066, -5887)), 2, 6, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0170 : BasePool := (.node gPool3p44_pool44_part_0168
    gPool3p44_pool44_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0171 : BasePool := (.node gPool3p44_pool44_part_0167
    gPool3p44_pool44_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0172 : BasePool := (.node gPool3p44_pool44_part_0164
    gPool3p44_pool44_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0173 : BasePool := (.leaf ⟨((5633, -4790, 106), (-1910,
    -2095, 6830), (-4394, -5230, -2833)), 4, 3, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0174 : BasePool := (.leaf ⟨((-5537, -3850, -3034), (2470,
    -6145, 3290), (-4234, 1450, 5887)), 4, 3, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0175 : BasePool := (.node gPool3p44_pool44_part_0173
    gPool3p44_pool44_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0176 : BasePool := (.leaf ⟨((-1615, -5270, 4930), (4454,
    3247, 4930), (-5678, 4046, 2465)), 4, 1, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0177 : BasePool := (.leaf ⟨((-3905, -6070, -1610),
    (-4370,
    1265, 5830), (-4510, 4030, -4255)), 3, 0, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0178 : BasePool := (.node gPool3p44_pool44_part_0176
    gPool3p44_pool44_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0179 : BasePool := (.node gPool3p44_pool44_part_0175
    gPool3p44_pool44_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0180 : BasePool := (.leaf ⟨((-5455, -3470, -3590), (-170,
    -5185, 5270), (-4990, 3970, 3745)), 4, 0, 14,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0181 : BasePool := (.leaf ⟨((6511, -3298, -1190), (3502,
    6239, 1870), (170, -2210, 7055)), 3, 4, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0182 : BasePool := (.node gPool3p44_pool44_part_0180
    gPool3p44_pool44_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0183 : BasePool := (.leaf ⟨((7265, -1370, -170), (370,
    1055,
    7310), (-1330, -7190, 1105)), 4, 0, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0184 : BasePool := (.leaf ⟨((-7055, 1090, -1930), (-782,
    4801, 5570), (2074, 5518, -4465)), 2, 4, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0185 : BasePool := (.node gPool3p44_pool44_part_0183
    gPool3p44_pool44_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0186 : BasePool := (.node gPool3p44_pool44_part_0182
    gPool3p44_pool44_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0187 : BasePool := (.node gPool3p44_pool44_part_0179
    gPool3p44_pool44_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0188 : BasePool := (.node gPool3p44_pool44_part_0172
    gPool3p44_pool44_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0189 : BasePool := (.node gPool3p44_pool44_part_0157
    gPool3p44_pool44_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0190 : BasePool := (.leaf ⟨((3887, -3170, 5434), (3730,
    6305, 1010), (-5066,
    2210, 4913)), 4, 3, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0191 : BasePool := (.leaf ⟨((5713, -4466, -1450), (4466,
    4463, 3850), (-1450, -3850,
    6145)), 2, 1, 7, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0192 : BasePool := (.node gPool3p44_pool44_part_0190
    gPool3p44_pool44_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0193 : BasePool := (.leaf ⟨((1247, 6554, -3190), (754,
    3103,
    6670), (7250, -1450,
    -145)), 1, 4, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0194 : BasePool := (.leaf ⟨((4031, -2030, -5858), (-2842,
    -6815, 406), (-5510, 2030,
    -4495)), 4, 3, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0195 : BasePool := (.node gPool3p44_pool44_part_0193
    gPool3p44_pool44_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0196 : BasePool := (.node gPool3p44_pool44_part_0192
    gPool3p44_pool44_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0197 : BasePool := (.leaf ⟨((3281, 6358, -1870), (-6358,
    2431, -2890),
    (-1870, 2890, 6545)), 3, 1, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0198 : BasePool := (.leaf ⟨((-2465, 4318, -5474), (4930,
    5185, 1870), (4930,
    -3026, -4607)), 1, 6, 0, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0199 : BasePool := (.node gPool3p44_pool44_part_0197
    gPool3p44_pool44_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0200 : BasePool := (.leaf ⟨((-2465, -4318, 5474), (-4930,
    5185, 1870),
    (-4930, -3026, -4607)), 4, 6, 0, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0201 : BasePool := (.leaf ⟨((5423, 4250, -2686), (-986,
    -2975, -6698),
    (-4930, 5270, -1615)), 1, 2, 0, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0202 : BasePool := (.node gPool3p44_pool44_part_0200
    gPool3p44_pool44_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0203 : BasePool := (.node gPool3p44_pool44_part_0199
    gPool3p44_pool44_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0204 : BasePool := (.node gPool3p44_pool44_part_0196
    gPool3p44_pool44_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0205 : BasePool := (.leaf ⟨((-1105, 3250, 6550),
    (-4250, 5105, -3250), (-5950, -4250, 1105)), 4, 0, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0206 : BasePool := (.leaf ⟨((-1105, -3250, -6550),
    (4250, 5105, -3250), (5950, -4250, 1105)), 1, 0, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0207 : BasePool := (.node gPool3p44_pool44_part_0205
    gPool3p44_pool44_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0208 : BasePool := (.leaf ⟨((4895, -3410,
    -4370), (-2890, -6545, 1870), (-4730, 470, -5665)), 4, 0, 9, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0209 : BasePool := (.leaf ⟨((-1105, -6970,
    2210), (-6530, -65, -3470), (3290, -2470, -6145)), 1, 0, 15, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0210 : BasePool := (.node gPool3p44_pool44_part_0208
    gPool3p44_pool44_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0211 : BasePool := (.node gPool3p44_pool44_part_0207
    gPool3p44_pool44_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0212 : BasePool := (.leaf ⟨((-7295, -1090, 530), (-1190,
    7055, -1870), (-230, -1930, -7135)), 4, 0, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0213 : BasePool := (.leaf ⟨((1055, 6890, -2470), (6110,
    545,
    4130), (4030, -2630, -5615)), 1, 0, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0214 : BasePool := (.node gPool3p44_pool44_part_0212
    gPool3p44_pool44_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0215 : BasePool := (.leaf ⟨((6815, 2870, -70), (-2030,
    4945,
    5110), (2030, -4690, 5345)), 1, 0, 9, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0216 : BasePool := (.leaf ⟨((-895,
    7250, -1150), (6250, 145, -3950), (-3850, -1450, -6145)), 1, 0, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0217 : BasePool := (.node gPool3p44_pool44_part_0215
    gPool3p44_pool44_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0218 : BasePool := (.node gPool3p44_pool44_part_0214
    gPool3p44_pool44_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0219 : BasePool := (.node gPool3p44_pool44_part_0211
    gPool3p44_pool44_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0220 : BasePool := (.node gPool3p44_pool44_part_0204
    gPool3p44_pool44_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0221 : BasePool := (.leaf ⟨((6545, 1870, -2890), (2570,
    -6785, 1430), (-2290, -2270, -6655)), 3, 0,
    7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0222 : BasePool := (.leaf ⟨((-2465, 2030, -6670), (6970,
    545, -2410), (-170, -7090, -2095)), 4, 0, 18,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0223 : BasePool := (.node gPool3p44_pool44_part_0221
    gPool3p44_pool44_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0224 : BasePool := (.leaf ⟨((6147, 3960, -1104), (504,
    1245,
    7272), (4080, -6120, 765)), 0, 2, 7,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0225 : BasePool := (.leaf ⟨((-1395, 180, -7260), (6732,
    2805, -1224), (2724, -6840, -693)), 0, 2, 15, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0226 : BasePool := (.node gPool3p44_pool44_part_0224
    gPool3p44_pool44_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0227 : BasePool := (.node gPool3p44_pool44_part_0223
    gPool3p44_pool44_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0228 : BasePool := (.leaf ⟨((2095, -6670, 2410), (-170,
    2465, 6970), (-7090, -2030, 545)), 3, 0,
    16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0229 : BasePool := (.leaf ⟨((-3425, -6550, -230), (5230,
    -2575, -4550), (3950, -2270, 5825)), 3, 0, 16,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0230 : BasePool := (.node gPool3p44_pool44_part_0228
    gPool3p44_pool44_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0231 : BasePool := (.leaf ⟨((-3915, -5220, 3480), (-2844,
    5133, 4500), (-5592, 1044, -4725)), 0, 1,
    15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0232 : BasePool := (.leaf ⟨((-1245, 6840, -2520), (6984,
    387, -2400), (-2088, -2784, -6525)), 0, 1, 15,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0233 : BasePool := (.node gPool3p44_pool44_part_0231
    gPool3p44_pool44_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0234 : BasePool := (.node gPool3p44_pool44_part_0230
    gPool3p44_pool44_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0235 : BasePool := (.node gPool3p44_pool44_part_0227
    gPool3p44_pool44_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0236 : BasePool := (.leaf ⟨((405, -6480, 3540), (6048,
    2325,
    3564), (-4236, 2700,
    5427)), 0, 2, 11, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0237 : BasePool := (.leaf ⟨((-1539, -1080, -7152),
    (-6840,
    2595, 1080), (2352, 6840,
    -1539)), 0, 2, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0238 : BasePool := (.node gPool3p44_pool44_part_0236
    gPool3p44_pool44_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0239 : BasePool := (.leaf ⟨((-4053, -2160, -5796),
    (-4896,
    5355, 1428), (3780,
    4620, -4365)), 0, 3, 7, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0240 : BasePool := (.leaf ⟨((-6963, -180, 2484), (2484,
    -1035, 6888), (180, 7320,
    1035)), 0, 3, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0241 : BasePool := (.node gPool3p44_pool44_part_0239
    gPool3p44_pool44_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0242 : BasePool := (.node gPool3p44_pool44_part_0238
    gPool3p44_pool44_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0243 : BasePool := (.leaf ⟨((435, -180, -7380), (-1044,
    7317, -240),
    (7308, 1056, 405)), 0, 4, 13, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0244 : BasePool := (.leaf ⟨((-7395, 0, 0), (0, 5859,
    4512),
    (0, 4512, -5859)),
    0, 5, 17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0245 : BasePool := (.node gPool3p44_pool44_part_0243
    gPool3p44_pool44_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0246 : BasePool := (.leaf ⟨((2205, -2160, -6720), (2160,
    6909, -1512), (6720, -1512,
    2691)), 0, 6, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0247 : BasePool := (.leaf ⟨((-895, 3850, -6250), (-1150,
    6145, 3950), (7250, 1450, -145)),
    3, 0, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0248 : BasePool := (.node gPool3p44_pool44_part_0246
    gPool3p44_pool44_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0249 : BasePool := (.node gPool3p44_pool44_part_0245
    gPool3p44_pool44_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0250 : BasePool := (.node gPool3p44_pool44_part_0242
    gPool3p44_pool44_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0251 : BasePool := (.node gPool3p44_pool44_part_0235
    gPool3p44_pool44_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0252 : BasePool := (.node gPool3p44_pool44_part_0220
    gPool3p44_pool44_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0253 : BasePool := (.node gPool3p44_pool44_part_0189
    gPool3p44_pool44_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0254 : BasePool := (.node gPool3p44_pool44_part_0126
    gPool3p44_pool44_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0255 : BasePool := (.leaf ⟨((3915, -3480,
    -5220), (-4296, 2997, -5220), (4572, 5796, -435)), 0, 1, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0256 : BasePool := (.leaf ⟨((-6147, -1800,
    3696), (4104, -3075, 5328), (240, 6480, 3555)), 0, 3, 9, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0257 : BasePool := (.node gPool3p44_pool44_part_0255
    gPool3p44_pool44_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0258 : BasePool := (.leaf ⟨((-2997, 5796,
    -3480), (-5220, 435, 5220), (4296, 4572, 3915)), 0, 4, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0259 : BasePool := (.leaf ⟨((6699, 2268, -2160),
    (-3132, 4851, -4620), (0, 5100, 5355)), 0, 4, 16, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0260 : BasePool := (.node gPool3p44_pool44_part_0258
    gPool3p44_pool44_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0261 : BasePool := (.node gPool3p44_pool44_part_0257
    gPool3p44_pool44_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0262 : BasePool := (.leaf ⟨((-1995, 3816,
    6012), (-6840, -2763, -516), (1980, -5700, 4275)), 0, 6, 9, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0263 : BasePool := (.leaf ⟨((-405, 4236, -6048),
    (-3540, -5427, -3564), (-6480, 2700, 2325)), 0, 6, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0264 : BasePool := (.node gPool3p44_pool44_part_0262
    gPool3p44_pool44_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0265 : BasePool := (.leaf ⟨((3695, -4930,
    -4090), (6386, 2465, 2798), (-502, -4930, 5489)), 1, 2, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0266 : BasePool := (.leaf ⟨((-5839, -3970, 2198),
    (-2402, -335, -6986), (3850, -6230, -1025)), 1, 2, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0267 : BasePool := (.node gPool3p44_pool44_part_0265
    gPool3p44_pool44_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0268 : BasePool := (.node gPool3p44_pool44_part_0264
    gPool3p44_pool44_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0269 : BasePool := (.node gPool3p44_pool44_part_0261
    gPool3p44_pool44_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0270 : BasePool := (.leaf ⟨((-6833, -350, 2806), (1310,
    -6895, 2330), (2506, 2650, 6433)), 1, 2, 15, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0271 : BasePool := (.leaf ⟨((-671, 6670, -3122), (5678,
    2465, 4046), (4690, -2030, -5345)), 1, 3, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0272 : BasePool := (.node gPool3p44_pool44_part_0270
    gPool3p44_pool44_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0273 : BasePool := (.leaf ⟨((-895, -3430, -6490), (1946,
    -6415, 3122), (-7078, -1330, 1679)), 1, 3, 5, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0274 : BasePool := (.leaf ⟨((2465, -6670, 2030), (-4046,
    385, 6178), (-5678, -3170, -3521)), 1, 3, 17, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0275 : BasePool := (.node gPool3p44_pool44_part_0273
    gPool3p44_pool44_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0276 : BasePool := (.node gPool3p44_pool44_part_0272
    gPool3p44_pool44_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0277 : BasePool := (.leaf ⟨((4655, -2290, 5270), (2002,
    -5711, -4250), (5386, 4102, -2975)), 1, 4, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0278 : BasePool := (.leaf ⟨((-2465, -6230, 3130), (-6902,
    1711, -2030), (986, -3598, -6385)), 1, 4, 18, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0279 : BasePool := (.node gPool3p44_pool44_part_0277
    gPool3p44_pool44_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0280 : BasePool := (.leaf ⟨((1055, 7310, -370), (-5410,
    527,
    -5014), (-4930, 986, 5423)), 1, 5, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0281 : BasePool := (.leaf ⟨((385, -3434, 6538), (470,
    6545,
    3410), (-7370, 238, 559)), 1, 5, 3, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0282 : BasePool := (.node gPool3p44_pool44_part_0280
    gPool3p44_pool44_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0283 : BasePool := (.node gPool3p44_pool44_part_0279
    gPool3p44_pool44_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0284 : BasePool := (.node gPool3p44_pool44_part_0276
    gPool3p44_pool44_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0285 : BasePool := (.node gPool3p44_pool44_part_0269
    gPool3p44_pool44_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0286 : BasePool := (.leaf ⟨((2305, -3470, -6110), (-6670,
    -3103, -754), (-2210, 5746,
    -4097)), 1, 5, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0287 : BasePool := (.leaf ⟨((4415, -1882, -5626), (5930,
    1601, 4118), (170, -6970, 2465)),
    1, 5, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0288 : BasePool := (.node gPool3p44_pool44_part_0286
    gPool3p44_pool44_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0289 : BasePool := (.leaf ⟨((-3295, -370, -6610), (-1090,
    7313, 134), (6530, 1034, -3313)),
    1, 5, 15, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0290 : BasePool := (.leaf ⟨((3775, 6358, 106), (4250,
    -2431,
    -5542), (-4730, 2890, -4895)), 1, 6,
    3, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0291 : BasePool := (.node gPool3p44_pool44_part_0289
    gPool3p44_pool44_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0292 : BasePool := (.node gPool3p44_pool44_part_0288
    gPool3p44_pool44_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0293 : BasePool := (.leaf ⟨((895, -5270, 5110), (-6250,
    -3247, -2254), (3850, -4046,
    -4847)), 1, 6, 3, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0294 : BasePool := (.leaf ⟨((-1105, -6970, 2210), (-950,
    2353, 6946), (-7250, 754,
    -1247)), 1, 6, 6, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0295 : BasePool := (.node gPool3p44_pool44_part_0293
    gPool3p44_pool44_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0296 : BasePool := (.leaf ⟨((-4495, 3962, 4334), (5510,
    959,
    4838), (2030, 6170,
    -3535)), 1, 6, 6, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0297 : BasePool := (.leaf ⟨((545, -3934, -6238), (-4130,
    -5345, 3010), (-6110, 3262,
    -2591)), 1, 6, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0298 : BasePool := (.node gPool3p44_pool44_part_0296
    gPool3p44_pool44_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0299 : BasePool := (.node gPool3p44_pool44_part_0295
    gPool3p44_pool44_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0300 : BasePool := (.node gPool3p44_pool44_part_0292
    gPool3p44_pool44_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0301 : BasePool := (.leaf ⟨((1057, -7174, 1450), (-7126,
    -1343,
    -1450), (1670, -1190, -7105)), 3, 1, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0302 : BasePool := (.leaf ⟨((-559, 238, 7370), (3410,
    -6545,
    470),
    (6538, 3434, 385)), 3, 1, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0303 : BasePool := (.node gPool3p44_pool44_part_0301
    gPool3p44_pool44_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0304 : BasePool := (.leaf ⟨((5345, -1190, 4970), (1498,
    -6511, -3170),
    (4886, 3298, -4465)), 3, 1, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0305 : BasePool := (.leaf ⟨((769, -5458, 4930), (-3890,
    3905, 4930), (-6242,
    -3106, -2465)), 3, 1, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0306 : BasePool := (.node gPool3p44_pool44_part_0304
    gPool3p44_pool44_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0307 : BasePool := (.node gPool3p44_pool44_part_0303
    gPool3p44_pool44_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0308 : BasePool := (.leaf ⟨((5599, 4682, -1190), (3850,
    -5425,
    -3230), (-2918, 1826, -6545)), 3, 1, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0309 : BasePool := (.leaf ⟨((-2465, -6970, -170), (-4118,
    1601,
    -5930), (5626, -1882, -4415)), 3, 1, 5, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0310 : BasePool := (.node gPool3p44_pool44_part_0308
    gPool3p44_pool44_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0311 : BasePool := (.leaf ⟨((-4769, -142, 5650), (5570,
    1135, 4730), (-958, 7306, -625)), 3, 1, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0312 : BasePool := (.leaf ⟨((-895, 6490, -3430), (-7078,
    -1679,
    -1330), (-1946, 3122, 6415)), 3, 1, 7, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0313 : BasePool := (.node gPool3p44_pool44_part_0311
    gPool3p44_pool44_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0314 : BasePool := (.node gPool3p44_pool44_part_0310
    gPool3p44_pool44_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0315 : BasePool := (.node gPool3p44_pool44_part_0307
    gPool3p44_pool44_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0316 : BasePool := (.node gPool3p44_pool44_part_0300
    gPool3p44_pool44_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0317 : BasePool := (.node gPool3p44_pool44_part_0285
    gPool3p44_pool44_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0318 : BasePool := (.leaf ⟨((-4655, -5590, 1330), (-22,
    1729, 7190), (-5746, 4522, -1105)), 3, 1, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0319 : BasePool := (.leaf ⟨((5375, -1850, 4730), (4762,
    -559, -5630), (1766, 7138, 785)), 3, 1, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0320 : BasePool := (.node gPool3p44_pool44_part_0318
    gPool3p44_pool44_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0321 : BasePool := (.leaf ⟨((5423, 4114, -2890), (4814,
    -3023, 4730), (1450, -5350, -4895)), 3, 1, 12, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0322 : BasePool := (.leaf ⟨((-1711, -6398, 3290), (-2030,
    -2815, -6530), (6902, -2414, -1105)), 3, 1, 13, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0323 : BasePool := (.node gPool3p44_pool44_part_0321
    gPool3p44_pool44_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0324 : BasePool := (.node gPool3p44_pool44_part_0320
    gPool3p44_pool44_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0325 : BasePool := (.leaf ⟨((-7247, 254, 1450), (1454,
    97,
    7250), (230, 7390, -145)), 3, 1, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0326 : BasePool := (.leaf ⟨((-2639, -6670, 1798), (5198,
    -3185, -4186), (4550, -230, 5825)), 3, 2, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0327 : BasePool := (.node gPool3p44_pool44_part_0325
    gPool3p44_pool44_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0328 : BasePool := (.leaf ⟨((3841, 1010, 6238), (-3662,
    6305, 1234), (-5150, -3730, 3775)), 3, 2, 9, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0329 : BasePool := (.leaf ⟨((3487, 3890, -5234), (-6050,
    4145, -950), (2434, 4730, 5137)), 3, 2, 15, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0330 : BasePool := (.node gPool3p44_pool44_part_0328
    gPool3p44_pool44_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0331 : BasePool := (.node gPool3p44_pool44_part_0327
    gPool3p44_pool44_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0332 : BasePool := (.node gPool3p44_pool44_part_0324
    gPool3p44_pool44_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0333 : BasePool := (.leaf ⟨((-2431, -6890, 1142), (-442,
    -1055, -7306), (6970, -2470, -65)), 3, 2,
    17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0334 : BasePool := (.leaf ⟨((-799, 5950, -4318), (6082,
    2975, 2974), (4130, -3230, -5215)), 3, 3, 2,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0335 : BasePool := (.node gPool3p44_pool44_part_0333
    gPool3p44_pool44_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0336 : BasePool := (.leaf ⟨((-161, -2650, -6902), (-6698,
    2975, -986), (3130, 6230, -2465)), 3, 3,
    4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0337 : BasePool := (.leaf ⟨((-1423, -7250, 314), (2290,
    -145, 7030), (-6886, 1450, 2273)), 3, 3, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0338 : BasePool := (.node gPool3p44_pool44_part_0336
    gPool3p44_pool44_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0339 : BasePool := (.node gPool3p44_pool44_part_0335
    gPool3p44_pool44_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0340 : BasePool := (.leaf ⟨((-6641, 2750, 1738), (638,
    4975,
    -5434), (-3190, -4730, -4705)), 3, 3,
    7, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0341 : BasePool := (.leaf ⟨((2623, 50, -6914), (-4990,
    -5105, -1930), (-4786, 5350, -1777)), 3, 3, 9,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0342 : BasePool := (.node gPool3p44_pool44_part_0340
    gPool3p44_pool44_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0343 : BasePool := (.leaf ⟨((4321, 5630, -2078), (-3422,
    4415, 4846), (4930, -1870, 5185)), 3, 3, 11,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0344 : BasePool := (.leaf ⟨((2735, -5930, 3470), (6854,
    2095, -1822), (478, 3890, 6271)), 3, 3, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0345 : BasePool := (.node gPool3p44_pool44_part_0343
    gPool3p44_pool44_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0346 : BasePool := (.node gPool3p44_pool44_part_0342
    gPool3p44_pool44_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0347 : BasePool := (.node gPool3p44_pool44_part_0339
    gPool3p44_pool44_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0348 : BasePool := (.node gPool3p44_pool44_part_0332
    gPool3p44_pool44_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0349 : BasePool := (.leaf ⟨((1615, -1630, 7030), (-7106,
    -1615, 1258), (1258, -7030,
    -1919)), 3, 3, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0350 : BasePool := (.leaf ⟨((-2465, 2030, 6670), (5474,
    4945, 518), (-4318, 5110,
    -3151)), 3, 3, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0351 : BasePool := (.node gPool3p44_pool44_part_0349
    gPool3p44_pool44_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0352 : BasePool := (.leaf ⟨((929, 622, -7310), (-4990,
    5455,
    -170), (5378, 4954,
    1105)), 4, 1, 4, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0353 : BasePool := (.leaf ⟨((-6385, 70, 3730), (3338,
    3409,
    5650), (-1666, 6562, -2975)),
    4, 1, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0354 : BasePool := (.node gPool3p44_pool44_part_0352
    gPool3p44_pool44_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0355 : BasePool := (.node gPool3p44_pool44_part_0351
    gPool3p44_pool44_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0356 : BasePool := (.leaf ⟨((385, -6670, 3170), (-4798,
    -2639, -4970), (5614, -1798,
    -4465)), 4, 1, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0357 : BasePool := (.leaf ⟨((3569, 6442, 670), (5770,
    -2815,
    -3670), (-2942, 2294,
    -6385)), 4, 1, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0358 : BasePool := (.node gPool3p44_pool44_part_0356
    gPool3p44_pool44_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0359 : BasePool := (.leaf ⟨((-2767, 1594, 6670), (-5606,
    3617, -3190), (-3950,
    -6250, -145)), 4, 1, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0360 : BasePool := (.leaf ⟨((-4369, 658, -5930), (5950,
    1025, -4270), (442, -7294,
    -1135)), 4, 1, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0361 : BasePool := (.node gPool3p44_pool44_part_0359
    gPool3p44_pool44_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0362 : BasePool := (.node gPool3p44_pool44_part_0358
    gPool3p44_pool44_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0363 : BasePool := (.node gPool3p44_pool44_part_0355
    gPool3p44_pool44_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0364 : BasePool := (.leaf ⟨((4031, 5950, -1742), (-5858,
    2975,
    -3394), (-2030, 3230, 6335)), 4, 2, 2, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0365 : BasePool := (.leaf ⟨((-2095, -170, 7090), (2074,
    7055, 782),
    (-6782, 2210, -1951)), 4, 2, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0366 : BasePool := (.node gPool3p44_pool44_part_0364
    gPool3p44_pool44_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0367 : BasePool := (.leaf ⟨((6511, 170, -3502), (502,
    7265,
    1286),
    (3470, -1370, 6385)), 4, 2, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0368 : BasePool := (.leaf ⟨((4913, -2210, -5066), (-1010,
    6305, -3730),
    (5434, 3170, 3887)), 4, 2, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0369 : BasePool := (.node gPool3p44_pool44_part_0367
    gPool3p44_pool44_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0370 : BasePool := (.node gPool3p44_pool44_part_0366
    gPool3p44_pool44_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0371 : BasePool := (.leaf ⟨((-6257, -3730, 1274), (-350,
    -1855,
    -7150), (3926, -6110, 1393)), 4, 2, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0372 : BasePool := (.leaf ⟨((4783, -3970, -4006), (5410,
    1745, 4730),
    (-1594, -5990, 4033)), 4, 2, 15, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0373 : BasePool := (.node gPool3p44_pool44_part_0371
    gPool3p44_pool44_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0374 : BasePool := (.leaf ⟨((-4031, 2570, 5642), (-2842,
    5215,
    -4406), (-5510, -4570, -1855)), 4, 2, 15, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0375 : BasePool := (.leaf ⟨((1055, 4930, 5410), (-6914,
    2465,
    -898), (-2402, -4930, 4961)), 4, 3, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0376 : BasePool := (.node gPool3p44_pool44_part_0374
    gPool3p44_pool44_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0377 : BasePool := (.node gPool3p44_pool44_part_0373
    gPool3p44_pool44_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0378 : BasePool := (.node gPool3p44_pool44_part_0370
    gPool3p44_pool44_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0379 : BasePool := (.node gPool3p44_pool44_part_0363
    gPool3p44_pool44_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0380 : BasePool := (.node gPool3p44_pool44_part_0348
    gPool3p44_pool44_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0381 : BasePool := (.node gPool3p44_pool44_part_0317
    gPool3p44_pool44_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0382 : BasePool := (.leaf ⟨((-3535, -2030, -6170),
    (-4334,
    -4495, 3962), (-4838, 5510, 959)), 4, 3, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0383 : BasePool := (.leaf ⟨((-2609, -6910, 362), (-638,
    -145, -7366), (6890, -2630, -545)), 4, 3, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0384 : BasePool := (.node gPool3p44_pool44_part_0382
    gPool3p44_pool44_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0385 : BasePool := (.leaf ⟨((-1519, 7042, -1670), (-4990,
    -2255, -4970), (-5242, 106, 5215)), 4, 4, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0386 : BasePool := (.leaf ⟨((-2639, -1798, -6670),
    (-4550,
    5825, 230), (5198, 4186, -3185)), 4, 4, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0387 : BasePool := (.node gPool3p44_pool44_part_0385
    gPool3p44_pool44_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0388 : BasePool := (.node gPool3p44_pool44_part_0384
    gPool3p44_pool44_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0389 : BasePool := (.leaf ⟨((799, -6082, 4130), (5950,
    2975,
    3230), (-4318, 2974, 5215)), 4, 4, 18,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0390 : BasePool := (.leaf ⟨((-4607, 4226, 3950), (3026,
    -2543, 6250), (4930, 5510, -145)), 4, 4, 18, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0391 : BasePool := (.node gPool3p44_pool44_part_0389
    gPool3p44_pool44_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0392 : BasePool := (.leaf ⟨((5825, 4522, -554), (-4550,
    5729, -1078), (-230, 1190, 7295)), 4, 5, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0393 : BasePool := (.leaf ⟨((-1855, 1666, -6962), (1870,
    7055, 1190), (6910, -1462, -2191)), 4, 5, 2, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0394 : BasePool := (.node gPool3p44_pool44_part_0392
    gPool3p44_pool44_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0395 : BasePool := (.node gPool3p44_pool44_part_0391
    gPool3p44_pool44_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0396 : BasePool := (.node gPool3p44_pool44_part_0388
    gPool3p44_pool44_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0397 : BasePool := (.leaf ⟨((3905, 154, -6278), (-6230,
    1025, -3850), (790, 7322, 671)), 4,
    5, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0398 : BasePool := (.leaf ⟨((-145, -638, 7366), (-6910,
    -2609, -362), (2630, -6890, -545)), 4, 5, 12,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0399 : BasePool := (.node gPool3p44_pool44_part_0397
    gPool3p44_pool44_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0400 : BasePool := (.leaf ⟨((-2465, 4046, 5678), (6670,
    -385, 3170), (2030, 6178, -3521)), 4, 5, 12,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0401 : BasePool := (.leaf ⟨((2465, -4118, 5626), (-6970,
    -1601, 1882), (170, -5930, -4415)), 4, 5, 17,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0402 : BasePool := (.node gPool3p44_pool44_part_0400
    gPool3p44_pool44_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0403 : BasePool := (.node gPool3p44_pool44_part_0399
    gPool3p44_pool44_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0404 : BasePool := (.leaf ⟨((-7295, -670, 1010), (-1010,
    6767, -2806), (-670, -2906,
    -6767)), 4, 6, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0405 : BasePool := (.leaf ⟨((2095, 446, -7078), (5570,
    4465,
    1930), (4390, -5878, 929)),
    4, 6, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0406 : BasePool := (.node gPool3p44_pool44_part_0404
    gPool3p44_pool44_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0407 : BasePool := (.leaf ⟨((-1265, -6994, 2042), (-4030,
    -1055, -6110), (6070, -2158,
    -3631)), 4, 6, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0408 : BasePool := (.leaf ⟨((-3505, -530, 6490), (-5710,
    3793, -2774), (-3130, -6326,
    -2207)), 4, 6, 12, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0409 : BasePool := (.node gPool3p44_pool44_part_0407
    gPool3p44_pool44_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0410 : BasePool := (.node gPool3p44_pool44_part_0406
    gPool3p44_pool44_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0411 : BasePool := (.node gPool3p44_pool44_part_0403
    gPool3p44_pool44_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0412 : BasePool := (.node gPool3p44_pool44_part_0396
    gPool3p44_pool44_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0413 : BasePool := (.leaf ⟨((-895, -3134, -6638), (6830,
    2095, -1910), (2690, -6362, 2641)), 4, 6, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0414 : BasePool := (.leaf ⟨((-1265, -418, 7274), (-4370,
    5951,
    -418), (-5830, -4370, -1265)), 4, 6, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0415 : BasePool := (.node gPool3p44_pool44_part_0413
    gPool3p44_pool44_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0416 : BasePool := (.leaf ⟨((-6545, 1190, 3230), (-2570,
    2927, -6286), (-2290, -6686, -2177)), 4, 6, 13, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0417 : BasePool := (.leaf ⟨((-4495, 2914, 5098), (-4930,
    1615, -5270), (-3190, -6602, 961)), 4, 6, 13, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0418 : BasePool := (.node gPool3p44_pool44_part_0416
    gPool3p44_pool44_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0419 : BasePool := (.node gPool3p44_pool44_part_0415
    gPool3p44_pool44_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0420 : BasePool := (.leaf ⟨((1105, 1286,
    -7198), (6970, 2015, 1430), (2210, -6998, -911)), 4, 6, 18, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0421 : BasePool := (.leaf ⟨((1247, 7250, -754),
    (-3190, -145, -6670), (-6554, 1450, 3103)), 1, 2, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0422 : BasePool := (.node gPool3p44_pool44_part_0420
    gPool3p44_pool44_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0423 : BasePool := (.leaf ⟨((-5185, 4930,
    -1870), (-170, 2465, 6970), (5270, 4930, -1615)), 3, 0, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0424 : BasePool := (.leaf ⟨((3915, 5220, -3480),
    (-1380, -3285, -6480), (-6120, 4080, -765)), 0, 0, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0425 : BasePool := (.node gPool3p44_pool44_part_0423
    gPool3p44_pool44_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0426 : BasePool := (.node gPool3p44_pool44_part_0422
    gPool3p44_pool44_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0427 : BasePool := (.node gPool3p44_pool44_part_0419
    gPool3p44_pool44_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0428 : BasePool := (.leaf ⟨((-2095, 1910, 6830), (1310,
    -6895, 2330), (6970, 1870, 1615)), 1, 0, 15, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0429 : BasePool := (.leaf ⟨((1293, -5076, 5220), (-4500,
    -4725, -3480), (5724, -2568, -3915)), 0, 1, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0430 : BasePool := (.node gPool3p44_pool44_part_0428
    gPool3p44_pool44_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0431 : BasePool := (.leaf ⟨((1035, -4020, -6120), (-5748,
    -4275, 1836), (-4536, 4500, -3723)), 0, 2, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0432 : BasePool := (.leaf ⟨((477, 2520, -6936), (936,
    -6915,
    -2448), (-7320, -720, -765)), 0, 3, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0433 : BasePool := (.node gPool3p44_pool44_part_0431
    gPool3p44_pool44_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0434 : BasePool := (.node gPool3p44_pool44_part_0430
    gPool3p44_pool44_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0435 : BasePool := (.leaf ⟨((5643, -180, 4776), (3276,
    -5235, -4068), (3480, 5220, -3915)), 0, 3, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0436 : BasePool := (.leaf ⟨((-4725, -5592, 1044), (-3480,
    3915, 5220), (-4500, 2844, -5133)), 0, 5, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0437 : BasePool := (.node gPool3p44_pool44_part_0435
    gPool3p44_pool44_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0438 : BasePool := (.leaf ⟨((6645, -2484, -2088), (3060,
    3213, 5916), (-1080, -6180, 3915)), 0, 6, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0439 : BasePool := (.leaf ⟨((4223, 5570, 2414), (-1010,
    -2255, 6970), (5986, -4310, -527)), 1, 2, 4, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0440 : BasePool := (.node gPool3p44_pool44_part_0438
    gPool3p44_pool44_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0441 : BasePool := (.node gPool3p44_pool44_part_0437
    gPool3p44_pool44_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0442 : BasePool := (.node gPool3p44_pool44_part_0434
    gPool3p44_pool44_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0443 : BasePool := (.node gPool3p44_pool44_part_0427
    gPool3p44_pool44_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0444 : BasePool := (.node gPool3p44_pool44_part_0412
    gPool3p44_pool44_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0445 : BasePool := (.leaf ⟨((545, -5878, 4454), (-2410,
    4079, 5678), (-6970,
    -1870, -1615)), 1, 6, 4, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0446 : BasePool := (.leaf ⟨((-7391, -238, -50), (50,
    -2975,
    6770), (-238, 6766,
    2975)), 3, 1, 2, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0447 : BasePool := (.node gPool3p44_pool44_part_0445
    gPool3p44_pool44_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0448 : BasePool := (.leaf ⟨((-6847, 754, 2690), (2546,
    -1247, 6830), (1150, 7250,
    895)), 3, 1, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0449 : BasePool := (.leaf ⟨((7217, 706, -1450), (994,
    -7183,
    1450), (-1270, -1610, -7105)),
    3, 1, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0450 : BasePool := (.node gPool3p44_pool44_part_0448
    gPool3p44_pool44_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0451 : BasePool := (.node gPool3p44_pool44_part_0447
    gPool3p44_pool44_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0452 : BasePool := (.leaf ⟨((2609, -638, 6890), (6910,
    -145,
    -2630), (362, 7366,
    545)), 3, 1, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0453 : BasePool := (.leaf ⟨((5249, -4118, -3190), (-2410,
    2095, -6670), (4618, 5774, 145)),
    3, 1, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0454 : BasePool := (.node gPool3p44_pool44_part_0452
    gPool3p44_pool44_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0455 : BasePool := (.leaf ⟨((4913, -5066, 2210), (5434,
    3887, -3170), (1010, 3730, 6305)),
    3, 1, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0456 : BasePool := (.leaf ⟨((-4097, -5746, -2210), (754,
    -3103, 6670), (-6110, 3470, 2305)), 3, 1,
    15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0457 : BasePool := (.node gPool3p44_pool44_part_0455
    gPool3p44_pool44_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0458 : BasePool := (.node gPool3p44_pool44_part_0454
    gPool3p44_pool44_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0459 : BasePool := (.node gPool3p44_pool44_part_0451
    gPool3p44_pool44_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0460 : BasePool := (.leaf ⟨((5903, -3746, -2410), (754,
    -3103, 6670), (-4390,
    -5570, -2095)), 3, 1, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0461 : BasePool := (.leaf ⟨((3745, 6170, -1610), (-4054,
    3745, 4922), (4922,
    -1610, 5279)), 3, 3, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0462 : BasePool := (.node gPool3p44_pool44_part_0460
    gPool3p44_pool44_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0463 : BasePool := (.leaf ⟨((-2431, 442, 6970), (6890,
    -1055, 2470), (1142,
    7306, -65)), 4, 1, 9, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0464 : BasePool := (.leaf ⟨((-4145, -2410, 5630), (5542,
    -4369, 2210), (2606, 5458,
    4255)), 4, 1, 15, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0465 : BasePool := (.node gPool3p44_pool44_part_0463
    gPool3p44_pool44_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0466 : BasePool := (.node gPool3p44_pool44_part_0462
    gPool3p44_pool44_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0467 : BasePool := (.leaf ⟨((-2095, -170, 7090), (5930,
    -4097, 1654),
    (3890, 6154, 1297)), 4, 5, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0468 : BasePool := (.leaf ⟨((3915, 5220, -3480), (4572,
    435,
    5796), (4296,
    -5220, -2997)), 0, 2, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0469 : BasePool := (.node gPool3p44_pool44_part_0467
    gPool3p44_pool44_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0470 : BasePool := (.leaf ⟨((-145, -5510, 4930), (3190,
    -4495, -4930),
    (6670, 2030, 2465)), 4, 0, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0471 : BasePool := (.leaf ⟨((3915, -2088, 5916), (-3480,
    -6525, 0), (5220,
    -2784, -4437)), 0, 5, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0472 : BasePool := (.node gPool3p44_pool44_part_0470
    gPool3p44_pool44_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0473 : BasePool := (.node gPool3p44_pool44_part_0469
    gPool3p44_pool44_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0474 : BasePool := (.node gPool3p44_pool44_part_0466
    gPool3p44_pool44_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0475 : BasePool := (.node gPool3p44_pool44_part_0459
    gPool3p44_pool44_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0476 : BasePool := (.leaf ⟨((-3425, 230, -6550),
    (3950, -5825, -2270), (-5230, -4550, 2575)), 4, 0, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0477 : BasePool := (.leaf ⟨((405, 6720, -3060),
    (-5760, 2205, 4080), (4620, 2160, 5355)), 0, 0, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0478 : BasePool := (.node gPool3p44_pool44_part_0476
    gPool3p44_pool44_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0479 : BasePool := (.leaf ⟨((-7317, -1044, 240),
    (-180, -435, -7380), (1056, -7308, 405)), 0, 4, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0480 : BasePool := (.leaf ⟨((-4465, 4886, -3298), (-4970,
    -5345, -1190), (-3170, 1498, 6511)), 1, 6, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0481 : BasePool := (.node gPool3p44_pool44_part_0479
    gPool3p44_pool44_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0482 : BasePool := (.node gPool3p44_pool44_part_0478
    gPool3p44_pool44_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0483 : BasePool := (.leaf ⟨((3103, 6554,
    -1450), (-4054, 3103, 5350), (5350, -1450, 4895)), 4, 1, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0484 : BasePool := (.leaf ⟨((-1951, -7090, 782),
    (6782, -2095, -2074), (2210, 170, 7055)), 1, 2, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0485 : BasePool := (.node gPool3p44_pool44_part_0483
    gPool3p44_pool44_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0486 : BasePool := (.leaf ⟨((-4145, -2410, 5630),
    (5410, 1745, 4730), (-2870, 6770, 785)), 4, 0, 15, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0487 : BasePool := (.leaf ⟨((-3915, -5220, 3480), (-5724,
    1293, -4500), (2568, -5076, -4725)), 0, 1, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0488 : BasePool := (.node gPool3p44_pool44_part_0486
    gPool3p44_pool44_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0489 : BasePool := (.node gPool3p44_pool44_part_0485
    gPool3p44_pool44_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0490 : BasePool := (.node gPool3p44_pool44_part_0482
    gPool3p44_pool44_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0491 : BasePool := (.leaf ⟨((5619,
    3708, 3060), (1692, -5931, 4080), (4500, -2400, -5355)), 0, 4, 4, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0492 : BasePool := (.leaf ⟨((1937, -6970,
    -1534), (6550, 1105, 3250), (-2834, -2210, 6463)), 1, 2, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0493 : BasePool := (.node gPool3p44_pool44_part_0491
    gPool3p44_pool44_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0494 : BasePool := (.leaf ⟨((-4495,
    -2330, 5390), (406, -6895, -2642), (5858, -1310, 4319)), 3, 2, 7, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0495 : BasePool := (.leaf ⟨((6671, 3130,
    -622), (-3178, 6385, -1954), (-290, 2030, 7105)), 3, 2, 9, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0496 : BasePool := (.node gPool3p44_pool44_part_0494
    gPool3p44_pool44_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0497 : BasePool := (.node gPool3p44_pool44_part_0493
    gPool3p44_pool44_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0498 : BasePool := (.leaf ⟨((-1327, -5390, -4886), (2030,
    4495, -5510), (6986, -2330, 673)), 4, 2, 12, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0499 : BasePool := (.leaf ⟨((-4097, 170, -6154), (-1930,
    -7055, 1090), (-5846, 2210, 3953)), 4, 3, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0500 : BasePool := (.node gPool3p44_pool44_part_0498
    gPool3p44_pool44_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0501 : BasePool := (.leaf ⟨((-5473, 4030, 2914), (-4030,
    -1055, -6110), (-2914, -6110, 2977)), 4, 3, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0502 : BasePool := (.leaf ⟨((2305, 2210, -6670), (5042,
    4369, 3190), (4894, -5542, -145)), 4, 4, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0503 : BasePool := (.node gPool3p44_pool44_part_0501
    gPool3p44_pool44_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0504 : BasePool := (.node gPool3p44_pool44_part_0500
    gPool3p44_pool44_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0505 : BasePool := (.node gPool3p44_pool44_part_0497
    gPool3p44_pool44_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0506 : BasePool := (.node gPool3p44_pool44_part_0490
    gPool3p44_pool44_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0507 : BasePool := (.node gPool3p44_pool44_part_0475
    gPool3p44_pool44_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0508 : BasePool := (.node gPool3p44_pool44_part_0444
    gPool3p44_pool44_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0509 : BasePool := (.node gPool3p44_pool44_part_0381
    gPool3p44_pool44_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p44_pool44_part_0510 : BasePool := (.node gPool3p44_pool44_part_0254
    gPool3p44_pool44_part_0509)

/-- Generated certificate root. -/
noncomputable def pool44 : BasePool := gPool3p44_pool44_part_0510

theorem pool44_ok : poolValid 17 29 dirs17 dirs29 pool44 = true := by
  decide +kernel

end Sun273568.Quad.Geo3
