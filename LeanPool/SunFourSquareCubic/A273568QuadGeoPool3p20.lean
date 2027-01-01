/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable3

/-! # Quad Geo Pool3p20 -/

@[expose] public section

namespace Sun273568.Quad.Geo3
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool20` for the quad geo pool3p20 case. -/
noncomputable abbrev gPool3p20_pool20Part0000 : BasePool := (.leaf ⟨((-1105, 4250, -5950), (6970,
    2431, 442), (2210, -5542, -4369)), 1, 6, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0001 : BasePool := (.leaf ⟨((51, -6732, 3060), (3060,
    2805,
    6120), (-6732, 1224, 2805)), 0, 1, 0, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0002 : BasePool := (.node gPool3p20_pool20Part0000
    gPool3p20_pool20Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0003 : BasePool := (.leaf ⟨((1105, -5950, 4250), (-7310,
    -799,
    782), (-170, -4318, -6001)), 4, 6, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0004 : BasePool := (.leaf ⟨((-435, 5220, -5220), (-5796,
    2997, 3480),
    (4572, 4296, 3915)), 0, 1, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0005 : BasePool := (.node gPool3p20_pool20Part0003
    gPool3p20_pool20Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0006 : BasePool := (.node gPool3p20_pool20Part0002
    gPool3p20_pool20Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0007 : BasePool := (.leaf ⟨((-6655, 3170, 590), (470,
    -385,
    7370), (3190, 6670, 145)), 1, 0, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0008 : BasePool := (.leaf ⟨((-1745, -3970, 5990), (7030,
    335, 2270),
    (-1490, 6230, 3695)), 4, 0, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0009 : BasePool := (.node gPool3p20_pool20Part0007
    gPool3p20_pool20Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0010 : BasePool := (.leaf ⟨((3915, -5220, -3480), (4068,
    5235,
    -3276), (4776, -180, 5643)), 0, 2, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0011 : BasePool := (.leaf ⟨((1485, -6180, 3780), (-7044,
    -2133, -720),
    (1692, -3456, -6315)), 0, 4, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0012 : BasePool := (.node gPool3p20_pool20Part0010
    gPool3p20_pool20Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0013 : BasePool := (.node gPool3p20_pool20Part0009
    gPool3p20_pool20Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0014 : BasePool := (.node gPool3p20_pool20Part0006
    gPool3p20_pool20Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0015 : BasePool := (.leaf ⟨((-145, -6910, 2630),
    (638, 2609, 6890), (-7366, 362, 545)), 1, 1, 13, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0016 : BasePool := (.leaf ⟨((-2639, 4798, -4970), (6670,
    385, -3170), (-1798, -5614, -4465)), 1, 1, 13, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0017 : BasePool := (.node gPool3p20_pool20Part0015
    gPool3p20_pool20Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0018 : BasePool := (.leaf ⟨((6463, 1534, 3250),
    (2834, 1937, -6550), (-2210, 6970, 1105)), 1, 1, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0019 : BasePool := (.leaf ⟨((2975, -5650, -3730), (-238,
    -4159, 6110), (-6766, -2338, -1855)), 1, 1, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0020 : BasePool := (.node gPool3p20_pool20Part0018
    gPool3p20_pool20Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0021 : BasePool := (.node gPool3p20_pool20Part0017
    gPool3p20_pool20Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0022 : BasePool := (.leaf ⟨((-5711, 2290,
    4102), (-2002, 4655, -5386), (-4250, -5270, -2975)), 1, 2, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0023 : BasePool := (.leaf ⟨((1855, 3730,
    -6110), (-6766, 2975, -238), (2338, 5650, 4159)), 1, 2, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0024 : BasePool := (.node gPool3p20_pool20Part0022
    gPool3p20_pool20Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0025 : BasePool := (.leaf ⟨((-1121,
    -2030, 7022), (1778, 6815, 2254), (-7090, 2030, -545)), 2, 2, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0026 : BasePool := (.leaf ⟨((-6545, -2890,
    -1870), (3430, -5137, -4066), (290, -4466, 5887)), 4, 5, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0027 : BasePool := (.node gPool3p20_pool20Part0025
    gPool3p20_pool20Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0028 : BasePool := (.node gPool3p20_pool20Part0024
    gPool3p20_pool20Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0029 : BasePool := (.node gPool3p20_pool20Part0021
    gPool3p20_pool20Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0030 : BasePool := (.node gPool3p20_pool20Part0014
    gPool3p20_pool20Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0031 : BasePool := (.leaf ⟨((2465, -4930, -4930), (2030,
    -4495, 5510), (-6670, -3190, -145)), 1, 0, 13,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0032 : BasePool := (.leaf ⟨((435, 5220, -5220), (-7308,
    -435, -1044), (-1044, 5220, 5133)), 0, 2, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0033 : BasePool := (.node gPool3p20_pool20Part0031
    gPool3p20_pool20Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0034 : BasePool := (.leaf ⟨((4495, -2030, -5510), (-406,
    6815, -2842), (5858, 2030, 4031)), 1, 3, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0035 : BasePool := (.leaf ⟨((-145, 4930, -5510), (6670,
    2465, 2030), (3190, -4930, -4495)), 4, 0, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0036 : BasePool := (.node gPool3p20_pool20Part0034
    gPool3p20_pool20Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0037 : BasePool := (.node gPool3p20_pool20Part0033
    gPool3p20_pool20Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0038 : BasePool := (.leaf ⟨((-4275, 4020, 4500), (-1980,
    4275, -5700), (-5700, -4500, -1395)), 0, 0, 14,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0039 : BasePool := (.leaf ⟨((-4437, -4080, -4284), (0,
    5355,
    -5100), (5916, -3060, -3213)), 0, 3, 0, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0040 : BasePool := (.node gPool3p20_pool20Part0038
    gPool3p20_pool20Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0041 : BasePool := (.leaf ⟨((-5185, -1870, -4930),
    (-3026,
    -4607, 4930), (-4318, 5474, 2465)), 1, 4, 0,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0042 : BasePool := (.leaf ⟨((4975, 2750, 4730), (4730,
    -5375, -1850), (2750, 4270, -5375)), 4, 0, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0043 : BasePool := (.node gPool3p20_pool20Part0041
    gPool3p20_pool20Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0044 : BasePool := (.node gPool3p20_pool20Part0040
    gPool3p20_pool20Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0045 : BasePool := (.node gPool3p20_pool20Part0037
    gPool3p20_pool20Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0046 : BasePool := (.leaf ⟨((5397, -720, 5004), (-2304,
    6165, 3372), (-4500, -4020, 4275)),
    0, 3, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0047 : BasePool := (.leaf ⟨((-4275, 3372, -5004), (-4020,
    -6165, -720), (-4500, 2304, 5397)), 0, 5,
    6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0048 : BasePool := (.node gPool3p20_pool20Part0046
    gPool3p20_pool20Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0049 : BasePool := (.leaf ⟨((1105, 5230, 5110), (-5950,
    3647, -2446), (-4250, -3746, 4753)), 1,
    6, 18, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0050 : BasePool := (.leaf ⟨((3103, 1450, 6554), (5350,
    -4895, -1450), (4054, 5350, -3103)), 2, 2, 9,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0051 : BasePool := (.node gPool3p20_pool20Part0049
    gPool3p20_pool20Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0052 : BasePool := (.node gPool3p20_pool20Part0048
    gPool3p20_pool20Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0053 : BasePool := (.leaf ⟨((-1105, -3250, 6550), (-7310,
    337, -1066), (170, -6634, -3263)),
    2, 6, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0054 : BasePool := (.leaf ⟨((4495, -3190, -4930), (-2662,
    -6641, 1870), (-5234, 638, -5185)), 4,
    1, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0055 : BasePool := (.node gPool3p20_pool20Part0053
    gPool3p20_pool20Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0056 : BasePool := (.leaf ⟨((-5185, -170, -5270), (-5258,
    719, 5150), (394, 7358, -625)), 4, 4,
    14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0057 : BasePool := (.leaf ⟨((1995, -6840, -1980), (2520,
    -1245, 6840), (-6660, -2520, 1995)), 0, 0, 13,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0058 : BasePool := (.node gPool3p20_pool20Part0056
    gPool3p20_pool20Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0059 : BasePool := (.node gPool3p20_pool20Part0055
    gPool3p20_pool20Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0060 : BasePool := (.node gPool3p20_pool20Part0052
    gPool3p20_pool20Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0061 : BasePool := (.node gPool3p20_pool20Part0045
    gPool3p20_pool20Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0062 : BasePool := (.node gPool3p20_pool20Part0030
    gPool3p20_pool20Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0063 : BasePool := (.leaf ⟨((1105, -170, 7310), (-1330,
    7265, 370),
    (-7190, -1370, 1055)), 2, 0, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0064 : BasePool := (.leaf ⟨((5355, 0, 5100), (2400, 6525,
    -2520), (-4500,
    3480, 4725)), 0, 0, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0065 : BasePool := (.node gPool3p20_pool20Part0063
    gPool3p20_pool20Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0066 : BasePool := (.leaf ⟨((2095, 2410, 6670), (7090,
    -545,
    -2030), (-170,
    6970, -2465)), 1, 0, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0067 : BasePool := (.leaf ⟨((2975, -1270, 6650), (-5950,
    2975, 3230), (-3230, -6650,
    175)), 1, 0, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0068 : BasePool := (.node gPool3p20_pool20Part0066
    gPool3p20_pool20Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0069 : BasePool := (.node gPool3p20_pool20Part0065
    gPool3p20_pool20Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0070 : BasePool := (.leaf ⟨((2589, 4752, 5040), (-2448,
    5661, -4080),
    (-6480, -240, 3555)), 0, 1, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0071 : BasePool := (.leaf ⟨((1035, 2484, -6888), (-180,
    6963, 2484), (7320,
    -180, 1035)), 0, 5, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0072 : BasePool := (.node gPool3p20_pool20Part0070
    gPool3p20_pool20Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0073 : BasePool := (.leaf ⟨((4895, 4370, 3410), (-526,
    4895,
    -5518), (-5518,
    3410, 3551)), 1, 2, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0074 : BasePool := (.leaf ⟨((-4495, 2030, 5510), (-5390,
    1327, -4886), (-2330,
    -6986, 673)), 1, 6, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0075 : BasePool := (.node gPool3p20_pool20Part0073
    gPool3p20_pool20Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0076 : BasePool := (.node gPool3p20_pool20Part0072
    gPool3p20_pool20Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0077 : BasePool := (.node gPool3p20_pool20Part0069
    gPool3p20_pool20Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0078 : BasePool := (.leaf ⟨((-6545, 3430, 290), (-986,
    -2465, 6902), (3298, 6070, 2639)), 2, 2, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0079 : BasePool := (.leaf ⟨((5185, 1462, 5066), (2630,
    5441,
    -4262), (-4570, 4790, 3295)), 2, 5, 10, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0080 : BasePool := (.node gPool3p20_pool20Part0078
    gPool3p20_pool20Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0081 : BasePool := (.leaf ⟨((5615, 1646, 4522), (4130,
    -5215, -3230), (2470, 4978, -4879)), 2, 6, 1, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0082 : BasePool := (.leaf ⟨((-4607, 1870, 5474), (-3026,
    5185,
    -4318), (-4930, -4930, -2465)), 2, 2, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0083 : BasePool := (.node gPool3p20_pool20Part0081
    gPool3p20_pool20Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0084 : BasePool := (.node gPool3p20_pool20Part0080
    gPool3p20_pool20Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0085 : BasePool := (.leaf ⟨((5451, 540, 4968),
    (-540, -7245, 1380), (4968, -1380, -5301)), 0, 2, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0086 : BasePool := (.leaf ⟨((3789, 5748, -2700),
    (-6348, 3339, -1800), (-180, 3240, 6645)), 0, 4, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0087 : BasePool := (.node gPool3p20_pool20Part0085
    gPool3p20_pool20Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0088 : BasePool := (.leaf ⟨((-1615, 6698,
    2686), (5270, 2975, -4250), (-4930, 986, -5423)), 2, 6, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0089 : BasePool := (.leaf ⟨((-1105, 4522, -5746),
    (-6970, 1105, 2210), (2210, 5746, 4097)), 3, 6, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0090 : BasePool := (.node gPool3p20_pool20Part0088
    gPool3p20_pool20Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0091 : BasePool := (.node gPool3p20_pool20Part0087
    gPool3p20_pool20Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0092 : BasePool := (.node gPool3p20_pool20Part0084
    gPool3p20_pool20Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0093 : BasePool := (.node gPool3p20_pool20Part0077
    gPool3p20_pool20Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0094 : BasePool := (.leaf ⟨((1135, -5570, -4730), (142,
    -4769, 5650), (-7306, -958, -625)), 1, 1, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0095 : BasePool := (.leaf ⟨((-3775, 3730, 5150), (-6334,
    -2735, -2662), (562, -5770, 4591)), 3, 2, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0096 : BasePool := (.node gPool3p20_pool20Part0094
    gPool3p20_pool20Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0097 : BasePool := (.leaf ⟨((3505, -3130, -5710), (6490,
    2207, 2774), (530, -6326, 3793)), 4, 6, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0098 : BasePool := (.leaf ⟨((1105,
    -7310, 170), (-6970, -1105, -2210), (2210, 170, -7055)), 2, 0, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0099 : BasePool := (.node gPool3p20_pool20Part0097
    gPool3p20_pool20Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0100 : BasePool := (.node gPool3p20_pool20Part0096
    gPool3p20_pool20Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0101 : BasePool := (.leaf ⟨((-4495, -4930, -3190),
    (-5626,
    2465, 4118), (-1682, 4930, -5249)), 1, 3, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0102 : BasePool := (.leaf ⟨((-5661, 2448, -4080), (4080,
    -765, -6120), (-2448, -6936, -765)), 0, 4, 0, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0103 : BasePool := (.node gPool3p20_pool20Part0101
    gPool3p20_pool20Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0104 : BasePool := (.leaf ⟨((-6477, -3060, -1836),
    (-3060,
    2805, 6120), (-1836, 6120, -3723)), 0, 2, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0105 : BasePool := (.leaf ⟨((-5423, -4814, 1450), (-986,
    -1073, -7250), (4930, -5510, 145)), 1, 1, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0106 : BasePool := (.node gPool3p20_pool20Part0104
    gPool3p20_pool20Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0107 : BasePool := (.node gPool3p20_pool20Part0103
    gPool3p20_pool20Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0108 : BasePool := (.node gPool3p20_pool20Part0100
    gPool3p20_pool20Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0109 : BasePool := (.leaf ⟨((-2465, 5626, -4118), (4930,
    4495, 3190), (4930, -1682, -5249)),
    1, 6, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0110 : BasePool := (.leaf ⟨((5423, 986, -4930), (-4814,
    -1073, -5510), (-1450, 7250, -145)), 1, 4,
    5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0111 : BasePool := (.node gPool3p20_pool20Part0109
    gPool3p20_pool20Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0112 : BasePool := (.leaf ⟨((-765, -6480, 3480), (4080,
    -3285, -5220), (6120, 1380, 3915)), 0, 0,
    17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0113 : BasePool := (.leaf ⟨((-3857, -2030, -5974),
    (-5510,
    4495, 2030), (3074, 5510, -3857)), 2, 3, 8,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0114 : BasePool := (.node gPool3p20_pool20Part0112
    gPool3p20_pool20Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0115 : BasePool := (.node gPool3p20_pool20Part0111
    gPool3p20_pool20Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0116 : BasePool := (.leaf ⟨((-5423, -4814, -1450), (-986,
    -1073, 7250), (-4930, 5510, 145)),
    2, 1, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0117 : BasePool := (.leaf ⟨((-2431, -442, -6970), (-5542,
    -4369, 2210), (-4250, 5950, 1105)), 1, 4,
    0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0118 : BasePool := (.node gPool3p20_pool20Part0116
    gPool3p20_pool20Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0119 : BasePool := (.leaf ⟨((-6645, -1080, 3060), (3240,
    -2595, 6120), (180, 6840, 2805)), 0, 0,
    4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0120 : BasePool := (.leaf ⟨((4063, 1666, 5950), (5950,
    -2975, -3230), (1666, 6562, -2975)), 1, 4, 0,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0121 : BasePool := (.node gPool3p20_pool20Part0119
    gPool3p20_pool20Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0122 : BasePool := (.node gPool3p20_pool20Part0118
    gPool3p20_pool20Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0123 : BasePool := (.node gPool3p20_pool20Part0115
    gPool3p20_pool20Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0124 : BasePool := (.node gPool3p20_pool20Part0108
    gPool3p20_pool20Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0125 : BasePool := (.node gPool3p20_pool20Part0093
    gPool3p20_pool20Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0126 : BasePool := (.node gPool3p20_pool20Part0062
    gPool3p20_pool20Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0127 : BasePool := (.leaf ⟨((-1245, -6840, 2520), (2520,
    1995, 6660), (-6840, 1980, 1995)), 0, 0, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0128 : BasePool := (.leaf ⟨((5185, 1462, -5066), (-170,
    -7055,
    -2210), (-5270, 1666, -4913)), 1, 6, 0, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0129 : BasePool := (.node gPool3p20_pool20Part0127
    gPool3p20_pool20Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0130 : BasePool := (.leaf ⟨((-5185, -4930, 1870), (-4318,
    2465, -5474), (3026, -4930, -4607)), 2, 2, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0131 : BasePool := (.leaf ⟨((7055, 1190, 1870), (170,
    -6511,
    3502), (2210, -3298, -6239)), 2, 5, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0132 : BasePool := (.node gPool3p20_pool20Part0130
    gPool3p20_pool20Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0133 : BasePool := (.node gPool3p20_pool20Part0129
    gPool3p20_pool20Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0134 : BasePool := (.leaf ⟨((-1615, -4454, 5678),
    (-5270, -3247, -4046), (4930, -4930, -2465)), 3, 5, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0135 : BasePool := (.leaf ⟨((-2465, -6230, 3130),
    (4930, -3905, -3890), (4930, 790, 5455)), 1, 0, 18, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0136 : BasePool := (.node gPool3p20_pool20Part0134
    gPool3p20_pool20Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0137 : BasePool := (.leaf ⟨((1105, 5110, -5230),
    (7310, -895, 670), (-170, -5270, -5185)), 2, 0, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0138 : BasePool := (.leaf ⟨((-5105, -4990, 1930),
    (-4310, 2255, -5570), (3170, -4970, -4465)), 3, 0, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0139 : BasePool := (.node gPool3p20_pool20Part0137
    gPool3p20_pool20Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0140 : BasePool := (.node gPool3p20_pool20Part0136
    gPool3p20_pool20Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0141 : BasePool := (.node gPool3p20_pool20Part0133
    gPool3p20_pool20Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0142 : BasePool := (.leaf ⟨((-5355, -1044, 4992), (-3060,
    -5133, -4356), (4080, -5220, 3285)), 0, 6, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0143 : BasePool := (.leaf ⟨((-1135, 5930, -4270), (-5570,
    2095, 4390), (4730, 3890, 4145)), 1, 0, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0144 : BasePool := (.node gPool3p20_pool20Part0142
    gPool3p20_pool20Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0145 : BasePool := (.leaf ⟨((3695, 2270, 5990), (-6230,
    -335, 3970), (1490, -7030, 1745)), 1, 0, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0146 : BasePool := (.leaf ⟨((6545,
    1190, 3230), (-3010, 5345, 4130), (-1670, -4970, 5215)), 1, 0, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0147 : BasePool := (.node gPool3p20_pool20Part0145
    gPool3p20_pool20Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0148 : BasePool := (.node gPool3p20_pool20Part0144
    gPool3p20_pool20Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0149 : BasePool := (.leaf ⟨((-4895, 2050, -5150), (1450,
    7105, 1450), (5350, -50, -5105)), 1, 0, 9, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0150 : BasePool := (.leaf ⟨((1055,
    7190, -1370), (-7310, 1105, 170), (370, 1330, 7265)), 2, 0, 14, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0151 : BasePool := (.node gPool3p20_pool20Part0149
    gPool3p20_pool20Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0152 : BasePool := (.leaf ⟨((-1077,
    -1080, -7236), (6264, -3915, -348), (-3780, -6180, 1485)), 0, 2, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0153 : BasePool := (.leaf ⟨((7029,
    1080, 2028), (-1800, 6645, 2700), (-1428, -3060, 6579)), 0, 3, 14, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0154 : BasePool := (.node gPool3p20_pool20Part0152
    gPool3p20_pool20Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0155 : BasePool := (.node gPool3p20_pool20Part0151
    gPool3p20_pool20Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0156 : BasePool := (.node gPool3p20_pool20Part0148
    gPool3p20_pool20Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0157 : BasePool := (.node gPool3p20_pool20Part0141
    gPool3p20_pool20Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0158 : BasePool := (.leaf ⟨((4779, -1380, -5472), (-1860,
    -7155, 180), (-5328, 1260, -4971)), 0, 3,
    15, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0159 : BasePool := (.leaf ⟨((51, -7380, -468), (-3060,
    405,
    -6720), (6732, 240, -3051)), 0, 3, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0160 : BasePool := (.node gPool3p20_pool20Part0158
    gPool3p20_pool20Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0161 : BasePool := (.leaf ⟨((-6579, -1428, -3060), (2028,
    -7029, -1080), (-2700, -1800, 6645)), 0, 4, 6,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0162 : BasePool := (.leaf ⟨((-6477, -3564, 180), (3060,
    -5355, 4080), (-1836, 3648, 6165)), 0, 4, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0163 : BasePool := (.node gPool3p20_pool20Part0161
    gPool3p20_pool20Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0164 : BasePool := (.node gPool3p20_pool20Part0160
    gPool3p20_pool20Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0165 : BasePool := (.leaf ⟨((-5661, -4752, 240), (2448,
    -2589, 6480), (-4080, 5040, 3555)), 0, 4,
    17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0166 : BasePool := (.leaf ⟨((-4131, -5592, 2520), (-408,
    -2781, -6840), (6120, -3960, 1245)), 0, 4, 18,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0167 : BasePool := (.node gPool3p20_pool20Part0165
    gPool3p20_pool20Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0168 : BasePool := (.leaf ⟨((435, -7308, -1044), (-7380,
    -405, -240), (180, 1056, -7317)), 0, 5, 15,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0169 : BasePool := (.leaf ⟨((765, 3096, -6672), (-6120,
    -3453, -2304), (-4080, 5760, 2205)), 0, 5, 17,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0170 : BasePool := (.node gPool3p20_pool20Part0168
    gPool3p20_pool20Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0171 : BasePool := (.node gPool3p20_pool20Part0167
    gPool3p20_pool20Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0172 : BasePool := (.node gPool3p20_pool20Part0164
    gPool3p20_pool20Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0173 : BasePool := (.leaf ⟨((-1995, -5688, 4284), (-2520,
    4725, 5100), (-6660, -84,
    -3213)), 0, 6, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0174 : BasePool := (.leaf ⟨((6435, -3432, -1224), (3480,
    6525, 0), (1080, -576, 7293)), 0,
    6, 4, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0175 : BasePool := (.node gPool3p20_pool20Part0173
    gPool3p20_pool20Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0176 : BasePool := (.leaf ⟨((765, 3816, -6288), (6120,
    -3837, -1584), (-4080, -5040, -3555)),
    0, 6, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0177 : BasePool := (.leaf ⟨((765, -3096, -6672), (6120,
    -3453, 2304), (-4080, -5760, 2205)), 0, 6,
    18, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0178 : BasePool := (.node gPool3p20_pool20Part0176
    gPool3p20_pool20Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0179 : BasePool := (.node gPool3p20_pool20Part0175
    gPool3p20_pool20Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0180 : BasePool := (.leaf ⟨((-1855, -1870, -6910),
    (-4570,
    -5185, 2630), (-5510, 4930,
    145)), 1, 0, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0181 : BasePool := (.leaf ⟨((2975, 3230, -5950), (-6650,
    175, -3230), (-1270, 6650, 2975)),
    1, 0, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0182 : BasePool := (.node gPool3p20_pool20Part0180
    gPool3p20_pool20Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0183 : BasePool := (.leaf ⟨((895, 6490, 3430), (2690,
    -3505,
    5930), (6830, 530, -2785)), 1,
    0, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0184 : BasePool := (.leaf ⟨((-5185, -1870, -4930), (4730,
    -4705, -3190), (-2330, -5390, 4495)), 1, 0,
    11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0185 : BasePool := (.node gPool3p20_pool20Part0183
    gPool3p20_pool20Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0186 : BasePool := (.node gPool3p20_pool20Part0182
    gPool3p20_pool20Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0187 : BasePool := (.node gPool3p20_pool20Part0179
    gPool3p20_pool20Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0188 : BasePool := (.node gPool3p20_pool20Part0172
    gPool3p20_pool20Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0189 : BasePool := (.node gPool3p20_pool20Part0157
    gPool3p20_pool20Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0190 : BasePool := (.leaf ⟨((2095, 5230, -4790), (2570,
    -5215,
    -4570), (-6610, -370, -3295)), 1, 0, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0191 : BasePool := (.leaf ⟨((-4145, -950, 6050), (-5950,
    -1105,
    -4250), (1450, -7250, -145)), 2, 0, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0192 : BasePool := (.node gPool3p20_pool20Part0190
    gPool3p20_pool20Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0193 : BasePool := (.leaf ⟨((895, -6830, 2690), (3430,
    2785,
    5930), (-6490, 530, 3505)), 2, 0, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0194 : BasePool := (.leaf ⟨((-625, 4730, 5650), (5150,
    -3775, 3730),
    (5270, 4250, -2975)), 2, 0, 11, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0195 : BasePool := (.node gPool3p20_pool20Part0193
    gPool3p20_pool20Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0196 : BasePool := (.node gPool3p20_pool20Part0192
    gPool3p20_pool20Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0197 : BasePool := (.leaf ⟨((-2975, -6770, 50), (4250,
    -1825, 5770), (-5270, 2350, 4625)), 2, 0, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0198 : BasePool := (.leaf ⟨((-3695, -4930, 4090), (-3430,
    -2465, -6070), (5410, -4930, -1055)), 3, 0, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0199 : BasePool := (.node gPool3p20_pool20Part0197
    gPool3p20_pool20Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0200 : BasePool := (.leaf ⟨((-5931, 1692, 4080),
    (3708, 5619, 3060), (-2400, 4500, -5355)), 0, 1, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0201 : BasePool := (.leaf ⟨((2589, 4752, -5040), (-2448,
    5661, 4080), (6480, 240, 3555)), 0, 1, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0202 : BasePool := (.node gPool3p20_pool20Part0200
    gPool3p20_pool20Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0203 : BasePool := (.node gPool3p20_pool20Part0199
    gPool3p20_pool20Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0204 : BasePool := (.node gPool3p20_pool20Part0196
    gPool3p20_pool20Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0205 : BasePool := (.leaf ⟨((-405, 5760,
    -4620), (-1584, -4587, -5580), (-7212, 684, 1485)), 0, 1, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0206 : BasePool := (.leaf ⟨((-2805, 3960,
    5580), (1224, -5643, 4620), (6732, 2676, 1485)), 0, 1, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0207 : BasePool := (.node gPool3p20_pool20Part0205
    gPool3p20_pool20Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0208 : BasePool := (.leaf ⟨((-3837,
    -6120, 1584), (-3816, 765, -6288), (5040, -4080, -3555)), 0, 2, 3, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0209 : BasePool := (.leaf ⟨((-405, -6720,
    3060), (7152, 405, 1836), (-1836, 3060, 6477)), 0, 2, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0210 : BasePool := (.node gPool3p20_pool20Part0208
    gPool3p20_pool20Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0211 : BasePool := (.node gPool3p20_pool20Part0207
    gPool3p20_pool20Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0212 : BasePool := (.leaf ⟨((4725,
    -2520, -5100), (-5688, -1995, -4284), (84, 6660, -3213)), 0, 2, 4, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0213 : BasePool := (.leaf ⟨((5619, -4500,
    1692), (-3060, -5355, -4080), (3708, 2400, -5931)), 0, 2, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0214 : BasePool := (.node gPool3p20_pool20Part0212
    gPool3p20_pool20Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0215 : BasePool := (.leaf ⟨((435, 7380,
    180), (-7308, 405, 1056), (1044, -240, 7317)), 0, 2, 15, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0216 : BasePool := (.leaf ⟨((5355, 4080, 3060),
    (4992, -3285, -4356), (-1044, 5220, -5133)), 0, 3, 5, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0217 : BasePool := (.node gPool3p20_pool20Part0215
    gPool3p20_pool20Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0218 : BasePool := (.node gPool3p20_pool20Part0214
    gPool3p20_pool20Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0219 : BasePool := (.node gPool3p20_pool20Part0211
    gPool3p20_pool20Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0220 : BasePool := (.node gPool3p20_pool20Part0204
    gPool3p20_pool20Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0221 : BasePool := (.leaf ⟨((-3075, 6480, -1800), (5328,
    3555, 3696), (4104, 240, -6147)), 0, 3, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0222 : BasePool := (.leaf ⟨((-5661, -4080, 2448), (240,
    3555, 6480), (-4752, 5040, -2589)), 0, 3, 11, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0223 : BasePool := (.node gPool3p20_pool20Part0221
    gPool3p20_pool20Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0224 : BasePool := (.leaf ⟨((5301, 1380, -4968), (1380,
    -7245, -540), (-4968, -540, -5451)), 0, 3, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0225 : BasePool := (.leaf ⟨((-435, 7380, 180), (1044,
    -117,
    7320), (7308, 456, -1035)), 0, 4, 10, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0226 : BasePool := (.node gPool3p20_pool20Part0224
    gPool3p20_pool20Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0227 : BasePool := (.node gPool3p20_pool20Part0223
    gPool3p20_pool20Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0228 : BasePool := (.leaf ⟨((-1995, -6840, 1980), (3816,
    -2763, -5700), (6012, -516, 4275)), 0, 4, 11,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0229 : BasePool := (.leaf ⟨((-819, -3108, 6660), (-3108,
    6219, 2520), (-6660, -2520, -1995)), 0, 4, 14,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0230 : BasePool := (.node gPool3p20_pool20Part0228
    gPool3p20_pool20Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0231 : BasePool := (.leaf ⟨((-5355, -3060, -4080),
    (-4500,
    51, 5868), (-2400, 6732, -1899)), 0, 5,
    3, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0232 : BasePool := (.leaf ⟨((3555, 5328, -3696), (6480,
    -3075, 1800), (-240, -4104, -6147)), 0, 5, 6,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0233 : BasePool := (.node gPool3p20_pool20Part0231
    gPool3p20_pool20Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0234 : BasePool := (.node gPool3p20_pool20Part0230
    gPool3p20_pool20Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0235 : BasePool := (.node gPool3p20_pool20Part0227
    gPool3p20_pool20Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0236 : BasePool := (.leaf ⟨((-7245, -540, 1380), (540,
    5451,
    4968), (-1380, 4968,
    -5301)), 0, 5, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0237 : BasePool := (.leaf ⟨((-4725, 1512, -5484), (-2520,
    5835, 3780), (5100, 4284,
    -3213)), 0, 5, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0238 : BasePool := (.node gPool3p20_pool20Part0236
    gPool3p20_pool20Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0239 : BasePool := (.leaf ⟨((-765, 2448, 6936), (-6480,
    3075, -1800), (-3480,
    -6264, 1827)), 0, 6, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0240 : BasePool := (.leaf ⟨((2205, 6720, -2160), (6720,
    -2691, -1512), (-2160,
    -1512, -6909)), 0, 6, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0241 : BasePool := (.node gPool3p20_pool20Part0239
    gPool3p20_pool20Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0242 : BasePool := (.node gPool3p20_pool20Part0238
    gPool3p20_pool20Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0243 : BasePool := (.leaf ⟨((6645, 3096, 972), (3240,
    -6453,
    -1596), (180, 1860, -7155)), 0, 6, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0244 : BasePool := (.leaf ⟨((6165, 3372, 2304), (4020,
    -4275, -4500),
    (-720, 5004, -5397)), 0, 6, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0245 : BasePool := (.node gPool3p20_pool20Part0243
    gPool3p20_pool20Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0246 : BasePool := (.leaf ⟨((6525, -2088, 2784), (-2520,
    1245,
    6840), (-2400, -6984, 387)), 0, 6, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0247 : BasePool := (.leaf ⟨((-2805, -5364, -4248),
    (-3060,
    -3123,
    5964), (-6120, 4020, -1035)), 0, 6, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0248 : BasePool := (.node gPool3p20_pool20Part0246
    gPool3p20_pool20Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0249 : BasePool := (.node gPool3p20_pool20Part0245
    gPool3p20_pool20Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0250 : BasePool := (.node gPool3p20_pool20Part0242
    gPool3p20_pool20Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0251 : BasePool := (.node gPool3p20_pool20Part0235
    gPool3p20_pool20Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0252 : BasePool := (.node gPool3p20_pool20Part0220
    gPool3p20_pool20Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0253 : BasePool := (.node gPool3p20_pool20Part0189
    gPool3p20_pool20Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0254 : BasePool := (.node gPool3p20_pool20Part0126
    gPool3p20_pool20Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0255 : BasePool := (.leaf ⟨((765, 6288, 3816), (4080,
    -3555,
    5040), (6120, 1584, -3837)), 0, 6, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0256 : BasePool := (.leaf ⟨((-5425, -3850, 3230), (-4682,
    5599, -1190), (-1826, -2918, -6545)), 1, 1, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0257 : BasePool := (.node gPool3p20_pool20Part0255
    gPool3p20_pool20Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0258 : BasePool := (.leaf ⟨((-2095, -6610, 2570), (-7058,
    1681, -1430), (694, -2858, -6785)), 1, 1, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0259 : BasePool := (.leaf ⟨((-6545, -3410, -470), (-238,
    -559, 7370), (-3434, 6538, 385)), 1, 1, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0260 : BasePool := (.node gPool3p20_pool20Part0258
    gPool3p20_pool20Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0261 : BasePool := (.node gPool3p20_pool20Part0257
    gPool3p20_pool20Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0262 : BasePool := (.leaf ⟨((1105, 6970, -2210), (-6694,
    65,
    -3142), (-2942, 2470, 6319)), 1, 2, 6,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0263 : BasePool := (.leaf ⟨((1343, -5770, -4426), (6970,
    2305, -890), (2074, -4010, 5857)), 1, 2, 17, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0264 : BasePool := (.node gPool3p20_pool20Part0262
    gPool3p20_pool20Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0265 : BasePool := (.leaf ⟨((-833, 7150, -1694), (1870,
    1855, 6910), (7106, 350, -2017)), 1, 2, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0266 : BasePool := (.leaf ⟨((4913, 2210, 5066), (3950,
    -6145, -1150), (3866, 3470, -5263)), 1, 3, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0267 : BasePool := (.node gPool3p20_pool20Part0265
    gPool3p20_pool20Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0268 : BasePool := (.node gPool3p20_pool20Part0264
    gPool3p20_pool20Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0269 : BasePool := (.node gPool3p20_pool20Part0261
    gPool3p20_pool20Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0270 : BasePool := (.leaf ⟨((3103, 1450, -6554), (5350,
    -4895, 1450), (-4054, -5350,
    -3103)), 1, 3, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0271 : BasePool := (.leaf ⟨((5615, 4130, -2470), (-1646,
    5215, 4978), (4522, -3230,
    4879)), 1, 3, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0272 : BasePool := (.node gPool3p20_pool20Part0270
    gPool3p20_pool20Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0273 : BasePool := (.leaf ⟨((-2465, -2030, 6670), (4046,
    5345, 3122), (-5678,
    4690, -671)), 1, 3, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0274 : BasePool := (.leaf ⟨((5599, -4682, -1190), (-3850,
    -5425, 3230), (-2918,
    -1826, -6545)), 1, 4, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0275 : BasePool := (.node gPool3p20_pool20Part0273
    gPool3p20_pool20Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0276 : BasePool := (.node gPool3p20_pool20Part0272
    gPool3p20_pool20Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0277 : BasePool := (.leaf ⟨((-4591, -2662, 5150), (-5770,
    2735,
    -3730), (-562, -6334, -3775)), 1, 4, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0278 : BasePool := (.leaf ⟨((-5999, 682, 4270), (-4010,
    1855,
    -5930), (-1618, -7126, -1135)), 1, 4, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0279 : BasePool := (.node gPool3p20_pool20Part0277
    gPool3p20_pool20Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0280 : BasePool := (.leaf ⟨((-6815, 70, -2870), (-2842,
    881, 6770), (406, 7342, -785)), 1, 4, 11, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0281 : BasePool := (.leaf ⟨((-5887, -4234, -1450), (3034,
    -5537,
    3850), (-3290, 2470, 6145)), 1, 4, 15, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0282 : BasePool := (.node gPool3p20_pool20Part0280
    gPool3p20_pool20Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0283 : BasePool := (.node gPool3p20_pool20Part0279
    gPool3p20_pool20Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0284 : BasePool := (.node gPool3p20_pool20Part0276
    gPool3p20_pool20Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0285 : BasePool := (.node gPool3p20_pool20Part0269
    gPool3p20_pool20Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0286 : BasePool := (.leaf ⟨((2975,
    -5650, -3730), (-6562, -3409, -70), (-1666, 3338, -6385)), 1, 4, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0287 : BasePool := (.leaf ⟨((6415,
    -3542, 994), (3430, 6481, 958), (-1330, -370, 7265)), 1, 5, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0288 : BasePool := (.node gPool3p20_pool20Part0286
    gPool3p20_pool20Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0289 : BasePool := (.leaf ⟨((7105,
    1450, 1450), (-1190, -1343, 7174), (1670, -7126, -1057)), 1, 6, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0290 : BasePool := (.leaf ⟨((1679, 3122,
    6490), (-1330, -6415, 3430), (7078, -1946, -895)), 2, 1, 9, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0291 : BasePool := (.node gPool3p20_pool20Part0289
    gPool3p20_pool20Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0292 : BasePool := (.node gPool3p20_pool20Part0288
    gPool3p20_pool20Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0293 : BasePool := (.leaf ⟨((-1343, 7126, -1450), (7174,
    1057, -1450), (-1190, -1670, -7105)), 2, 1, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0294 : BasePool := (.leaf ⟨((-4577, 5410, 2114), (-1490,
    -3695, 6230), (5614, 3430, 3377)), 2, 2, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0295 : BasePool := (.node gPool3p20_pool20Part0293
    gPool3p20_pool20Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0296 : BasePool := (.leaf ⟨((6239, -1870, 3502), (-3502,
    -5665, 3214), (1870, -4370, -5665)), 2, 2, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0297 : BasePool := (.leaf ⟨((-7265, -1370, 170), (-1286,
    6385, -3502), (502, -3470, -6511)), 2, 3, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0298 : BasePool := (.node gPool3p20_pool20Part0296
    gPool3p20_pool20Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0299 : BasePool := (.node gPool3p20_pool20Part0295
    gPool3p20_pool20Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0300 : BasePool := (.node gPool3p20_pool20Part0292
    gPool3p20_pool20Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0301 : BasePool := (.leaf ⟨((5263, 1150, 5066), (-3470,
    6145, 2210), (-3866, -3950, 4913)),
    2, 3, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0302 : BasePool := (.leaf ⟨((271, -6830, 2822), (5678,
    -1615, -4454), (4730, 2330, 5185)), 2, 3, 1,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0303 : BasePool := (.node gPool3p20_pool20Part0301
    gPool3p20_pool20Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0304 : BasePool := (.leaf ⟨((337, -7310, -1066), (-3250,
    -1105, 6550), (-6634, 170, -3263)), 2, 3,
    3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0305 : BasePool := (.leaf ⟨((-4031, -2030, 5858), (5858,
    -3535, 2806), (2030, 6170, 3535)), 2, 3, 5,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0306 : BasePool := (.node gPool3p20_pool20Part0304
    gPool3p20_pool20Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0307 : BasePool := (.node gPool3p20_pool20Part0303
    gPool3p20_pool20Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0308 : BasePool := (.leaf ⟨((6385, 70, -3730), (-2534,
    -5345, -4438), (-2738, 5110, -4591)),
    2, 3, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0309 : BasePool := (.leaf ⟨((6335, 314, 3802), (-3430,
    3695,
    5410), (-1670, -6398, 3311)), 2, 5, 9,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0310 : BasePool := (.node gPool3p20_pool20Part0308
    gPool3p20_pool20Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0311 : BasePool := (.leaf ⟨((4655, -3430, -4610), (-5270,
    -4913, -1666), (-2290, 4334, -5537)), 2,
    6, 9, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0312 : BasePool := (.leaf ⟨((4655, -2002, 5386), (2290,
    -5711, -4102), (5270, 4250, -2975)), 2, 6, 9,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0313 : BasePool := (.node gPool3p20_pool20Part0311
    gPool3p20_pool20Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0314 : BasePool := (.node gPool3p20_pool20Part0310
    gPool3p20_pool20Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0315 : BasePool := (.node gPool3p20_pool20Part0307
    gPool3p20_pool20Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0316 : BasePool := (.node gPool3p20_pool20Part0300
    gPool3p20_pool20Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0317 : BasePool := (.node gPool3p20_pool20Part0285
    gPool3p20_pool20Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0318 : BasePool := (.leaf ⟨((4975, 2750, -4730), (-638,
    6641, 3190),
    (5434, -1738, 4705)), 3, 1, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0319 : BasePool := (.leaf ⟨((4465, 3170, -4970), (-3298,
    6511, 1190), (4886,
    1498, 5345)), 3, 1, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0320 : BasePool := (.node gPool3p20_pool20Part0318
    gPool3p20_pool20Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0321 : BasePool := (.leaf ⟨((-2767, -5606, 3950), (1594,
    3617, 6250), (-6670,
    3190, -145)), 3, 1, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0322 : BasePool := (.leaf ⟨((6239, 3502, -1870), (3950,
    -5825, 2270), (-398, -2914,
    -6785)), 3, 1, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0323 : BasePool := (.node gPool3p20_pool20Part0321
    gPool3p20_pool20Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0324 : BasePool := (.node gPool3p20_pool20Part0320
    gPool3p20_pool20Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0325 : BasePool := (.leaf ⟨((-1105, -3290, 6530), (6902,
    1711, 2030),
    (-2414, 6398, 2815)), 3, 1, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0326 : BasePool := (.leaf ⟨((895, -5110, -5270), (-4922,
    3521, -4250), (5446,
    4022, -2975)), 3, 4, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0327 : BasePool := (.node gPool3p20_pool20Part0325
    gPool3p20_pool20Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0328 : BasePool := (.leaf ⟨((5665, -1870, -4370), (-3502,
    -6239, -1870),
    (-3214, 3502, -5665)), 3, 4, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0329 : BasePool := (.leaf ⟨((-625, 5650, 4730), (-7282,
    -1199, 470), (1126,
    -4618, 5665)), 3, 4, 9, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0330 : BasePool := (.node gPool3p20_pool20Part0328
    gPool3p20_pool20Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0331 : BasePool := (.node gPool3p20_pool20Part0327
    gPool3p20_pool20Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0332 : BasePool := (.node gPool3p20_pool20Part0324
    gPool3p20_pool20Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0333 : BasePool := (.leaf ⟨((5999, 1618, 4010), (4270,
    -1135, -5930), (-682, 7126, -1855)), 3, 4, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0334 : BasePool := (.leaf ⟨((1343, 4426, -5770), (2074,
    -5857, -4010), (-6970, -890, -2305)), 3, 4, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0335 : BasePool := (.node gPool3p20_pool20Part0333
    gPool3p20_pool20Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0336 : BasePool := (.leaf ⟨((6545, 2290, 2570),
    (-3230, 2177, 6286), (1190, -6686, 2927)), 3, 5, 17, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0337 : BasePool := (.leaf ⟨((5105, 1930, -4990),
    (-5350, 1777, -4786), (-50, 6914, 2623)), 3, 6, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0338 : BasePool := (.node gPool3p20_pool20Part0336
    gPool3p20_pool20Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0339 : BasePool := (.node gPool3p20_pool20Part0335
    gPool3p20_pool20Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0340 : BasePool := (.leaf ⟨((-4945,
    -2870, -4690), (2870, 4033, -5494), (4690, -5494, -1583)), 3, 6, 9, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0341 : BasePool := (.leaf ⟨((-7265,
    -1198, -686), (1330, -5089, -5198), (370, -5230, 5215)), 3, 6, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0342 : BasePool := (.node gPool3p20_pool20Part0340
    gPool3p20_pool20Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0343 : BasePool := (.leaf ⟨((6785, 694, 2858), (-2570,
    -2095, 6610), (1430, -7058, -1681)), 3, 6, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0344 : BasePool := (.leaf ⟨((7055, -2198, -286), (-1190,
    -4561, 5698), (-1870, -5390, -4705)), 3, 6, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0345 : BasePool := (.node gPool3p20_pool20Part0343
    gPool3p20_pool20Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0346 : BasePool := (.node gPool3p20_pool20Part0342
    gPool3p20_pool20Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0347 : BasePool := (.node gPool3p20_pool20Part0339
    gPool3p20_pool20Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0348 : BasePool := (.node gPool3p20_pool20Part0332
    gPool3p20_pool20Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0349 : BasePool := (.leaf ⟨((2465, 4930, -4930), (-6902,
    2465, -986), (986, 4930, 5423)), 3,
    2, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0350 : BasePool := (.leaf ⟨((145, 6670, 3190), (-4930,
    2465,
    -4930), (-5510, -2030, 4495)), 1, 0, 6,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0351 : BasePool := (.node gPool3p20_pool20Part0349
    gPool3p20_pool20Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0352 : BasePool := (.leaf ⟨((2431, 5542, -4250), (442,
    4369,
    5950), (6970, -2210, 1105)), 1, 4, 0,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0353 : BasePool := (.leaf ⟨((3281, -6358, -1870), (6358,
    2431, 2890), (-1870, -2890, 6545)), 1, 4, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0354 : BasePool := (.node gPool3p20_pool20Part0352
    gPool3p20_pool20Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0355 : BasePool := (.node gPool3p20_pool20Part0351
    gPool3p20_pool20Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0356 : BasePool := (.leaf ⟨((-5249, 3190, 4118), (-1682,
    4495, -5626), (-4930, -4930, -2465)), 2,
    2, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0357 : BasePool := (.leaf ⟨((-527, 6970, -2414), (986,
    2465,
    6902), (7310, 170, -1105)), 1, 3, 0,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0358 : BasePool := (.node gPool3p20_pool20Part0356
    gPool3p20_pool20Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0359 : BasePool := (.leaf ⟨((-765, -3480, 6480), (6120,
    -3915, -1380), (4080, 5220, 3285)), 0, 0,
    18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0360 : BasePool := (.leaf ⟨((-335, 3970, -6230), (-7030,
    1745, 1490), (2270, 5990, 3695)), 1, 0, 5,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0361 : BasePool := (.node gPool3p20_pool20Part0359
    gPool3p20_pool20Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0362 : BasePool := (.node gPool3p20_pool20Part0358
    gPool3p20_pool20Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0363 : BasePool := (.node gPool3p20_pool20Part0355
    gPool3p20_pool20Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0364 : BasePool := (.leaf ⟨((-3555, -240, -6480), (6480,
    -405, -3540), (-240, -7380,
    405)), 0, 0, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0365 : BasePool := (.leaf ⟨((-799, -5950, -4318), (-7310,
    1105, -170), (782, 4250, -6001)),
    1, 3, 0, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0366 : BasePool := (.node gPool3p20_pool20Part0364
    gPool3p20_pool20Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0367 : BasePool := (.leaf ⟨((6545, 2890, -1870), (-986,
    5423, 4930), (3298, -4114, 5185)),
    3, 4, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0368 : BasePool := (.leaf ⟨((-3905, -3890, 4930), (790,
    5455, 4930), (-6230, 3130, -2465)), 1, 0, 4,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0369 : BasePool := (.node gPool3p20_pool20Part0367
    gPool3p20_pool20Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0370 : BasePool := (.node gPool3p20_pool20Part0366
    gPool3p20_pool20Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0371 : BasePool := (.leaf ⟨((-1135, 5570, 4730), (5930,
    -2095, 3890), (4270, 4390, -4145)),
    1, 0, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0372 : BasePool := (.leaf ⟨((3505, 5510, -3470), (5710,
    -4495, -1370), (-3130, -2030, -6385)), 3,
    0, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0373 : BasePool := (.node gPool3p20_pool20Part0371
    gPool3p20_pool20Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0374 : BasePool := (.leaf ⟨((-1615, 7030, -1630), (-4930,
    145, 5510), (5270, 2290, 4655)), 3,
    0, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0375 : BasePool := (.leaf ⟨((-1035, 4020, -6120), (5964,
    -3123, -3060), (-4248, -5364, -2805)), 0, 1,
    4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0376 : BasePool := (.node gPool3p20_pool20Part0374
    gPool3p20_pool20Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0377 : BasePool := (.node gPool3p20_pool20Part0373
    gPool3p20_pool20Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0378 : BasePool := (.node gPool3p20_pool20Part0370
    gPool3p20_pool20Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0379 : BasePool := (.node gPool3p20_pool20Part0363
    gPool3p20_pool20Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0380 : BasePool := (.node gPool3p20_pool20Part0348
    gPool3p20_pool20Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0381 : BasePool := (.node gPool3p20_pool20Part0317
    gPool3p20_pool20Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0382 : BasePool := (.leaf ⟨((6813, 2784, -720), (2400,
    -6525, -2520), (-1584, 2088, -6915)), 0, 1, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0383 : BasePool := (.leaf ⟨((-961, -5098, 5270), (3190,
    4495,
    4930), (-6602, 2914, 1615)), 1, 1, 1, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0384 : BasePool := (.node gPool3p20_pool20Part0382
    gPool3p20_pool20Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0385 : BasePool := (.leaf ⟨((1903, -4370, -5654), (-5150,
    -4895, 2050), (-4954, 3410, -4303)), 1, 3, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0386 : BasePool := (.leaf ⟨((-1855, -6910, -1870), (350,
    -2017, 7106), (-7150, 1694, 833)), 1, 6, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0387 : BasePool := (.node gPool3p20_pool20Part0385
    gPool3p20_pool20Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0388 : BasePool := (.node gPool3p20_pool20Part0384
    gPool3p20_pool20Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0389 : BasePool := (.leaf ⟨((-5425, -4270,
    2650), (-274, 4145, 6118), (-5018, 4390, -3199)), 2, 2, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0390 : BasePool := (.leaf ⟨((2735, -3470, 5930),
    (-478, 6271, 3890), (-6854, -1822, 2095)), 3, 1, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0391 : BasePool := (.node gPool3p20_pool20Part0389
    gPool3p20_pool20Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0392 : BasePool := (.leaf ⟨((-7105, -1450,
    -1450), (1450, 145, -7250), (1450, -7250, 145)), 1, 0, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0393 : BasePool := (.leaf ⟨((-5185, 1870, 4930),
    (-5270, -1615, -4930), (-170, -6970, 2465)), 4, 0, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0394 : BasePool := (.node gPool3p20_pool20Part0392
    gPool3p20_pool20Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0395 : BasePool := (.node gPool3p20_pool20Part0391
    gPool3p20_pool20Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0396 : BasePool := (.node gPool3p20_pool20Part0388
    gPool3p20_pool20Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0397 : BasePool := (.leaf ⟨((-4131, 6120, 408), (-408,
    -765,
    7344), (6120, 4080, 765)), 0, 3, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0398 : BasePool := (.leaf ⟨((-4495,
    4930, -3190), (5626, 2465, -4118), (-1682, -4930, -5249)), 3, 3, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0399 : BasePool := (.node gPool3p20_pool20Part0397
    gPool3p20_pool20Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0400 : BasePool := (.leaf ⟨((-6641, -3190, -638), (638,
    145,
    -7366), (3190, -6670, 145)), 3, 2, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0401 : BasePool := (.leaf ⟨((-145,
    -6554, 3422), (-4930, -2465, -4930), (5510, -2378, -4321)), 3, 6, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0402 : BasePool := (.node gPool3p20_pool20Part0400
    gPool3p20_pool20Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0403 : BasePool := (.node gPool3p20_pool20Part0399
    gPool3p20_pool20Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0404 : BasePool := (.leaf ⟨((4495, -5510, -2030), (-2030,
    -3857, 5974), (-5510, -3074, -3857)), 1, 5, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0405 : BasePool := (.leaf ⟨((-2465, 4930, -4930), (6554,
    -145, -3422), (-2378, -5510, -4321)), 2, 3, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0406 : BasePool := (.node gPool3p20_pool20Part0404
    gPool3p20_pool20Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0407 : BasePool := (.leaf ⟨((2639, -6670, 1798), (-6902,
    -2465, 986), (-290, -2030, -7105)), 2, 3, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0408 : BasePool := (.leaf ⟨((-4031, 5510, -2842), (5858,
    4495, 406), (2030, -2030, -6815)), 4, 3, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0409 : BasePool := (.node gPool3p20_pool20Part0407
    gPool3p20_pool20Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0410 : BasePool := (.node gPool3p20_pool20Part0406
    gPool3p20_pool20Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0411 : BasePool := (.node gPool3p20_pool20Part0403
    gPool3p20_pool20Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0412 : BasePool := (.node gPool3p20_pool20Part0396
    gPool3p20_pool20Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0413 : BasePool := (.leaf ⟨((1711, -6902, 2030), (2030,
    2465, 6670), (-6902, -986,
    2465)), 2, 1, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0414 : BasePool := (.leaf ⟨((-4031, 2842, 5510), (2030,
    6815, -2030), (-5858, 406, -4495)),
    2, 1, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0415 : BasePool := (.node gPool3p20_pool20Part0413
    gPool3p20_pool20Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0416 : BasePool := (.leaf ⟨((6815, -2030, -2030), (406,
    -4495, 5858), (-2842, -5510,
    -4031)), 4, 2, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0417 : BasePool := (.leaf ⟨((-3103, 1450, -6554), (-6670,
    145, 3190), (754, 7250, 1247)),
    4, 2, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0418 : BasePool := (.node gPool3p20_pool20Part0416
    gPool3p20_pool20Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0419 : BasePool := (.node gPool3p20_pool20Part0415
    gPool3p20_pool20Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0420 : BasePool := (.leaf ⟨((-7105, -290, -2030), (-1798,
    -2639, 6670), (-986,
    6902, 2465)), 4, 1, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0421 : BasePool := (.leaf ⟨((-2205, 4080, -5760), (-2160,
    5355, 4620), (6720, 3060,
    -405)), 0, 0, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0422 : BasePool := (.node gPool3p20_pool20Part0420
    gPool3p20_pool20Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0423 : BasePool := (.leaf ⟨((-2805, 6120, -3060), (6840,
    2595, -1080), (180, -3240,
    -6645)), 0, 0, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0424 : BasePool := (.leaf ⟨((1995, -6840, 1980), (2520,
    -1245, -6840), (6660, 2520,
    1995)), 0, 0, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0425 : BasePool := (.node gPool3p20_pool20Part0423
    gPool3p20_pool20Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0426 : BasePool := (.node gPool3p20_pool20Part0422
    gPool3p20_pool20Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0427 : BasePool := (.node gPool3p20_pool20Part0419
    gPool3p20_pool20Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0428 : BasePool := (.leaf ⟨((6525, -2400, -2520), (0,
    5355,
    -5100), (3480, 4500, 4725)), 0, 0, 12, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0429 : BasePool := (.leaf ⟨((-6545, -1870, 2890), (-1870,
    -3281,
    -6358), (2890, -6358, 2431)), 3, 5, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0430 : BasePool := (.node gPool3p20_pool20Part0428
    gPool3p20_pool20Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0431 : BasePool := (.leaf ⟨((-6001, 170, -4318), (-4250,
    1105, 5950), (782, 7310, -799)), 1, 2, 0, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0432 : BasePool := (.leaf ⟨((-799, 4318, -5950), (-782,
    -6001,
    -4250), (-7310, 170, 1105)), 3, 1, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0433 : BasePool := (.node gPool3p20_pool20Part0431
    gPool3p20_pool20Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0434 : BasePool := (.node gPool3p20_pool20Part0430
    gPool3p20_pool20Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0435 : BasePool := (.leaf ⟨((-405, -6480, 3540), (240,
    -3555, -6480), (7380, -240, 405)), 0, 0, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0436 : BasePool := (.leaf ⟨((5185, 4930, 1870), (-4114,
    5423,
    -2890), (-3298, 986, 6545)), 1, 1, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0437 : BasePool := (.node gPool3p20_pool20Part0435
    gPool3p20_pool20Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0438 : BasePool := (.leaf ⟨((-1105, -5950, 4250), (2210,
    -4369,
    -5542), (6970, 442, 2431)), 1, 5, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0439 : BasePool := (.leaf ⟨((-6545, -238, -3434), (3230,
    -2975, -5950),
    (-1190, -6766, 2737)), 3, 5, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0440 : BasePool := (.node gPool3p20_pool20Part0438
    gPool3p20_pool20Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0441 : BasePool := (.node gPool3p20_pool20Part0437
    gPool3p20_pool20Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0442 : BasePool := (.node gPool3p20_pool20Part0434
    gPool3p20_pool20Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0443 : BasePool := (.node gPool3p20_pool20Part0427
    gPool3p20_pool20Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0444 : BasePool := (.node gPool3p20_pool20Part0412
    gPool3p20_pool20Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0445 : BasePool := (.leaf ⟨((4725,
    4500, 3480), (-5100, 5355, 0), (-2520, -2400, 6525)), 0, 0, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0446 : BasePool := (.leaf ⟨((3915, -5220,
    -3480), (1380, -3285, 6480), (-6120, -4080, -765)), 0, 0, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0447 : BasePool := (.node gPool3p20_pool20Part0445
    gPool3p20_pool20Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0448 : BasePool := (.leaf ⟨((4879,
    4522, 3230), (-4522, 5729, -1190), (-3230, -1190, 6545)), 2, 1, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0449 : BasePool := (.leaf ⟨((-5185, 4930,
    1870), (4318, 2465, 5474), (3026, 4930, -4607)), 4, 2, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0450 : BasePool := (.node gPool3p20_pool20Part0448
    gPool3p20_pool20Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0451 : BasePool := (.node gPool3p20_pool20Part0447
    gPool3p20_pool20Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0452 : BasePool := (.leaf ⟨((-4275,
    4500, 4020), (-5700, -1395, -4500), (-1980, -5700, 4275)), 0, 0, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0453 : BasePool := (.leaf ⟨((-405,
    3540, -6480), (7380, 405, -240), (240, -6480, -3555)), 0, 0, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0454 : BasePool := (.node gPool3p20_pool20Part0452
    gPool3p20_pool20Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0455 : BasePool := (.leaf ⟨((-4913,
    -5270, -1666), (-5066, 5185, -1462), (2210, 170, -7055)), 2, 3, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0456 : BasePool := (.leaf ⟨((2205, -2160,
    6720), (4080, -5355, -3060), (5760, 4620, -405)), 0, 0, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0457 : BasePool := (.node gPool3p20_pool20Part0455
    gPool3p20_pool20Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0458 : BasePool := (.node gPool3p20_pool20Part0454
    gPool3p20_pool20Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0459 : BasePool := (.node gPool3p20_pool20Part0451
    gPool3p20_pool20Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0460 : BasePool := (.leaf ⟨((-1055, 4930, -5410), (6070,
    -2465, -3430), (-4090, -4930, -3695)), 2, 0, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0461 : BasePool := (.leaf ⟨((3185, 230, 6670), (-6670,
    -145,
    3190), (230, -7390, 145)), 2, 0, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0462 : BasePool := (.node gPool3p20_pool20Part0460
    gPool3p20_pool20Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0463 : BasePool := (.leaf ⟨((7135, -1870, 530), (-1930,
    -7055, 1090), (230, -1190, -7295)), 4, 0, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0464 : BasePool := (.leaf ⟨((-5825, -4550, -230), (-2270,
    2575, 6550), (-3950, 5230, -3425)), 1, 0, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0465 : BasePool := (.node gPool3p20_pool20Part0463
    gPool3p20_pool20Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0466 : BasePool := (.node gPool3p20_pool20Part0462
    gPool3p20_pool20Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0467 : BasePool := (.leaf ⟨((-1055, 4030, -6110), (-2470,
    5615, 4130), (6890, 2630, 545)), 1, 0, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0468 : BasePool := (.leaf ⟨((5215, -4970, 1670), (4130,
    5345, 3010), (-3230, -1190, 6545)), 2, 0, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0469 : BasePool := (.node gPool3p20_pool20Part0467
    gPool3p20_pool20Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0470 : BasePool := (.leaf ⟨((-1855, 5930, -4010), (3730,
    -2735, -5770), (-6110, -3470, -2305)), 2, 0, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0471 : BasePool := (.leaf ⟨((-3505, 2690, -5930), (6490,
    895, -3430), (-530, -6830, -2785)), 2, 0, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0472 : BasePool := (.node gPool3p20_pool20Part0470
    gPool3p20_pool20Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0473 : BasePool := (.node gPool3p20_pool20Part0469
    gPool3p20_pool20Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0474 : BasePool := (.node gPool3p20_pool20Part0466
    gPool3p20_pool20Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0475 : BasePool := (.node gPool3p20_pool20Part0459
    gPool3p20_pool20Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0476 : BasePool := (.leaf ⟨((-2305, 3470, -6110), (5770,
    -2735, -3730), (-4010,
    -5930, -1855)), 2, 0, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0477 : BasePool := (.leaf ⟨((-2785, 530, -6830), (5930,
    -3505, -2690), (-3430,
    -6490, 895)), 2, 0, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0478 : BasePool := (.node gPool3p20_pool20Part0476
    gPool3p20_pool20Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0479 : BasePool := (.leaf ⟨((-5185, 170, -5270), (3470,
    -5455, -3590),
    (-3970, -4990, 3745)), 2, 0, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0480 : BasePool := (.leaf ⟨((-5615, -2630, -4030),
    (-4130,
    -545, 6110),
    (-2470, 6890, -1055)), 2, 0, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0481 : BasePool := (.node gPool3p20_pool20Part0479
    gPool3p20_pool20Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0482 : BasePool := (.node gPool3p20_pool20Part0478
    gPool3p20_pool20Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0483 : BasePool := (.leaf ⟨((2095, 1310, 6970), (1910,
    6895,
    -1870), (-6830, 2330, 1615)), 3, 0, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0484 : BasePool := (.leaf ⟨((-6785, -1870, -2270), (2570,
    -6545,
    -2290), (-1430, -2890, 6655)), 3, 0, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0485 : BasePool := (.node gPool3p20_pool20Part0483
    gPool3p20_pool20Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0486 : BasePool := (.leaf ⟨((545, 6970, -2410), (2030,
    -2465,
    -6670), (-7090, -170, -2095)), 3, 0, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0487 : BasePool := (.leaf ⟨((2255, -5570, 4310), (-4970,
    -4465,
    -3170), (4990, -1930, -5105)), 3, 0, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0488 : BasePool := (.node gPool3p20_pool20Part0486
    gPool3p20_pool20Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0489 : BasePool := (.node gPool3p20_pool20Part0485
    gPool3p20_pool20Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0490 : BasePool := (.node gPool3p20_pool20Part0482
    gPool3p20_pool20Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0491 : BasePool := (.leaf ⟨((5185, -5230,
    670), (170, 1105, 7310), (-5270, -5110, 895)), 3, 0, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0492 : BasePool := (.leaf ⟨((-6545, 2570, 2290),
    (-1870, -6785, 2270), (2890, 1430, 6655)), 3, 0, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0493 : BasePool := (.node gPool3p20_pool20Part0491
    gPool3p20_pool20Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0494 : BasePool := (.leaf ⟨((-1135, 4270,
    -5930), (-4730, 4145, 3890), (5570, 4390, 2095)), 4, 0, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0495 : BasePool := (.leaf ⟨((2095, -4390, 5570),
    (-3890, 4145, 4730), (-5930, -4270, -1135)), 4, 0, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0496 : BasePool := (.node gPool3p20_pool20Part0494
    gPool3p20_pool20Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0497 : BasePool := (.node gPool3p20_pool20Part0493
    gPool3p20_pool20Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0498 : BasePool := (.leaf ⟨((7055,
    1870, -1190), (-170, 4415, 5930), (2210, -5630, 4255)), 4, 0, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0499 : BasePool := (.leaf ⟨((7029, -1428,
    1800), (2028, 6579, -2700), (-1080, 3060, 6645)), 0, 1, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0500 : BasePool := (.node gPool3p20_pool20Part0498
    gPool3p20_pool20Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0501 : BasePool := (.leaf ⟨((7155, -1860,
    -180), (-1596, -6453, 3240), (-972, -3096, -6645)), 0, 1, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0502 : BasePool := (.leaf ⟨((-4149, -5832,
    -1860), (2232, 651, -7020), (5700, -4500, 1395)), 0, 1, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0503 : BasePool := (.node gPool3p20_pool20Part0501
    gPool3p20_pool20Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0504 : BasePool := (.node gPool3p20_pool20Part0500
    gPool3p20_pool20Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0505 : BasePool := (.node gPool3p20_pool20Part0497
    gPool3p20_pool20Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0506 : BasePool := (.node gPool3p20_pool20Part0490
    gPool3p20_pool20Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0507 : BasePool := (.node gPool3p20_pool20Part0475
    gPool3p20_pool20Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0508 : BasePool := (.node gPool3p20_pool20Part0444
    gPool3p20_pool20Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0509 : BasePool := (.node gPool3p20_pool20Part0381
    gPool3p20_pool20Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p20_pool20Part0510 : BasePool := (.node gPool3p20_pool20Part0254
    gPool3p20_pool20Part0509)

/-- Generated certificate root. -/
noncomputable def pool20 : BasePool := gPool3p20_pool20Part0510

theorem pool20_ok : poolValid 17 29 dirs17 dirs29 pool20 = true := by
  decide +kernel

end Sun273568.Quad.Geo3
