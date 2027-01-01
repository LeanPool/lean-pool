/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable3

/-! # Quad Geo Pool3p43 -/

@[expose] public section

namespace Sun273568.Quad.Geo3
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool43` for the quad geo pool3p43 case. -/
noncomputable abbrev gPool3p43_pool43Part0000 : BasePool := (.leaf ⟨((-3535, -1270, -6370),
    (-6154,
    2975, 2822), (2078, 6650, -2479)), 1, 3, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0001 : BasePool := (.leaf ⟨((-2767, 3950, 5606), (-6670,
    -145,
    -3190), (-1594, -6250, 3617)), 1, 3, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0002 : BasePool := (.node gPool3p43_pool43Part0000
    gPool3p43_pool43Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0003 : BasePool := (.leaf ⟨((2833, 5230, -4394), (-6830,
    2095, -1910), (-106, 4790, 5633)), 1, 3, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0004 : BasePool := (.leaf ⟨((-4495, 2030, 5510), (-4334,
    3535,
    -4838), (-3962, -6170, -959)), 1, 3, 14, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0005 : BasePool := (.node gPool3p43_pool43Part0003
    gPool3p43_pool43Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0006 : BasePool := (.node gPool3p43_pool43Part0002
    gPool3p43_pool43Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0007 : BasePool := (.leaf ⟨((-2975, 1270, -6650),
    (986, -7105, -1798), (-6698, -1610, 2689)), 1, 3, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0008 : BasePool := (.leaf ⟨((6433, -1694, -3230),
    (-1294, -7183, 1190), (-3410, -470, -6545)), 1, 4, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0009 : BasePool := (.node gPool3p43_pool43Part0007
    gPool3p43_pool43Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0010 : BasePool := (.leaf ⟨((2305, -890, 6970),
    (6662, 2609, -1870), (-2234, 6862, 1615)), 1, 4, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0011 : BasePool := (.leaf ⟨((-65, 2470, 6970), (3142,
    6319, -2210), (-6694, 2942, -1105)), 1, 4, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0012 : BasePool := (.node gPool3p43_pool43Part0010
    gPool3p43_pool43Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0013 : BasePool := (.node gPool3p43_pool43Part0009
    gPool3p43_pool43Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0014 : BasePool := (.node gPool3p43_pool43Part0006
    gPool3p43_pool43Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0015 : BasePool := (.leaf ⟨((-3775,
    4250, 4730), (6358, 2431, 2890), (106, 5542, -4895)), 1, 4, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0016 : BasePool := (.leaf ⟨((-3103, -5746,
    3470), (-754, 4097, 6110), (-6670, 2210, -2305)), 1, 4, 2, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0017 : BasePool := (.node gPool3p43_pool43Part0015
    gPool3p43_pool43Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0018 : BasePool := (.leaf ⟨((-4223, 3214,
    -5150), (5714, 4223, -2050), (2050, -5150, -4895)), 1, 4, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0019 : BasePool := (.leaf ⟨((-3551, 5518,
    -3410), (3410, 4895, 4370), (5518, 526, -4895)), 1, 4, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0020 : BasePool := (.node gPool3p43_pool43Part0018
    gPool3p43_pool43Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0021 : BasePool := (.node gPool3p43_pool43Part0017
    gPool3p43_pool43Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0022 : BasePool := (.leaf ⟨((1297,
    1654, 7090), (-6154, 4097, 170), (-3890, -5930, 2095)), 1, 4, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0023 : BasePool := (.leaf ⟨((1343, -2074,
    -6970), (-2326, 6593, -2410), (6890, 2630, 545)), 1, 4, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0024 : BasePool := (.node gPool3p43_pool43Part0022
    gPool3p43_pool43Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0025 : BasePool := (.leaf ⟨((-145, -2290,
    -7030), (-638, 7009, -2270), (7366, 562, -335)), 1, 4, 15, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0026 : BasePool := (.leaf ⟨((-2431, -442, -6970),
    (2890, 6655, -1430), (6358, -3194, -2015)), 1, 4, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0027 : BasePool := (.node gPool3p43_pool43Part0025
    gPool3p43_pool43Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0028 : BasePool := (.node gPool3p43_pool43Part0024
    gPool3p43_pool43Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0029 : BasePool := (.node gPool3p43_pool43Part0021
    gPool3p43_pool43Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0030 : BasePool := (.node gPool3p43_pool43Part0014
    gPool3p43_pool43Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0031 : BasePool := (.leaf ⟨((2975, -2650, 6230), (-6698,
    -161, 3130), (-986, -6902, -2465)), 1, 4, 18, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0032 : BasePool := (.leaf ⟨((-6385, -3598, 986), (2030,
    -1711, 6902), (-3130, 6230, 2465)), 1, 5, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0033 : BasePool := (.node gPool3p43_pool43Part0031
    gPool3p43_pool43Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0034 : BasePool := (.leaf ⟨((3425, 5102, -4114), (3950,
    -5311, -3298), (-5230, -670, -5185)), 1, 5, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0035 : BasePool := (.leaf ⟨((145, -7250, 1450), (590,
    1457,
    7226), (-7370, -26, 607)), 1, 5, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0036 : BasePool := (.node gPool3p43_pool43Part0034
    gPool3p43_pool43Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0037 : BasePool := (.node gPool3p43_pool43Part0033
    gPool3p43_pool43Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0038 : BasePool := (.leaf ⟨((-895, -7078, 1946), (-6490,
    1679, 3122), (-3430, -1330, -6415)), 1, 5, 14,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0039 : BasePool := (.leaf ⟨((-5215, -5242, -106), (1670,
    -1519, -7042), (4970, -4990, 2255)), 1, 5, 16, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0040 : BasePool := (.node gPool3p43_pool43Part0038
    gPool3p43_pool43Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0041 : BasePool := (.leaf ⟨((-5185, 3674, 3782), (170,
    -5185, 5270), (5270, 3782, 3551)), 1, 5, 18, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0042 : BasePool := (.leaf ⟨((145, -5510, 4930), (6250,
    -2543, -3026), (3950, 4226, 4607)), 1, 6, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0043 : BasePool := (.node gPool3p43_pool43Part0041
    gPool3p43_pool43Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0044 : BasePool := (.node gPool3p43_pool43Part0040
    gPool3p43_pool43Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0045 : BasePool := (.node gPool3p43_pool43Part0037
    gPool3p43_pool43Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0046 : BasePool := (.leaf ⟨((625, -7358, 394), (-5150,
    -719,
    -5258), (5270, 170, -5185)), 1,
    6, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0047 : BasePool := (.leaf ⟨((1135, 1618, 7126), (-4270,
    5999, -682), (-5930, -4010, 1855)), 1, 6, 5,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0048 : BasePool := (.node gPool3p43_pool43Part0046
    gPool3p43_pool43Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0049 : BasePool := (.leaf ⟨((-3905, -4370, 4510), (-4930,
    5423, 986), (-3890, -2486, -5777)), 1, 6,
    9, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0050 : BasePool := (.leaf ⟨((6335, -1366, -3562), (1670,
    -5215, 4970), (-3430, -5062, -4159)), 1, 6, 11,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0051 : BasePool := (.node gPool3p43_pool43Part0049
    gPool3p43_pool43Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0052 : BasePool := (.node gPool3p43_pool43Part0048
    gPool3p43_pool43Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0053 : BasePool := (.leaf ⟨((6815, -406, -2842), (70,
    -7295,
    1210), (-2870, -1142, -6719)),
    1, 6, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0054 : BasePool := (.leaf ⟨((-545, -4130, -6110), (7090,
    1393, -1574), (2030, -5974, 3857)), 1, 6,
    14, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0055 : BasePool := (.node gPool3p43_pool43Part0053
    gPool3p43_pool43Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0056 : BasePool := (.leaf ⟨((4655, 4994, -2842), (-1630,
    4655, 5510), (5510, -2842, 4031)), 1,
    6, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0057 : BasePool := (.leaf ⟨((-3505, -6490, -530), (-6358,
    3281, 1870), (-1406, 1342, -7135)), 2, 1, 9,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0058 : BasePool := (.node gPool3p43_pool43Part0056
    gPool3p43_pool43Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0059 : BasePool := (.node gPool3p43_pool43Part0055
    gPool3p43_pool43Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0060 : BasePool := (.node gPool3p43_pool43Part0052
    gPool3p43_pool43Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0061 : BasePool := (.node gPool3p43_pool43Part0045
    gPool3p43_pool43Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0062 : BasePool := (.node gPool3p43_pool43Part0030
    gPool3p43_pool43Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0063 : BasePool := (.leaf ⟨((-385, 3170, 6670), (-6178,
    3521,
    -2030), (-4046, -5678, 2465)), 2, 1, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0064 : BasePool := (.leaf ⟨((527, 986, -7310), (-7286,
    -1073, -670),
    (-1150, 7250, 895)), 2, 1, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0065 : BasePool := (.node gPool3p43_pool43Part0063
    gPool3p43_pool43Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0066 : BasePool := (.leaf ⟨((4607, 926, 5710), (3026,
    -6607,
    -1370),
    (4930, 3190, -4495)), 2, 1, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0067 : BasePool := (.leaf ⟨((769, 4930, -5458), (-6242,
    -2465, -3106),
    (-3890, 4930, 3905)), 2, 2, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0068 : BasePool := (.node gPool3p43_pool43Part0066
    gPool3p43_pool43Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0069 : BasePool := (.node gPool3p43_pool43Part0065
    gPool3p43_pool43Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0070 : BasePool := (.leaf ⟨((-65, 6970, -2470), (-6694,
    -1105,
    -2942), (-3142, 2210, 6319)), 2, 2, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0071 : BasePool := (.leaf ⟨((785, 6770, -2870), (-1666,
    2975, 6562),
    (7162, -50, 1841)), 2, 2, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0072 : BasePool := (.node gPool3p43_pool43Part0070
    gPool3p43_pool43Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0073 : BasePool := (.leaf ⟨((-5311, 3950, 3298), (5102,
    3425, 4114),
    (670, 5230, -5185)), 2, 3, 4, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0074 : BasePool := (.leaf ⟨((-1183, 290, 7294), (-2050,
    -7105, -50), (7006,
    -2030, 1217)), 2, 3, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0075 : BasePool := (.node gPool3p43_pool43Part0073
    gPool3p43_pool43Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0076 : BasePool := (.node gPool3p43_pool43Part0072
    gPool3p43_pool43Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0077 : BasePool := (.node gPool3p43_pool43Part0069
    gPool3p43_pool43Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0078 : BasePool := (.leaf ⟨((-895, 6830, -2690), (3134,
    -2095, -6362), (-6638, -1910, -2641)), 2, 3, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0079 : BasePool := (.leaf ⟨((-3023, -4730, 4814), (5350,
    -4895, -1450), (4114, 2890, 5423)), 2, 3, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0080 : BasePool := (.node gPool3p43_pool43Part0078
    gPool3p43_pool43Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0081 : BasePool := (.leaf ⟨((-2305, 3470, -6110), (-254,
    6385, 3722), (7022, 1370, -1871)), 2, 3, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0082 : BasePool := (.leaf ⟨((5137, 3430, -4066), (-2890,
    6545,
    1870), (4466, 290, 5887)), 2, 3, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0083 : BasePool := (.node gPool3p43_pool43Part0081
    gPool3p43_pool43Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0084 : BasePool := (.node gPool3p43_pool43Part0080
    gPool3p43_pool43Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0085 : BasePool := (.leaf ⟨((929, -1930, 7078), (5878,
    4465, 446), (-4390, 5570, 2095)), 2, 3, 10, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0086 : BasePool := (.leaf ⟨((5185, 1870, -4930), (-974,
    7135,
    1682), (5182, -530, 5249)), 2, 3, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0087 : BasePool := (.node gPool3p43_pool43Part0085
    gPool3p43_pool43Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0088 : BasePool := (.leaf ⟨((4223, -2050, -5714), (5150,
    4895,
    2050), (3214, -5150, 4223)), 2, 3, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0089 : BasePool := (.leaf ⟨((-1679, 1330, -7078), (3122,
    -6415,
    -1946), (-6490, -3430, 895)), 2, 3, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0090 : BasePool := (.node gPool3p43_pool43Part0088
    gPool3p43_pool43Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0091 : BasePool := (.node gPool3p43_pool43Part0087
    gPool3p43_pool43Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0092 : BasePool := (.node gPool3p43_pool43Part0084
    gPool3p43_pool43Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0093 : BasePool := (.node gPool3p43_pool43Part0077
    gPool3p43_pool43Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0094 : BasePool := (.leaf ⟨((-4927,
    3590, 4186), (4250, -1105, 5950), (3514, 6370, -1327)), 2, 3, 12, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0095 : BasePool := (.leaf ⟨((-4369, 2210,
    5542), (5042, -2305, 4894), (3190, 6670, -145)), 2, 3, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0096 : BasePool := (.node gPool3p43_pool43Part0094
    gPool3p43_pool43Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0097 : BasePool := (.leaf ⟨((385, -470,
    7370), (-3434, -6545, -238), (6538, -3410, -559)), 2, 3, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0098 : BasePool := (.leaf ⟨((-2239, -6550,
    2602), (502, 2575, 6914), (-7030, 2270, -335)), 2, 3, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0099 : BasePool := (.node gPool3p43_pool43Part0097
    gPool3p43_pool43Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0100 : BasePool := (.node gPool3p43_pool43Part0096
    gPool3p43_pool43Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0101 : BasePool := (.leaf ⟨((-3425, -230, -6550), (-6554,
    145, 3422), (22, 7390, -271)), 2, 3, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0102 : BasePool := (.leaf ⟨((-1855,
    -4570, -5510), (4406, -5215, 2842), (-5642, -2570, 4031)), 2, 3, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0103 : BasePool := (.node gPool3p43_pool43Part0101
    gPool3p43_pool43Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0104 : BasePool := (.leaf ⟨((-1297, 5150, 5146), (3170,
    5105, -4310), (-6554, 1450, -3103)), 2, 3, 15, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0105 : BasePool := (.leaf ⟨((3103, 5350, -4054), (1450,
    -4895, -5350), (-6554, 1450, -3103)), 2, 3, 15, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0106 : BasePool := (.node gPool3p43_pool43Part0104
    gPool3p43_pool43Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0107 : BasePool := (.node gPool3p43_pool43Part0103
    gPool3p43_pool43Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0108 : BasePool := (.node gPool3p43_pool43Part0100
    gPool3p43_pool43Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0109 : BasePool := (.leaf ⟨((1793, -7174, 70), (5174,
    1343,
    5110), (-4970, -1190, 5345)), 2, 4, 2,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0110 : BasePool := (.leaf ⟨((2479, -2822, -6370), (-6650,
    -2975, -1270), (-2078, 6154, -3535)), 2, 4, 3,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0111 : BasePool := (.node gPool3p43_pool43Part0109
    gPool3p43_pool43Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0112 : BasePool := (.leaf ⟨((-1, 1118, -7310), (-7310,
    1105,
    170), (1118, 7226, 1105)), 2, 4, 4,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0113 : BasePool := (.leaf ⟨((4031, 1742, 5950), (2030,
    6335,
    -3230), (-5858, 3394, 2975)), 2, 4, 4, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0114 : BasePool := (.node gPool3p43_pool43Part0112
    gPool3p43_pool43Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0115 : BasePool := (.node gPool3p43_pool43Part0111
    gPool3p43_pool43Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0116 : BasePool := (.leaf ⟨((1745, -5410, -4730), (-6862,
    191, -2750), (2134, 5038, -4975)), 2, 4,
    5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0117 : BasePool := (.leaf ⟨((-5441, -4262, 2630), (4790,
    -3295, 4570), (-1462, 5066, 5185)), 2, 4, 6,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0118 : BasePool := (.node gPool3p43_pool43Part0116
    gPool3p43_pool43Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0119 : BasePool := (.leaf ⟨((-1265, 6070, -4030), (2042,
    -3631, -6110), (-6994, -2158, -1055)), 2, 4,
    6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0120 : BasePool := (.leaf ⟨((-2623, -4786, 4990), (6914,
    -1777, 1930), (-50, 5350, 5105)), 2, 4, 6,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0121 : BasePool := (.node gPool3p43_pool43Part0119
    gPool3p43_pool43Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0122 : BasePool := (.node gPool3p43_pool43Part0118
    gPool3p43_pool43Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0123 : BasePool := (.node gPool3p43_pool43Part0115
    gPool3p43_pool43Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0124 : BasePool := (.node gPool3p43_pool43Part0108
    gPool3p43_pool43Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0125 : BasePool := (.node gPool3p43_pool43Part0093
    gPool3p43_pool43Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0126 : BasePool := (.node gPool3p43_pool43Part0062
    gPool3p43_pool43Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0127 : BasePool := (.leaf ⟨((3505, 5710, -3130), (-6082,
    1601, -3890), (-2326, 4418, 5455)), 2, 4, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0128 : BasePool := (.leaf ⟨((-545, -6890, 2630), (362,
    2609,
    6910), (-7366, 638, 145)), 2, 4, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0129 : BasePool := (.node gPool3p43_pool43Part0127
    gPool3p43_pool43Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0130 : BasePool := (.leaf ⟨((1343, -2074, 6970), (4426,
    5857,
    890), (-5770, 4010, 2305)), 2, 4, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0131 : BasePool := (.leaf ⟨((-4319, -5858, 1310), (5390,
    -4495, -2330),
    (2642, -406, 6895)), 2, 4, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0132 : BasePool := (.node gPool3p43_pool43Part0130
    gPool3p43_pool43Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0133 : BasePool := (.node gPool3p43_pool43Part0129
    gPool3p43_pool43Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0134 : BasePool := (.leaf ⟨((6545, 1190, -3230), (3142,
    769,
    6650), (1406, -7258, 175)), 2, 4, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0135 : BasePool := (.leaf ⟨((3295, -5066, 4262), (4570,
    5185, 2630),
    (-4790, 1462, 5441)), 2, 5, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0136 : BasePool := (.node gPool3p43_pool43Part0134
    gPool3p43_pool43Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0137 : BasePool := (.leaf ⟨((-7295, -926, 782), (670,
    895,
    7310),
    (-1010, 7282, -799)), 2, 5, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0138 : BasePool := (.leaf ⟨((-5105, -4310, 3170), (-1450,
    -3103, -6554),
    (5150, -5146, 1297)), 2, 5, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0139 : BasePool := (.node gPool3p43_pool43Part0137
    gPool3p43_pool43Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0140 : BasePool := (.node gPool3p43_pool43Part0136
    gPool3p43_pool43Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0141 : BasePool := (.node gPool3p43_pool43Part0133
    gPool3p43_pool43Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0142 : BasePool := (.leaf ⟨((-1615, -2686, -6698),
    (-6830, 2785, 530), (2330, 6302, -3089)), 2, 5, 6, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0143 : BasePool := (.leaf ⟨((-2465, -5678, 4046), (-6670,
    671, -3122), (2030, -4690, -5345)), 2, 5, 10, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0144 : BasePool := (.node gPool3p43_pool43Part0142
    gPool3p43_pool43Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0145 : BasePool := (.leaf ⟨((895, 6250, -3850),
    (-5270, 3247, 4046), (5110, 2254, 4847)), 2, 5, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0146 : BasePool := (.leaf ⟨((-2465, 4318, 5474), (-2030,
    -5999, 3818), (6670, -230, 3185)), 2, 5, 15, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0147 : BasePool := (.node gPool3p43_pool43Part0145
    gPool3p43_pool43Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0148 : BasePool := (.node gPool3p43_pool43Part0144
    gPool3p43_pool43Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0149 : BasePool := (.leaf ⟨((-4495, -406,
    -5858), (-5270, -2975, 4250), (-2590, 6758, 1519)), 2, 5, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0150 : BasePool := (.leaf ⟨((7105, 1450,
    -1450), (-1670, 1057, -7126), (-1190, 7174, 1343)), 2, 6, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0151 : BasePool := (.node gPool3p43_pool43Part0149
    gPool3p43_pool43Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0152 : BasePool := (.leaf ⟨((2735,
    6854, 478), (-5930, 2095, 3890), (3470, -1822, 6271)), 2, 6, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0153 : BasePool := (.leaf ⟨((1105, -950,
    7250), (-6970, -2353, 754), (2210, -6946, -1247)), 2, 6, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0154 : BasePool := (.node gPool3p43_pool43Part0152
    gPool3p43_pool43Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0155 : BasePool := (.node gPool3p43_pool43Part0151
    gPool3p43_pool43Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0156 : BasePool := (.node gPool3p43_pool43Part0148
    gPool3p43_pool43Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0157 : BasePool := (.node gPool3p43_pool43Part0141
    gPool3p43_pool43Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0158 : BasePool := (.leaf ⟨((-1025, -5950, 4270), (-6818,
    -799, -2750), (2674, -4318, -5375)), 3, 1, 2,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0159 : BasePool := (.leaf ⟨((2191, -1462, 6910), (1190,
    -7055, -1870), (6962, 1666, -1855)), 3, 1, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0160 : BasePool := (.node gPool3p43_pool43Part0158
    gPool3p43_pool43Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0161 : BasePool := (.leaf ⟨((-1393, -1274, -7150),
    (-3926,
    6257, -350), (6110, 3730, -1855)), 3, 1, 12,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0162 : BasePool := (.leaf ⟨((-4097, 4454, -4250), (-3046,
    -5903, -3250), (-5350, -50, 5105)), 3, 1, 15,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0163 : BasePool := (.node gPool3p43_pool43Part0161
    gPool3p43_pool43Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0164 : BasePool := (.node gPool3p43_pool43Part0160
    gPool3p43_pool43Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0165 : BasePool := (.leaf ⟨((2767, 1490, 6694), (6770,
    -1745, -2410), (1094, 7030, -2017)),
    3, 3, 9, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0166 : BasePool := (.leaf ⟨((-6319, 2470, 2942), (-3142,
    -65, -6694), (-2210, -6970, 1105)), 3, 3,
    12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0167 : BasePool := (.node gPool3p43_pool43Part0165
    gPool3p43_pool43Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0168 : BasePool := (.leaf ⟨((-1679, 4790, -5378), (-6022,
    2095, 3746), (3950, 5230, 3425)), 3,
    3, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0169 : BasePool := (.leaf ⟨((4783, -3970, 4006), (5410,
    1745, -4730), (1594, 5990, 4033)), 3, 3, 16,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0170 : BasePool := (.node gPool3p43_pool43Part0168
    gPool3p43_pool43Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0171 : BasePool := (.node gPool3p43_pool43Part0167
    gPool3p43_pool43Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0172 : BasePool := (.node gPool3p43_pool43Part0164
    gPool3p43_pool43Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0173 : BasePool := (.leaf ⟨((-1327, 4186, -5950), (3514,
    -4927, -4250), (-6370,
    -3590, -1105)), 3, 4, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0174 : BasePool := (.leaf ⟨((2465, -170, -6970), (-4118,
    -6001, -1310), (-5626,
    4318, -2095)), 3, 4, 2, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0175 : BasePool := (.node gPool3p43_pool43Part0173
    gPool3p43_pool43Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0176 : BasePool := (.leaf ⟨((6545, 2890, -1870), (2422,
    -6721, -1910),
    (-2446, 1078, -6895)), 3, 4, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0177 : BasePool := (.leaf ⟨((3137, -4466, -4990), (2066,
    5887, -3970), (6370,
    290, 3745)), 3, 4, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0178 : BasePool := (.node gPool3p43_pool43Part0176
    gPool3p43_pool43Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0179 : BasePool := (.node gPool3p43_pool43Part0175
    gPool3p43_pool43Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0180 : BasePool := (.leaf ⟨((-5249, -4618, 2410), (-3190,
    145, -6670),
    (4118, -5774, -2095)), 3, 4, 10, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0181 : BasePool := (.leaf ⟨((3631, 5042, -4010), (50,
    -4625,
    -5770),
    (-6442, 2806, -2305)), 3, 4, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0182 : BasePool := (.node gPool3p43_pool43Part0180
    gPool3p43_pool43Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0183 : BasePool := (.leaf ⟨((-847, -7154, 1670), (6754,
    -97,
    3010),
    (-2890, 1870, 6545)), 3, 4, 12, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0184 : BasePool := (.leaf ⟨((-2305, -6110, 3470), (-7022,
    1871, -1370),
    (254, -3722, -6385)), 3, 4, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0185 : BasePool := (.node gPool3p43_pool43Part0183
    gPool3p43_pool43Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0186 : BasePool := (.node gPool3p43_pool43Part0182
    gPool3p43_pool43Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0187 : BasePool := (.node gPool3p43_pool43Part0179
    gPool3p43_pool43Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0188 : BasePool := (.node gPool3p43_pool43Part0172
    gPool3p43_pool43Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0189 : BasePool := (.node gPool3p43_pool43Part0157
    gPool3p43_pool43Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0190 : BasePool := (.leaf ⟨((4417,
    -106, -5930), (5306, -3233, 4010), (-2650, -6650, -1855)), 3, 4, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0191 : BasePool := (.leaf ⟨((-3425,
    -6550, -230), (22, -271, 7390), (-6554, 3422, 145)), 3, 4, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0192 : BasePool := (.node gPool3p43_pool43Part0190
    gPool3p43_pool43Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0193 : BasePool := (.leaf ⟨((4913,
    -434, 5510), (-1666, 6913, 2030), (-5270, -2590, 4495)), 3, 4, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0194 : BasePool := (.leaf ⟨((2975, 5650,
    -3730), (238, -4159, -6110), (-6766, 2338, -1855)), 3, 4, 17, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0195 : BasePool := (.node gPool3p43_pool43Part0193
    gPool3p43_pool43Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0196 : BasePool := (.node gPool3p43_pool43Part0192
    gPool3p43_pool43Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0197 : BasePool := (.leaf ⟨((2465, -986, 6902), (-3130,
    6385, 2030), (-6230, -3598, 1711)), 3, 5, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0198 : BasePool := (.leaf ⟨((2255,
    2578, 6554), (-1010, 6929, -2378), (-6970, -170, 2465)), 3, 5, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0199 : BasePool := (.node gPool3p43_pool43Part0197
    gPool3p43_pool43Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0200 : BasePool := (.leaf ⟨((3695,
    -1490, 6230), (5410, 4577, -2114), (-3430, 5614, 3377)), 3, 5, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0201 : BasePool := (.leaf ⟨((-175, -1406,
    -7258), (3230, -6545, 1190), (-6650, -3142, 769)), 3, 5, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0202 : BasePool := (.node gPool3p43_pool43Part0200
    gPool3p43_pool43Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0203 : BasePool := (.node gPool3p43_pool43Part0199
    gPool3p43_pool43Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0204 : BasePool := (.node gPool3p43_pool43Part0196
    gPool3p43_pool43Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0205 : BasePool := (.leaf ⟨((2735, -2378, 6446), (5930,
    4321, -922), (-3470, 5510, 3505)), 3, 5, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0206 : BasePool := (.leaf ⟨((2975, -2282, 6374), (4250,
    6049, 182), (-5270, 3590, 3745)), 3, 5, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0207 : BasePool := (.node gPool3p43_pool43Part0205
    gPool3p43_pool43Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0208 : BasePool := (.leaf ⟨((2465, 898, 6914), (4930,
    4961,
    -2402), (-4930, 5410, 1055)), 3, 5, 17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0209 : BasePool := (.leaf ⟨((3905,
    -3890, -4930), (-4510, -5777, 986), (-4370, 2486, -5423)), 3, 6, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0210 : BasePool := (.node gPool3p43_pool43Part0208
    gPool3p43_pool43Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0211 : BasePool := (.node gPool3p43_pool43Part0207
    gPool3p43_pool43Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0212 : BasePool := (.leaf ⟨((625, 1682, 7174), (5150,
    -5249,
    782), (5270, 4930, -1615)), 3, 6, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0213 : BasePool := (.leaf ⟨((145,
    6050, -4250), (-4930, 3247, 4454), (5510, 2746, 4097)), 3, 6, 1, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0214 : BasePool := (.node gPool3p43_pool43Part0212
    gPool3p43_pool43Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0215 : BasePool := (.leaf ⟨((785,
    6358, -3694), (-4730, 3281, 4642), (5630, 1870, 4415)), 3, 6, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0216 : BasePool := (.leaf ⟨((-6545, -2890,
    1870), (-1670, -847, -7154), (3010, -6754, 97)), 3, 6, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0217 : BasePool := (.node gPool3p43_pool43Part0215
    gPool3p43_pool43Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0218 : BasePool := (.node gPool3p43_pool43Part0214
    gPool3p43_pool43Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0219 : BasePool := (.node gPool3p43_pool43Part0211
    gPool3p43_pool43Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0220 : BasePool := (.node gPool3p43_pool43Part0204
    gPool3p43_pool43Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0221 : BasePool := (.leaf ⟨((-2255, -982, -6974), (-4310,
    -5599, 2182), (-5570, 4730, 1135)), 3, 6, 6, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0222 : BasePool := (.leaf ⟨((-1105, 4522, -5746), (7190,
    1729, -22), (1330, -5590, -4655)), 3, 6, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0223 : BasePool := (.node gPool3p43_pool43Part0221
    gPool3p43_pool43Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0224 : BasePool := (.leaf ⟨((-2975, 986, -6698), (-1270,
    7105, 1610), (6650, 1798, -2689)), 3, 6, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0225 : BasePool := (.leaf ⟨((1025, 2674, 6818), (4270,
    5375,
    -2750), (-5950, 4318, -799)), 3, 6, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0226 : BasePool := (.node gPool3p43_pool43Part0224
    gPool3p43_pool43Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0227 : BasePool := (.node gPool3p43_pool43Part0223
    gPool3p43_pool43Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0228 : BasePool := (.leaf ⟨((1105, 6530, -3290), (5950,
    -2737, -3434), (-4250, -2134, -5663)), 3, 6, 18,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0229 : BasePool := (.leaf ⟨((-2015, -6970, 1430), (-6358,
    2431, 2890), (-3194, -442, -6655)), 4, 1, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0230 : BasePool := (.node gPool3p43_pool43Part0228
    gPool3p43_pool43Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0231 : BasePool := (.leaf ⟨((-4159, 2338, 5650), (6110,
    1855, 3730), (-238, 6766, -2975)), 4, 1, 9, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0232 : BasePool := (.leaf ⟨((4561, -4102, 4130), (-3290,
    -6145, -2470), (4802, -314, -5615)), 4, 1, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0233 : BasePool := (.node gPool3p43_pool43Part0231
    gPool3p43_pool43Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0234 : BasePool := (.node gPool3p43_pool43Part0230
    gPool3p43_pool43Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0235 : BasePool := (.node gPool3p43_pool43Part0227
    gPool3p43_pool43Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0236 : BasePool := (.leaf ⟨((2465, -2030, 6670), (-5678,
    3521, 3170), (-4046, -6178, -385)),
    4, 1, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0237 : BasePool := (.leaf ⟨((-7135, -530, 1870), (-1406,
    -3505, -6358), (1342, -6490, 3281)), 4,
    2, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0238 : BasePool := (.node gPool3p43_pool43Part0236
    gPool3p43_pool43Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0239 : BasePool := (.leaf ⟨((1153, -4510, -5746), (-5630,
    -4255, 2210), (-4654, 4030, -4097)),
    4, 2, 1, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0240 : BasePool := (.leaf ⟨((7297, 1190, -154), (1190,
    -7055, 1870), (154, -1870, -7153)), 4, 2, 3,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0241 : BasePool := (.node gPool3p43_pool43Part0239
    gPool3p43_pool43Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0242 : BasePool := (.node gPool3p43_pool43Part0238
    gPool3p43_pool43Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0243 : BasePool := (.leaf ⟨((-3199, 2650, 6118), (5018,
    5425, 274), (-4390, 4270, -4145)),
    4, 2, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0244 : BasePool := (.leaf ⟨((1745, -4730, 5410), (2134,
    -4975, -5038), (6862, 2750, 191)), 4, 2, 6,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0245 : BasePool := (.node gPool3p43_pool43Part0243
    gPool3p43_pool43Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0246 : BasePool := (.leaf ⟨((2641, 1910, 6638), (6362,
    2095,
    -3134), (-2690, 6830, -895)), 4, 2, 12,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0247 : BasePool := (.leaf ⟨((-6271, -3470, 1822), (-478,
    -2735, -6854), (3890, -5930, 2095)), 4, 2, 13,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0248 : BasePool := (.node gPool3p43_pool43Part0246
    gPool3p43_pool43Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0249 : BasePool := (.node gPool3p43_pool43Part0245
    gPool3p43_pool43Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0250 : BasePool := (.node gPool3p43_pool43Part0242
    gPool3p43_pool43Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0251 : BasePool := (.node gPool3p43_pool43Part0235
    gPool3p43_pool43Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0252 : BasePool := (.node gPool3p43_pool43Part0220
    gPool3p43_pool43Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0253 : BasePool := (.node gPool3p43_pool43Part0189
    gPool3p43_pool43Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0254 : BasePool := (.node gPool3p43_pool43Part0126
    gPool3p43_pool43Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0255 : BasePool := (.leaf ⟨((1343, -1190, 7174),
    (5110, 5345, -70), (-5174, 4970, 1793)), 4, 2, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0256 : BasePool := (.leaf ⟨((2513, -5930, 3634), (1610,
    4255, 5830), (-6766, -1190, 2737)), 4, 2, 14, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0257 : BasePool := (.node gPool3p43_pool43Part0255
    gPool3p43_pool43Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0258 : BasePool := (.leaf ⟨((-161, -3130, 6698),
    (-6902, 2465, 986), (-2650, -6230, -2975)), 4, 3, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0259 : BasePool := (.leaf ⟨((-271, 6550, -3422), (22,
    3425, 6554), (7390, 230, -145)), 4, 3, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0260 : BasePool := (.node gPool3p43_pool43Part0258
    gPool3p43_pool43Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0261 : BasePool := (.node gPool3p43_pool43Part0257
    gPool3p43_pool43Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0262 : BasePool := (.leaf ⟨((6385, -70, -3730),
    (2534, -5345, 4438), (-2738, -5110, -4591)), 4, 3, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0263 : BasePool := (.leaf ⟨((-5329, -230, 5122),
    (-1178, -7135, -1546), (4990, -1930, 5105)), 4, 3, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0264 : BasePool := (.node gPool3p43_pool43Part0262
    gPool3p43_pool43Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0265 : BasePool := (.leaf ⟨((1121, 7090,
    -1778), (-7022, 545, -2254), (-2030, 2030, 6815)), 4, 3, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0266 : BasePool := (.leaf ⟨((-1489, -5510,
    4702), (6998, 145, 2386), (-1870, 4930, 5185)), 4, 3, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0267 : BasePool := (.node gPool3p43_pool43Part0265
    gPool3p43_pool43Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0268 : BasePool := (.node gPool3p43_pool43Part0264
    gPool3p43_pool43Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0269 : BasePool := (.node gPool3p43_pool43Part0261
    gPool3p43_pool43Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0270 : BasePool := (.leaf ⟨((3137, 6370, -2066), (-4990,
    3745, 3970), (4466, -290, 5887)), 4, 3, 16, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0271 : BasePool := (.leaf ⟨((-1073, -4570, 5714), (5510,
    3295, 3670), (-4814, 4790, 2927)), 4, 3, 16, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0272 : BasePool := (.node gPool3p43_pool43Part0270
    gPool3p43_pool43Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0273 : BasePool := (.leaf ⟨((799, 1010, -7282), (-782,
    7295,
    926), (7310, 670, 895)), 4, 3, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0274 : BasePool := (.leaf ⟨((-3679, 4522, -4550), (-5110,
    1105, 5230), (3878, 5746, 2575)), 4, 4, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0275 : BasePool := (.node gPool3p43_pool43Part0273
    gPool3p43_pool43Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0276 : BasePool := (.node gPool3p43_pool43Part0272
    gPool3p43_pool43Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0277 : BasePool := (.leaf ⟨((5263, 5066, -1150), (3866,
    -4913, -3950), (-3470, 2210, -6145)), 4, 4, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0278 : BasePool := (.leaf ⟨((-2353, 754, 6970), (6946,
    1247,
    2210), (-950, 7250, -1105)), 4, 4, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0279 : BasePool := (.node gPool3p43_pool43Part0277
    gPool3p43_pool43Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0280 : BasePool := (.leaf ⟨((65, -3470, -6530), (7058,
    -1919, 1090), (-2206, -6242, 3295)), 4, 4, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0281 : BasePool := (.leaf ⟨((-4625, 50, -5770), (-1282,
    7201, 1090), (5626, 1682, -4495)), 4, 4, 12, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0282 : BasePool := (.node gPool3p43_pool43Part0280
    gPool3p43_pool43Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0283 : BasePool := (.node gPool3p43_pool43Part0279
    gPool3p43_pool43Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0284 : BasePool := (.node gPool3p43_pool43Part0276
    gPool3p43_pool43Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0285 : BasePool := (.node gPool3p43_pool43Part0269
    gPool3p43_pool43Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0286 : BasePool := (.leaf ⟨((-2639, -1798, -6670), (4970,
    4465, -3170), (4798, -5614,
    -385)), 4, 4, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0287 : BasePool := (.leaf ⟨((-5599, -2918, 3850), (1190,
    -6545, -3230), (4682, -1826,
    5425)), 4, 4, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0288 : BasePool := (.node gPool3p43_pool43Part0286
    gPool3p43_pool43Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0289 : BasePool := (.leaf ⟨((-6785, 1430, 2570), (-2858,
    -1681, -6610), (-694,
    -7058, 2095)), 4, 4, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0290 : BasePool := (.leaf ⟨((3137, -2066, 6370), (-4466,
    -5887, 290), (4990, -3970,
    -3745)), 4, 4, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0291 : BasePool := (.node gPool3p43_pool43Part0289
    gPool3p43_pool43Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0292 : BasePool := (.node gPool3p43_pool43Part0288
    gPool3p43_pool43Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0293 : BasePool := (.leaf ⟨((5345, 4690, -2030), (3122,
    -671, 6670),
    (4046, -5678, -2465)), 4, 4, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0294 : BasePool := (.leaf ⟨((-5777, 2486, 3890), (986,
    -5423, 4930), (4510,
    4370, 3905)), 4, 4, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0295 : BasePool := (.node gPool3p43_pool43Part0293
    gPool3p43_pool43Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0296 : BasePool := (.leaf ⟨((-1615, -2330, -6830), (6698,
    -3089, -530),
    (-2686, -6302, 2785)), 4, 4, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0297 : BasePool := (.leaf ⟨((-2431, -1142, -6890), (6970,
    65, -2470), (442,
    -7306, 1055)), 4, 4, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0298 : BasePool := (.node gPool3p43_pool43Part0296
    gPool3p43_pool43Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0299 : BasePool := (.node gPool3p43_pool43Part0295
    gPool3p43_pool43Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0300 : BasePool := (.node gPool3p43_pool43Part0292
    gPool3p43_pool43Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0301 : BasePool := (.leaf ⟨((-3695, -6154, 1778), (-6230,
    2975, -2650), (1490, -2822, -6671)), 4, 5, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0302 : BasePool := (.leaf ⟨((-5425, -5006, 442), (3230,
    -2975,
    5950), (-3850, 4558, 4369)), 4, 5, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0303 : BasePool := (.node gPool3p43_pool43Part0301
    gPool3p43_pool43Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0304 : BasePool := (.leaf ⟨((-385, 6178, -4046), (-3170,
    3521,
    5678), (6670, 2030, 2465)), 4, 5, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0305 : BasePool := (.leaf ⟨((6385, 3338, -1666), (-70,
    3409,
    6562),
    (3730, -5650, 2975)), 4, 5, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0306 : BasePool := (.node gPool3p43_pool43Part0304
    gPool3p43_pool43Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0307 : BasePool := (.node gPool3p43_pool43Part0303
    gPool3p43_pool43Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0308 : BasePool := (.leaf ⟨((785, 7138, -1766), (-5630,
    -559,
    -4762), (-4730, 1850, 5375)), 4, 5, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0309 : BasePool := (.leaf ⟨((545, -2630, -6890), (2410,
    6593, -2326),
    (6970, -2074, 1343)), 4, 5, 7, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0310 : BasePool := (.node gPool3p43_pool43Part0308
    gPool3p43_pool43Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0311 : BasePool := (.leaf ⟨((-2975, 986, 6698), (-1270,
    7105, -1610),
    (-6650, -1798, -2689)), 4, 5, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0312 : BasePool := (.leaf ⟨((7055, 1870, -1190), (-2030,
    3857, -5974),
    (-890, 6026, 4193)), 4, 5, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0313 : BasePool := (.node gPool3p43_pool43Part0311
    gPool3p43_pool43Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0314 : BasePool := (.node gPool3p43_pool43Part0310
    gPool3p43_pool43Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0315 : BasePool := (.node gPool3p43_pool43Part0307
    gPool3p43_pool43Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0316 : BasePool := (.node gPool3p43_pool43Part0300
    gPool3p43_pool43Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0317 : BasePool := (.node gPool3p43_pool43Part0285
    gPool3p43_pool43Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0318 : BasePool := (.leaf ⟨((1825, 62,
    7166), (-2350, 6991, 538), (-6770, -2410, 1745)), 4, 5, 13, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0319 : BasePool := (.leaf ⟨((-3905, -4510,
    4370), (3890, -5777, -2486), (4930, 986, 5423)), 4, 5, 14, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0320 : BasePool := (.node gPool3p43_pool43Part0318
    gPool3p43_pool43Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0321 : BasePool := (.leaf ⟨((4895, 2050,
    -5150), (-3410, -4303, -4954), (-4370, 5654, -1903)), 4, 5, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0322 : BasePool := (.leaf ⟨((-5185, 394,
    -5258), (-5270, -625, 5150), (-170, 7358, 719)), 4, 5, 18, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0323 : BasePool := (.node gPool3p43_pool43Part0321
    gPool3p43_pool43Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0324 : BasePool := (.node gPool3p43_pool43Part0320
    gPool3p43_pool43Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0325 : BasePool := (.leaf ⟨((145,
    3950, -6250), (-6670, 2767, 1594), (3190, 5606, 3617)), 4, 6, 5, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0326 : BasePool := (.leaf ⟨((3295, -3670,
    5510), (-4790, 2927, 4814), (-4570, -5714, -1073)), 4, 6, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0327 : BasePool := (.node gPool3p43_pool43Part0325
    gPool3p43_pool43Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0328 : BasePool := (.leaf ⟨((4145, -950,
    -6050), (4730, 5137, 2434), (3890, -5234, 3487)), 4, 6, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0329 : BasePool := (.leaf ⟨((6385, 3722, 254),
    (1370, -1871, -7022), (-3470, 6110, -2305)), 4, 6, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0330 : BasePool := (.node gPool3p43_pool43Part0328
    gPool3p43_pool43Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0331 : BasePool := (.node gPool3p43_pool43Part0327
    gPool3p43_pool43Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0332 : BasePool := (.node gPool3p43_pool43Part0324
    gPool3p43_pool43Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0333 : BasePool := (.leaf ⟨((2095, -2410, -6670), (4390,
    5903, -754), (5570, -3746, 3103)), 4, 6, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0334 : BasePool := (.leaf ⟨((5105, 1450, -5150), (4310,
    3103, 5146), (3170, -6554, 1297)), 4, 6, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0335 : BasePool := (.node gPool3p43_pool43Part0333
    gPool3p43_pool43Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0336 : BasePool := (.leaf ⟨((65, -1142, 7306), (-6970,
    2431,
    442), (-2470, -6890, -1055)), 4, 6, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0337 : BasePool := (.leaf ⟨((-895,
    1150, -7250), (2690, 6847, 754), (6830, -2546, -1247)), 4, 6, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0338 : BasePool := (.node gPool3p43_pool43Part0336
    gPool3p43_pool43Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0339 : BasePool := (.node gPool3p43_pool43Part0335
    gPool3p43_pool43Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0340 : BasePool := (.leaf ⟨((65, 2206, -7058), (6530,
    3295,
    1090), (3470, -6242, -1919)), 4, 6, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0341 : BasePool := (.leaf ⟨((2975,
    -4022, 5446), (4250, -3521, -4922), (5270, 5110, 895)), 4, 6, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0342 : BasePool := (.node gPool3p43_pool43Part0340
    gPool3p43_pool43Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0343 : BasePool := (.leaf ⟨((-5185, 2602, -4586), (-170,
    -6511, -3502), (-5270, -2350, 4625)), 4, 6, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0344 : BasePool := (.leaf ⟨((-4321, 2378, 5510), (4930,
    -2465, 4930), (3422, 6554, -145)), 1, 4, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0345 : BasePool := (.node gPool3p43_pool43Part0343
    gPool3p43_pool43Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0346 : BasePool := (.node gPool3p43_pool43Part0342
    gPool3p43_pool43Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0347 : BasePool := (.node gPool3p43_pool43Part0339
    gPool3p43_pool43Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0348 : BasePool := (.node gPool3p43_pool43Part0332
    gPool3p43_pool43Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0349 : BasePool := (.leaf ⟨((5729, -1190, -4522), (-1190,
    6545, -3230), (4522, 3230, 4879)),
    3, 3, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0350 : BasePool := (.leaf ⟨((1615, -1870, -6970), (-7106,
    833, -1870), (1258, 7106, -1615)), 4, 4,
    0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0351 : BasePool := (.node gPool3p43_pool43Part0349
    gPool3p43_pool43Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0352 : BasePool := (.leaf ⟨((3555, -5040, -4080), (4080,
    5355, -3060), (5040, -780, 5355)), 0, 0,
    1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0353 : BasePool := (.leaf ⟨((-625, 4730, -5650), (5150,
    -3775, -3730), (-5270, -4250, -2975)), 1, 0, 12,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0354 : BasePool := (.node gPool3p43_pool43Part0352
    gPool3p43_pool43Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0355 : BasePool := (.node gPool3p43_pool43Part0351
    gPool3p43_pool43Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0356 : BasePool := (.leaf ⟨((-1025, -6230, 3850), (5950,
    -2975, -3230), (4270, 2650, 5425)),
    1, 0, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0357 : BasePool := (.leaf ⟨((-5835, -2520, 3780), (-4536,
    3573, -4620), (-252, -5964, -4365)), 0,
    4, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0358 : BasePool := (.node gPool3p43_pool43Part0356
    gPool3p43_pool43Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0359 : BasePool := (.leaf ⟨((3723, 4536, 4500), (6120,
    -1035, -4020), (-1836, 5748, -4275)),
    0, 4, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0360 : BasePool := (.leaf ⟨((1615, 1870, 6970), (2330,
    -6895, 1310), (6830, 1910, -2095)), 1, 0,
    15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0361 : BasePool := (.node gPool3p43_pool43Part0359
    gPool3p43_pool43Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0362 : BasePool := (.node gPool3p43_pool43Part0358
    gPool3p43_pool43Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0363 : BasePool := (.node gPool3p43_pool43Part0355
    gPool3p43_pool43Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0364 : BasePool := (.leaf ⟨((-6655, -470, 3190), (3170,
    385,
    6670), (-590, 7370,
    -145)), 4, 0, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0365 : BasePool := (.leaf ⟨((-6477, -1836, -3060), (3060,
    405, -6720), (1836, -7152, 405)),
    0, 1, 17, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0366 : BasePool := (.node gPool3p43_pool43Part0364
    gPool3p43_pool43Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0367 : BasePool := (.leaf ⟨((-5397, 4500, 2304), (-5004,
    -4275, -3372), (-720, -4020,
    6165)), 0, 2, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0368 : BasePool := (.leaf ⟨((5355, -4080, 3060), (-4992,
    -3285, 4356), (-1044, -5220,
    -5133)), 0, 3, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0369 : BasePool := (.node gPool3p43_pool43Part0367
    gPool3p43_pool43Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0370 : BasePool := (.node gPool3p43_pool43Part0366
    gPool3p43_pool43Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0371 : BasePool := (.leaf ⟨((-5781, 1008, 4500), (-4608,
    -981, -5700),
    (-180, -7260, 1395)), 0, 4, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0372 : BasePool := (.leaf ⟨((2763, 3816, -5700), (-6840,
    1995, -1980), (516,
    6012, 4275)), 0, 4, 14, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0373 : BasePool := (.node gPool3p43_pool43Part0371
    gPool3p43_pool43Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0374 : BasePool := (.leaf ⟨((6645, 2484, -2088), (-3060,
    3213, -5916),
    (-1080, 6180, 3915)), 0, 5, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0375 : BasePool := (.leaf ⟨((765, -1104, -7272), (-4080,
    -6147, 504), (-6120,
    3960, -1245)), 0, 5, 18, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0376 : BasePool := (.node gPool3p43_pool43Part0374
    gPool3p43_pool43Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0377 : BasePool := (.node gPool3p43_pool43Part0373
    gPool3p43_pool43Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0378 : BasePool := (.node gPool3p43_pool43Part0370
    gPool3p43_pool43Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0379 : BasePool := (.node gPool3p43_pool43Part0363
    gPool3p43_pool43Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0380 : BasePool := (.node gPool3p43_pool43Part0348
    gPool3p43_pool43Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0381 : BasePool := (.node gPool3p43_pool43Part0317
    gPool3p43_pool43Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0382 : BasePool := (.leaf ⟨((5235,
    -3276, 4068), (180, -5643, -4776), (5220, 3480, -3915)), 0, 6, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0383 : BasePool := (.leaf ⟨((5105, 50,
    5350), (1450, 7105, -1450), (-5150, 2050, 4895)), 2, 0, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0384 : BasePool := (.node gPool3p43_pool43Part0382
    gPool3p43_pool43Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0385 : BasePool := (.leaf ⟨((1105,
    -5230, -5110), (-170, -5185, 5270), (-7310, -670, -895)), 4, 0, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0386 : BasePool := (.leaf ⟨((2421,
    -3372, -6120), (-1428, -6579, 3060), (-6840, 180, -2805)), 0, 1, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0387 : BasePool := (.node gPool3p43_pool43Part0385
    gPool3p43_pool43Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0388 : BasePool := (.node gPool3p43_pool43Part0384
    gPool3p43_pool43Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0389 : BasePool := (.leaf ⟨((4149, 2232, -5700), (-5832,
    -651, -4500), (-1860, 7020, 1395)), 0, 1, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0390 : BasePool := (.leaf ⟨((981, -5700, -4608), (7260,
    1395, -180), (1008, -4500, 5781)), 0, 3, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0391 : BasePool := (.node gPool3p43_pool43Part0389
    gPool3p43_pool43Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0392 : BasePool := (.leaf ⟨((-4149, -1860, 5832), (5700,
    1395, 4500), (-2232, 7020, 651)), 0, 3, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0393 : BasePool := (.leaf ⟨((5355, 780, -5040), (1428,
    -7245, 396), (-4896, -1260, -5397)), 0, 3, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0394 : BasePool := (.node gPool3p43_pool43Part0392
    gPool3p43_pool43Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0395 : BasePool := (.node gPool3p43_pool43Part0391
    gPool3p43_pool43Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0396 : BasePool := (.node gPool3p43_pool43Part0388
    gPool3p43_pool43Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0397 : BasePool := (.leaf ⟨((1245, 6840, -2520), (3960,
    -2781, -5592), (-6120, -408, -4131)), 0, 6,
    10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0398 : BasePool := (.leaf ⟨((-1073, -7310, -314), (7250,
    -1105, 950), (-986, -170, 7327)), 1, 2, 3,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0399 : BasePool := (.node gPool3p43_pool43Part0397
    gPool3p43_pool43Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0400 : BasePool := (.leaf ⟨((7217, -1270, -994), (1450,
    7105, 1450), (706, -1610, 7183)), 1, 2, 9,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0401 : BasePool := (.leaf ⟨((2017, -350, -7106), (6910,
    1855, 1870), (1694, -7150, 833)), 1, 3, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0402 : BasePool := (.node gPool3p43_pool43Part0400
    gPool3p43_pool43Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0403 : BasePool := (.node gPool3p43_pool43Part0399
    gPool3p43_pool43Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0404 : BasePool := (.leaf ⟨((-1055, 370, -7310), (6574,
    3295, -782), (3218, -6610, -799)), 1, 3, 4,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0405 : BasePool := (.leaf ⟨((209, 4370, -5962), (2462,
    -5665, -4066), (-6970, -1870, -1615)), 1, 3, 15,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0406 : BasePool := (.node gPool3p43_pool43Part0404
    gPool3p43_pool43Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0407 : BasePool := (.leaf ⟨((-2785, -3430, 5930), (-3674,
    -4655, -4418), (5782, -4610, 49)), 1, 3,
    16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0408 : BasePool := (.leaf ⟨((-559, -238, 7370), (-3410,
    -6545, -470), (6538, -3434, 385)), 1, 4, 2,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0409 : BasePool := (.node gPool3p43_pool43Part0407
    gPool3p43_pool43Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0410 : BasePool := (.node gPool3p43_pool43Part0406
    gPool3p43_pool43Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0411 : BasePool := (.node gPool3p43_pool43Part0403
    gPool3p43_pool43Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0412 : BasePool := (.node gPool3p43_pool43Part0396
    gPool3p43_pool43Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0413 : BasePool := (.leaf ⟨((5537, -1666, 4610), (-4334,
    -4913, 3430), (2290,
    -5270, -4655)), 1, 4, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0414 : BasePool := (.leaf ⟨((2479, -2822, 6370), (-6650,
    -2975, 1270), (2078,
    -6154, -3535)), 1, 4, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0415 : BasePool := (.node gPool3p43_pool43Part0413
    gPool3p43_pool43Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0416 : BasePool := (.leaf ⟨((-1135, -4270, 5930), (-1618,
    5999, 4010),
    (-7126, -682, -1855)), 1, 4, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0417 : BasePool := (.leaf ⟨((1903, -5654, -4370), (-4954,
    -4303, 3410),
    (-5150, 2050, -4895)), 1, 4, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0418 : BasePool := (.node gPool3p43_pool43Part0416
    gPool3p43_pool43Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0419 : BasePool := (.node gPool3p43_pool43Part0415
    gPool3p43_pool43Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0420 : BasePool := (.leaf ⟨((1615, 1258, -7106), (7030,
    -1919, 1258), (-1630, -7030, -1615)), 1, 5, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0421 : BasePool := (.leaf ⟨((1105, -950, -7250), (-6970,
    -2353, -754), (-2210, 6946, -1247)), 1, 5, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0422 : BasePool := (.node gPool3p43_pool43Part0420
    gPool3p43_pool43Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0423 : BasePool := (.leaf ⟨((7295, -814, -898), (530,
    -2785, 6830), (-1090, -6802, -2689)), 1, 6, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0424 : BasePool := (.leaf ⟨((-3905, 5458, 3106), (-3890,
    769, -6242), (-4930, -4930, 2465)), 1, 6, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0425 : BasePool := (.node gPool3p43_pool43Part0423
    gPool3p43_pool43Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0426 : BasePool := (.node gPool3p43_pool43Part0422
    gPool3p43_pool43Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0427 : BasePool := (.node gPool3p43_pool43Part0419
    gPool3p43_pool43Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0428 : BasePool := (.leaf ⟨((-5777,
    -2486, 3890), (-986, -5423, -4930), (4510, -4370, 3905)), 2, 1, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0429 : BasePool := (.leaf ⟨((145, 6670,
    -3190), (-4894, -2305, -5042), (-5542, 2210, 4369)), 2, 2, 5, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0430 : BasePool := (.node gPool3p43_pool43Part0428
    gPool3p43_pool43Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0431 : BasePool := (.leaf ⟨((-5105,
    1930, -4990), (1546, 7135, 1178), (5122, -230, -5329)), 2, 2, 7, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0432 : BasePool := (.leaf ⟨((1343, -6970,
    2074), (5770, 2305, 4010), (-4426, 890, 5857)), 2, 2, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0433 : BasePool := (.node gPool3p43_pool43Part0431
    gPool3p43_pool43Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0434 : BasePool := (.node gPool3p43_pool43Part0430
    gPool3p43_pool43Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0435 : BasePool := (.leaf ⟨((-1135,
    -4270, -5930), (-1618, 5999, -4010), (7126, 682, -1855)), 2, 4, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0436 : BasePool := (.leaf ⟨((5215, -2570,
    -4570), (-2842, 4031, -5510), (4406, 5642, 1855)), 2, 4, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0437 : BasePool := (.node gPool3p43_pool43Part0435
    gPool3p43_pool43Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0438 : BasePool := (.leaf ⟨((-1871,
    6778, -2290), (-6550, -2575, -2270), (-2878, 1454, 6655)), 2, 4, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0439 : BasePool := (.leaf ⟨((1105, 5950,
    4250), (6530, -2737, 2134), (3290, 3434, -5663)), 2, 5, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0440 : BasePool := (.node gPool3p43_pool43Part0438
    gPool3p43_pool43Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0441 : BasePool := (.node gPool3p43_pool43Part0437
    gPool3p43_pool43Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0442 : BasePool := (.node gPool3p43_pool43Part0434
    gPool3p43_pool43Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0443 : BasePool := (.node gPool3p43_pool43Part0427
    gPool3p43_pool43Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0444 : BasePool := (.node gPool3p43_pool43Part0412
    gPool3p43_pool43Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0445 : BasePool := (.leaf ⟨((-4895, -3410, 4370), (2050,
    4303, 5654), (-5150, 4954, -1903)), 2, 5,
    15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0446 : BasePool := (.leaf ⟨((3295, -5510, -3670), (4570,
    -1073, 5714), (-4790, -4814, 2927)), 2, 6, 6,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0447 : BasePool := (.node gPool3p43_pool43Part0445
    gPool3p43_pool43Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0448 : BasePool := (.leaf ⟨((-5903, -4390, 754), (2410,
    -2095, 6670), (-3746, 5570, 3103)), 3, 3, 12,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0449 : BasePool := (.leaf ⟨((-3841, 5830, 2438), (-2438,
    1265, -6866), (-5830, -4370, 1265)), 3, 3, 14,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0450 : BasePool := (.node gPool3p43_pool43Part0448
    gPool3p43_pool43Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0451 : BasePool := (.node gPool3p43_pool43Part0447
    gPool3p43_pool43Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0452 : BasePool := (.leaf ⟨((-97, 3010, -6754), (1870,
    6545,
    2890), (7154, -1670, -847)), 3,
    3, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0453 : BasePool := (.leaf ⟨((3887, -5066, -3730), (-5434,
    -4913, 1010), (-3170, 2210, -6305)), 3, 4,
    3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0454 : BasePool := (.node gPool3p43_pool43Part0452
    gPool3p43_pool43Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0455 : BasePool := (.leaf ⟨((-2737, -3434, -5950), (4234,
    -5887, 1450), (-5410, -2870, 4145)), 3,
    4, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0456 : BasePool := (.leaf ⟨((2095, 3890, -5930), (1822,
    -6271, -3470), (-6854, -478, -2735)), 3, 4, 6,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0457 : BasePool := (.node gPool3p43_pool43Part0455
    gPool3p43_pool43Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0458 : BasePool := (.node gPool3p43_pool43Part0454
    gPool3p43_pool43Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0459 : BasePool := (.node gPool3p43_pool43Part0451
    gPool3p43_pool43Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0460 : BasePool := (.leaf ⟨((-1615, -6830, 2330), (-5678,
    -271, -4730), (4454,
    -2822, -5185)), 3, 4, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0461 : BasePool := (.leaf ⟨((1745, -6770, -2410), (-1490,
    -2767, 6694), (-7030,
    -1094, -2017)), 3, 5, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0462 : BasePool := (.node gPool3p43_pool43Part0460
    gPool3p43_pool43Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0463 : BasePool := (.leaf ⟨((2095, 446, 7078), (5570,
    4465,
    -1930), (-4390,
    5878, 929)), 3, 5, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0464 : BasePool := (.leaf ⟨((2465, -2798, 6386), (4930,
    5489, 502), (-4930, 4090,
    3695)), 3, 5, 18, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0465 : BasePool := (.node gPool3p43_pool43Part0463
    gPool3p43_pool43Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0466 : BasePool := (.node gPool3p43_pool43Part0462
    gPool3p43_pool43Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0467 : BasePool := (.leaf ⟨((-5375, -4318, 2674), (2750,
    799, 6818),
    (-4270, 5950, 1025)), 3, 6, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0468 : BasePool := (.leaf ⟨((4321, 2378, 5510), (-1210,
    -6305, 3670), (5878,
    -3046, -3295)), 4, 1, 7, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0469 : BasePool := (.node gPool3p43_pool43Part0467
    gPool3p43_pool43Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0470 : BasePool := (.leaf ⟨((383, -2606, 6910), (1406,
    -6767, -2630),
    (7250, 1450, 145)), 4, 1, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0471 : BasePool := (.leaf ⟨((4753, -2446, -5110), (-3746,
    3647, -5230), (4250,
    5950, 1105)), 4, 1, 16, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0472 : BasePool := (.node gPool3p43_pool43Part0470
    gPool3p43_pool43Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0473 : BasePool := (.node gPool3p43_pool43Part0469
    gPool3p43_pool43Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0474 : BasePool := (.node gPool3p43_pool43Part0466
    gPool3p43_pool43Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0475 : BasePool := (.node gPool3p43_pool43Part0459
    gPool3p43_pool43Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0476 : BasePool := (.leaf ⟨((5185, 2330, 4730),
    (1462, -7009, 1850), (5066, -362, -5375)), 4, 1, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0477 : BasePool := (.leaf ⟨((-4079, -2410, 5678),
    (-5878, -545, -4454), (1870, -6970, -1615)), 4, 2, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0478 : BasePool := (.node gPool3p43_pool43Part0476
    gPool3p43_pool43Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0479 : BasePool := (.leaf ⟨((-1871, -2290,
    -6778), (-2878, 6655, -1454), (6550, 2270, -2575)), 4, 2, 5, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0480 : BasePool := (.leaf ⟨((-4207, 2650,
    -5474), (-1910, -6895, -1870), (-5774, 350, 4607)), 4, 3, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0481 : BasePool := (.node gPool3p43_pool43Part0479
    gPool3p43_pool43Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0482 : BasePool := (.node gPool3p43_pool43Part0478
    gPool3p43_pool43Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0483 : BasePool := (.leaf ⟨((-6767, -670, 2906), (1010,
    -7295, 670), (2806, 1010, 6767)), 4, 3, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0484 : BasePool := (.leaf ⟨((5249,
    -1682, 4930), (5150, 625, -5270), (782, 7174, 1615)), 4, 4, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0485 : BasePool := (.node gPool3p43_pool43Part0483
    gPool3p43_pool43Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0486 : BasePool := (.leaf ⟨((-4913,
    -1666, 5270), (-4334, 5537, -2290), (-3430, -4610, -4655)), 4, 4, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0487 : BasePool := (.leaf ⟨((7295,
    -1010, 670), (782, 799, -7310), (926, 7282, 895)), 4, 4, 7, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0488 : BasePool := (.node gPool3p43_pool43Part0486
    gPool3p43_pool43Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0489 : BasePool := (.node gPool3p43_pool43Part0485
    gPool3p43_pool43Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0490 : BasePool := (.node gPool3p43_pool43Part0482
    gPool3p43_pool43Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0491 : BasePool := (.leaf ⟨((-5713, 4234, -2030), (2234,
    5263, 4690), (4130, 3010, -5345)), 4, 4, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0492 : BasePool := (.leaf ⟨((2735, -5930, -3470), (2378,
    4321, -5510), (6446, 922, 3505)), 4, 4, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0493 : BasePool := (.node gPool3p43_pool43Part0491
    gPool3p43_pool43Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0494 : BasePool := (.leaf ⟨((-6991, -62, 2410), (-2350,
    1825, -6770), (-538, -7166, -1745)), 4, 4, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0495 : BasePool := (.leaf ⟨((2815, 6818, -526), (-6530,
    2849, 1982), (2030, -290, 7105)), 4, 5, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0496 : BasePool := (.node gPool3p43_pool43Part0494
    gPool3p43_pool43Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0497 : BasePool := (.node gPool3p43_pool43Part0493
    gPool3p43_pool43Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0498 : BasePool := (.leaf ⟨((-2815, 6442, -2294), (5770,
    3569, 2942), (3670, -670, -6385)), 4, 5, 6, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0499 : BasePool := (.leaf ⟨((145, -7390, 230), (7250, 97,
    -1454), (1450, 254, 7247)), 4, 5, 9, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0500 : BasePool := (.node gPool3p43_pool43Part0498
    gPool3p43_pool43Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0501 : BasePool := (.leaf ⟨((6895, -2446, -1078), (1870,
    6545, -2890), (1910, 2422, 6721)), 4, 5, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0502 : BasePool := (.leaf ⟨((4255, 1190, 5930), (-5830,
    2737, 3634), (-1610, -6766, 2513)), 4, 6, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0503 : BasePool := (.node gPool3p43_pool43Part0501
    gPool3p43_pool43Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0504 : BasePool := (.node gPool3p43_pool43Part0500
    gPool3p43_pool43Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0505 : BasePool := (.node gPool3p43_pool43Part0497
    gPool3p43_pool43Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0506 : BasePool := (.node gPool3p43_pool43Part0490
    gPool3p43_pool43Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0507 : BasePool := (.node gPool3p43_pool43Part0475
    gPool3p43_pool43Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0508 : BasePool := (.node gPool3p43_pool43Part0444
    gPool3p43_pool43Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0509 : BasePool := (.node gPool3p43_pool43Part0381
    gPool3p43_pool43Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p43_pool43Part0510 : BasePool := (.node gPool3p43_pool43Part0254
    gPool3p43_pool43Part0509)

/-- Generated certificate root. -/
noncomputable def pool43 : BasePool := gPool3p43_pool43Part0510

theorem pool43_ok : poolValid 17 29 dirs17 dirs29 pool43 = true := by
  decide +kernel

end Sun273568.Quad.Geo3
