/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable3

/-! # Quad Geo Pool3p74 -/

@[expose] public section

namespace Sun273568.Quad.Geo3
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool74` for the quad geo pool3p74 case. -/
noncomputable abbrev gPool3p74_pool74Part0000 : BasePool := (.leaf ⟨((-5599, 2918, 3850), (-1190,
    -6545, 3230), (4682, 1826, 5425)), 2, 1, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0001 : BasePool := (.leaf ⟨((-3247, -2746, -6050), (4454,
    4097,
    -4250), (4930, -5510, -145)), 2, 1, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0002 : BasePool := (.node gPool3p74_pool74Part0000
    gPool3p74_pool74Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0003 : BasePool := (.leaf ⟨((-2735, 2662, -6334), (-5770,
    -4591, 562), (-3730, 5150, 3775)), 2, 5, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0004 : BasePool := (.leaf ⟨((-5215, -106, 5242), (4970,
    2255,
    4990), (-1670, 7042, -1519)), 2, 5, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0005 : BasePool := (.node gPool3p74_pool74Part0003
    gPool3p74_pool74Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0006 : BasePool := (.node gPool3p74_pool74Part0002
    gPool3p74_pool74Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0007 : BasePool := (.leaf ⟨((-2095, 5570, 4390),
    (-6670, -3103, 754), (2410, -3746, 5903)), 2, 6, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0008 : BasePool := (.leaf ⟨((1105, 6370, 3590), (-5950,
    -1327, 4186), (4250, -3514, 4927)), 2, 6, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0009 : BasePool := (.node gPool3p74_pool74Part0007
    gPool3p74_pool74Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0010 : BasePool := (.leaf ⟨((-4655, -1330, 5590),
    (5746, -1105, 4522), (22, 7190, 1729)), 3, 3, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0011 : BasePool := (.leaf ⟨((5215, 1670, -4970), (-1366,
    -6335, -3562), (-5062, 3430, -4159)), 3, 3, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0012 : BasePool := (.node gPool3p74_pool74Part0010
    gPool3p74_pool74Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0013 : BasePool := (.node gPool3p74_pool74Part0009
    gPool3p74_pool74Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0014 : BasePool := (.node gPool3p74_pool74Part0006
    gPool3p74_pool74Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0015 : BasePool := (.leaf ⟨((4369,
    -2410, 5458), (-5542, -4145, 2606), (2210, -5630, -4255)), 3, 3, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0016 : BasePool := (.leaf ⟨((1135,
    -1618, 7126), (4270, 5999, 682), (-5930, 4010, 1855)), 3, 5, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0017 : BasePool := (.node gPool3p74_pool74Part0015
    gPool3p74_pool74Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0018 : BasePool := (.leaf ⟨((2975,
    1666, -6562), (-3730, 6385, -70), (5650, 3338, 3409)), 3, 5, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0019 : BasePool := (.leaf ⟨((4415, -4874,
    -3382), (-5930, -3505, -2690), (170, 4318, -6001)), 3, 5, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0020 : BasePool := (.node gPool3p74_pool74Part0018
    gPool3p74_pool74Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0021 : BasePool := (.node gPool3p74_pool74Part0017
    gPool3p74_pool74Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0022 : BasePool := (.leaf ⟨((2575, -6778, -1454), (6550,
    1871, 2878), (-2270, -2290, 6655)), 3, 5, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0023 : BasePool := (.leaf ⟨((6385, 254, -3722), (-3470,
    -2305, -6110), (-1370, 7022, -1871)), 3, 6, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0024 : BasePool := (.node gPool3p74_pool74Part0022
    gPool3p74_pool74Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0025 : BasePool := (.leaf ⟨((-1855, -350, -7150), (6910,
    -2017, -1694), (-1870, -7106, 833)), 3, 6, 8, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0026 : BasePool := (.leaf ⟨((1135, -142, 7306), (-5570,
    4769, 958), (-4730, -5650, 625)), 3, 6, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0027 : BasePool := (.node gPool3p74_pool74Part0025
    gPool3p74_pool74Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0028 : BasePool := (.node gPool3p74_pool74Part0024
    gPool3p74_pool74Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0029 : BasePool := (.node gPool3p74_pool74Part0021
    gPool3p74_pool74Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0030 : BasePool := (.node gPool3p74_pool74Part0014
    gPool3p74_pool74Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0031 : BasePool := (.leaf ⟨((-1105, 4522, -5746), (5110,
    -3679, -3878), (-5230, -4550,
    -2575)), 3, 6, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0032 : BasePool := (.leaf ⟨((-6305, 2210, 3170), (-3298,
    -6239, -2210), (2014, -3298,
    6305)), 4, 1, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0033 : BasePool := (.node gPool3p74_pool74Part0031
    gPool3p74_pool74Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0034 : BasePool := (.leaf ⟨((-1679, 5378, 4790), (-3950,
    3425, -5230), (-6022,
    -3746, 2095)), 4, 1, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0035 : BasePool := (.leaf ⟨((785, -4730, -5630), (-1766,
    5375, -4762), (7138, 1850,
    -559)), 4, 3, 10, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0036 : BasePool := (.node gPool3p74_pool74Part0034
    gPool3p74_pool74Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0037 : BasePool := (.node gPool3p74_pool74Part0033
    gPool3p74_pool74Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0038 : BasePool := (.leaf ⟨((785, 6358, 3694), (-4730,
    3281,
    -4642),
    (-5630, -1870, 4415)), 4, 5, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0039 : BasePool := (.leaf ⟨((3905, -986, 6202), (-6070,
    -2465, 3430), (1610,
    -6902, -2111)), 4, 5, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0040 : BasePool := (.node gPool3p74_pool74Part0038
    gPool3p74_pool74Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0041 : BasePool := (.leaf ⟨((2015, -3194, 6358), (-1430,
    -6655, -2890),
    (6970, -442, -2431)), 4, 5, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0042 : BasePool := (.leaf ⟨((-2095, -4118, -5774), (2410,
    5249, -4618), (6670,
    -3190, -145)), 4, 5, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0043 : BasePool := (.node gPool3p74_pool74Part0041
    gPool3p74_pool74Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0044 : BasePool := (.node gPool3p74_pool74Part0040
    gPool3p74_pool74Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0045 : BasePool := (.node gPool3p74_pool74Part0037
    gPool3p74_pool74Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0046 : BasePool := (.leaf ⟨((4145, -3890, -4730), (6050,
    3487, 2434), (950, -5234, 5137)), 4, 6, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0047 : BasePool := (.leaf ⟨((-7295, -1210, 70), (-70,
    847,
    7346), (-1210, 7246, -847)), 3, 5, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0048 : BasePool := (.node gPool3p74_pool74Part0046
    gPool3p74_pool74Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0049 : BasePool := (.leaf ⟨((785, -2870, -6770), (7162,
    1841,
    50), (1666, -6562, 2975)), 4, 1, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0050 : BasePool := (.leaf ⟨((-4465, -4886, -3298), (4970,
    -5345, 1190),
    (-3170, -1498, 6511)), 3, 5, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0051 : BasePool := (.node gPool3p74_pool74Part0049
    gPool3p74_pool74Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0052 : BasePool := (.node gPool3p74_pool74Part0048
    gPool3p74_pool74Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0053 : BasePool := (.leaf ⟨((5185, -5066, 1462), (4570,
    3295,
    -4790), (2630, 4262, 5441)), 1, 5, 11, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0054 : BasePool := (.leaf ⟨((5329, -1178, 4990), (-230,
    7135, 1930),
    (-5122, -1546, 5105)), 1, 1, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0055 : BasePool := (.node gPool3p74_pool74Part0053
    gPool3p74_pool74Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0056 : BasePool := (.leaf ⟨((1105, -2414, -6902), (-6370,
    -3745,
    290), (-3590, 5902, -2639)), 1, 5, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0057 : BasePool := (.leaf ⟨((3569, 2942, -5770), (670,
    6385,
    3670),
    (6442, -2294, 2815)), 1, 1, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0058 : BasePool := (.node gPool3p74_pool74Part0056
    gPool3p74_pool74Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0059 : BasePool := (.node gPool3p74_pool74Part0055
    gPool3p74_pool74Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0060 : BasePool := (.node gPool3p74_pool74Part0052
    gPool3p74_pool74Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0061 : BasePool := (.node gPool3p74_pool74Part0045
    gPool3p74_pool74Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0062 : BasePool := (.node gPool3p74_pool74Part0030
    gPool3p74_pool74Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0063 : BasePool := (.leaf ⟨((-4145,
    -6118, -274), (4390, -3199, 5018), (-4270, 2650, 5425)), 4, 5, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0064 : BasePool := (.leaf ⟨((4495, -4930,
    3190), (2914, -1615, -6602), (5098, 5270, 961)), 3, 3, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0065 : BasePool := (.node gPool3p74_pool74Part0063
    gPool3p74_pool74Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0066 : BasePool := (.leaf ⟨((-5215, 4130,
    -3230), (-4318, -799, 5950), (2974, 6082, 2975)), 2, 1, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0067 : BasePool := (.leaf ⟨((-6385, -986, -3598),
    (-3130, -2465, 6230), (-2030, 6902, 1711)), 3, 5, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0068 : BasePool := (.node gPool3p74_pool74Part0066
    gPool3p74_pool74Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0069 : BasePool := (.node gPool3p74_pool74Part0065
    gPool3p74_pool74Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0070 : BasePool := (.leaf ⟨((6769,
    -1358, -2650), (2750, 5375, 4270), (1142, -4894, 5425)), 2, 1, 5, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0071 : BasePool := (.leaf ⟨((-1855, -682,
    -7126), (-4010, -5999, 1618), (-5930, 4270, 1135)), 1, 5, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0072 : BasePool := (.node gPool3p74_pool74Part0070
    gPool3p74_pool74Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0073 : BasePool := (.leaf ⟨((-5455,
    3470, 3590), (3890, 6287, -166), (-3130, 1766, -6463)), 1, 6, 11, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0074 : BasePool := (.leaf ⟨((1729, 22,
    -7190), (5590, -4655, 1330), (-4522, -5746, -1105)), 1, 1, 13, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0075 : BasePool := (.node gPool3p74_pool74Part0073
    gPool3p74_pool74Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0076 : BasePool := (.node gPool3p74_pool74Part0072
    gPool3p74_pool74Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0077 : BasePool := (.node gPool3p74_pool74Part0069
    gPool3p74_pool74Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0078 : BasePool := (.leaf ⟨((-4437, 4284, -4080), (-5220,
    -5235, 180), (-2784, 2988, 6165)), 0, 1, 14, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0079 : BasePool := (.leaf ⟨((51, 3060, -6732), (4500,
    -5355,
    -2400), (-5868, -4080, -1899)), 0, 2, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0080 : BasePool := (.node gPool3p74_pool74Part0078
    gPool3p74_pool74Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0081 : BasePool := (.leaf ⟨((1539, -6840, 2352), (-1080,
    -2595, -6840), (7152, 1080, -1539)), 0, 2, 7,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0082 : BasePool := (.leaf ⟨((1679, 3122, -6490), (-1330,
    -6415, -3430), (-7078, 1946, -895)), 1, 1, 10,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0083 : BasePool := (.node gPool3p74_pool74Part0081
    gPool3p74_pool74Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0084 : BasePool := (.node gPool3p74_pool74Part0080
    gPool3p74_pool74Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0085 : BasePool := (.leaf ⟨((4079, -1870, -5878), (5678,
    -1615, 4454), (-2410, -6970, 545)),
    1, 2, 2, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0086 : BasePool := (.leaf ⟨((-4801, -1090, -5518), (-782,
    -7055, 2074), (-5570, 1930, 4465)), 1, 2,
    10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0087 : BasePool := (.node gPool3p74_pool74Part0085
    gPool3p74_pool74Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0088 : BasePool := (.leaf ⟨((1729, -7190, 22), (-4522,
    -1105, -5746), (5590, 1330, -4655)), 1,
    2, 10, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0089 : BasePool := (.leaf ⟨((1247, -6946, 2210), (-754,
    -2353, -6970), (7250, 950, -1105)), 1, 4, 4,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0090 : BasePool := (.node gPool3p74_pool74Part0088
    gPool3p74_pool74Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0091 : BasePool := (.node gPool3p74_pool74Part0087
    gPool3p74_pool74Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0092 : BasePool := (.node gPool3p74_pool74Part0084
    gPool3p74_pool74Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0093 : BasePool := (.node gPool3p74_pool74Part0077
    gPool3p74_pool74Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0094 : BasePool := (.leaf ⟨((-2095, -4390, 5570), (-7078,
    929, -1930), (446,
    -5878, -4465)), 1, 4, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0095 : BasePool := (.leaf ⟨((4145, 950, 6050), (-2410,
    -6463, 2666), (5630, -3466,
    -3313)), 1, 5, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0096 : BasePool := (.node gPool3p74_pool74Part0094
    gPool3p74_pool74Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0097 : BasePool := (.leaf ⟨((337, 1066, 7310), (-6634,
    3263,
    -170), (-3250, -6550,
    1105)), 2, 1, 1, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0098 : BasePool := (.leaf ⟨((4031, -2842, -5510), (5510,
    4655, 1630), (2842, -4994, 4655)),
    2, 1, 16, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0099 : BasePool := (.node gPool3p74_pool74Part0097
    gPool3p74_pool74Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0100 : BasePool := (.node gPool3p74_pool74Part0096
    gPool3p74_pool74Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0101 : BasePool := (.leaf ⟨((4321, -5510, 2378), (5878,
    3295, -3046), (1210, 3670,
    6305)), 2, 2, 8, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0102 : BasePool := (.leaf ⟨((2465, -6970, -170), (6554,
    2255, 2578), (-2378, -1010, 6929)),
    2, 3, 8, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0103 : BasePool := (.node gPool3p74_pool74Part0101
    gPool3p74_pool74Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0104 : BasePool := (.leaf ⟨((-5615, -4130, -2470),
    (-4802,
    4561, 3290), (-314, 4102,
    -6145)), 2, 4, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0105 : BasePool := (.leaf ⟨((4895, -1450, 5350), (-5350,
    -3103, 4054), (1450, -6554,
    -3103)), 2, 6, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0106 : BasePool := (.node gPool3p74_pool74Part0104
    gPool3p74_pool74Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0107 : BasePool := (.node gPool3p74_pool74Part0103
    gPool3p74_pool74Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0108 : BasePool := (.node gPool3p74_pool74Part0100
    gPool3p74_pool74Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0109 : BasePool := (.leaf ⟨((-3695, 5410, -3430), (-1490,
    -4577,
    -5614), (-6230, -2114, 3377)), 2, 6, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0110 : BasePool := (.leaf ⟨((6655, -1538, 2834), (-590,
    5809, 4538),
    (-3170, -4310, 5105)), 2, 6, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0111 : BasePool := (.node gPool3p74_pool74Part0109
    gPool3p74_pool74Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0112 : BasePool := (.leaf ⟨((4369, -5458, 2410), (-2210,
    -4255,
    -5630), (5542, 2606, -4145)), 3, 1, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0113 : BasePool := (.leaf ⟨((-5521, -2822, -4030), (4570,
    -5185,
    -2630), (-1822, -4454, 5615)), 3, 4, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0114 : BasePool := (.node gPool3p74_pool74Part0112
    gPool3p74_pool74Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0115 : BasePool := (.node gPool3p74_pool74Part0111
    gPool3p74_pool74Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0116 : BasePool := (.leaf ⟨((1615, -6970, 1870),
    (-6698, -2161, -2270), (2686, -1198, -6785)), 3, 4, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0117 : BasePool := (.leaf ⟨((6145, -4114, -2),
    (-3470, -5185, 3970), (-2210, -3298, -6239)), 3, 5, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0118 : BasePool := (.node gPool3p74_pool74Part0116
    gPool3p74_pool74Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0119 : BasePool := (.leaf ⟨((65, -4094,
    6158), (3470, 5455, 3590), (-6530, 2858, 1969)), 3, 5, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0120 : BasePool := (.leaf ⟨((-1105, 5746, -4522),
    (5230, -2575, -4550), (-5110, -3878, -3679)), 3, 5, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0121 : BasePool := (.node gPool3p74_pool74Part0119
    gPool3p74_pool74Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0122 : BasePool := (.node gPool3p74_pool74Part0118
    gPool3p74_pool74Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0123 : BasePool := (.node gPool3p74_pool74Part0115
    gPool3p74_pool74Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0124 : BasePool := (.node gPool3p74_pool74Part0108
    gPool3p74_pool74Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0125 : BasePool := (.node gPool3p74_pool74Part0093
    gPool3p74_pool74Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0126 : BasePool := (.node gPool3p74_pool74Part0062
    gPool3p74_pool74Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0127 : BasePool := (.leaf ⟨((7105, 290, 2030), (-622,
    -6671,
    3130), (1954, -3178, -6385)), 4, 1,
    13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0128 : BasePool := (.leaf ⟨((5185, -3970, 3470), (-3298,
    -6239, -2210), (4114, 2, -6145)), 4, 1, 17,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0129 : BasePool := (.node gPool3p74_pool74Part0127
    gPool3p74_pool74Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0130 : BasePool := (.leaf ⟨((5249, 3190, -4118), (-2182,
    6655, 2374), (4730, -470, 5665)), 4, 2, 9,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0131 : BasePool := (.leaf ⟨((4367, -1430, 5794), (-3670,
    -6305, 1210), (4706, -3590, -4433)), 4, 3, 11,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0132 : BasePool := (.node gPool3p74_pool74Part0130
    gPool3p74_pool74Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0133 : BasePool := (.node gPool3p74_pool74Part0129
    gPool3p74_pool74Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0134 : BasePool := (.leaf ⟨((-895, -2690, -6830), (6638,
    2641, -1910), (3134, -6362, 2095)),
    4, 4, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0135 : BasePool := (.leaf ⟨((4145, -950, -6050), (2410,
    -6463, 2666), (-5630, -3466, -3313)), 4, 5,
    8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0136 : BasePool := (.node gPool3p74_pool74Part0134
    gPool3p74_pool74Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0137 : BasePool := (.leaf ⟨((7105, -526, 1982), (2030,
    2815,
    -6530), (-290, 6818, 2849)), 4, 5,
    14, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0138 : BasePool := (.leaf ⟨((-2465, -6554, -2378), (4930,
    145, -5510), (4930, -3422, 4321)), 1, 6, 17,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0139 : BasePool := (.node gPool3p74_pool74Part0137
    gPool3p74_pool74Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0140 : BasePool := (.node gPool3p74_pool74Part0136
    gPool3p74_pool74Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0141 : BasePool := (.node gPool3p74_pool74Part0133
    gPool3p74_pool74Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0142 : BasePool := (.leaf ⟨((-4895, 1450, -5350), (-2890,
    5423, 4114), (4730, 4814,
    -3023)), 2, 5, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0143 : BasePool := (.leaf ⟨((-6721, 1078, -2890), (1910,
    6895, -1870), (2422, -2446,
    -6545)), 3, 4, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0144 : BasePool := (.node gPool3p74_pool74Part0142
    gPool3p74_pool74Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0145 : BasePool := (.leaf ⟨((-4097, 5746, 2210), (-4654,
    -1153, -5630), (-4030,
    -4510, 4255)), 2, 4, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0146 : BasePool := (.leaf ⟨((-4131, 5208, -3240), (408,
    4131, 6120), (6120, 3240,
    -2595)), 0, 4, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0147 : BasePool := (.node gPool3p74_pool74Part0145
    gPool3p74_pool74Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0148 : BasePool := (.node gPool3p74_pool74Part0144
    gPool3p74_pool74Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0149 : BasePool := (.leaf ⟨((3905, 3890, -4930), (5458,
    769,
    4930),
    (3106, -6242, -2465)), 1, 1, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0150 : BasePool := (.leaf ⟨((3905, -4930, 3890), (-3106,
    2465, 6242), (-5458,
    -4930, -769)), 1, 2, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0151 : BasePool := (.node gPool3p74_pool74Part0149
    gPool3p74_pool74Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0152 : BasePool := (.leaf ⟨((-4751, 4318, 3670), (5230,
    5185, 670), (-2182,
    3026, -6385)), 1, 4, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0153 : BasePool := (.leaf ⟨((-5119, -5158, 1370), (5270,
    -5185, 170), (842, 1094,
    7265)), 1, 4, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0154 : BasePool := (.node gPool3p74_pool74Part0152
    gPool3p74_pool74Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0155 : BasePool := (.node gPool3p74_pool74Part0151
    gPool3p74_pool74Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0156 : BasePool := (.node gPool3p74_pool74Part0148
    gPool3p74_pool74Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0157 : BasePool := (.node gPool3p74_pool74Part0141
    gPool3p74_pool74Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0158 : BasePool := (.leaf ⟨((7265, -370, 1330), (958,
    6481,
    -3430), (-994, 3542, 6415)), 2, 4, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0159 : BasePool := (.leaf ⟨((-97, 1870, -7154), (3010,
    6545,
    1670),
    (6754, -2890, -847)), 4, 3, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0160 : BasePool := (.node gPool3p74_pool74Part0158
    gPool3p74_pool74Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0161 : BasePool := (.leaf ⟨((-5887, 4234, 1450), (-3434,
    -2737,
    -5950), (-2870, -5410, 4145)), 4, 1, 10, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0162 : BasePool := (.leaf ⟨((271, -22, 7390), (6550,
    3425,
    -230),
    (-3422, 6554, 145)), 3, 1, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0163 : BasePool := (.node gPool3p74_pool74Part0161
    gPool3p74_pool74Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0164 : BasePool := (.node gPool3p74_pool74Part0160
    gPool3p74_pool74Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0165 : BasePool := (.leaf ⟨((7265, 370, -1330), (-958,
    6481,
    -3430), (994, 3542, 6415)), 3, 1, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0166 : BasePool := (.leaf ⟨((3213, -5916, -3060), (6180,
    3915, -1080),
    (2484, -2088, 6645)), 0, 1, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0167 : BasePool := (.node gPool3p74_pool74Part0165
    gPool3p74_pool74Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0168 : BasePool := (.leaf ⟨((-3939, -2448, 5760), (2448,
    5661, 4080),
    (-5760, 4080, -2205)), 0, 4, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0169 : BasePool := (.leaf ⟨((-4415, -5630, -1870),
    (-5930,
    4255, 1190), (170,
    2210, -7055)), 2, 0, 1, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0170 : BasePool := (.node gPool3p74_pool74Part0168
    gPool3p74_pool74Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0171 : BasePool := (.node gPool3p74_pool74Part0167
    gPool3p74_pool74Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0172 : BasePool := (.node gPool3p74_pool74Part0164
    gPool3p74_pool74Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0173 : BasePool := (.leaf ⟨((-2465, 3430, 6070), (6902,
    2111, 1610), (-986, 6202, -3905)), 1, 1, 18, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0174 : BasePool := (.leaf ⟨((-4495, -5770, -1090),
    (-5626,
    4625, -1282), (1682, 50, -7201)), 1, 3, 11, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0175 : BasePool := (.node gPool3p74_pool74Part0173
    gPool3p74_pool74Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0176 : BasePool := (.leaf ⟨((401, -4318, 5990), (3470,
    -5185, -3970), (6518, 3026, 1745)), 1, 4, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0177 : BasePool := (.leaf ⟨((1073, 986, 7250), (-7286,
    -527,
    1150), (670, -7310, 895)), 1, 4, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0178 : BasePool := (.node gPool3p74_pool74Part0176
    gPool3p74_pool74Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0179 : BasePool := (.node gPool3p74_pool74Part0175
    gPool3p74_pool74Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0180 : BasePool := (.leaf ⟨((-7135, 1406, -1342), (530,
    -3505, -6490), (-1870, -6358, 3281)), 1, 5, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0181 : BasePool := (.leaf ⟨((-3185, -5474, -3818), (6670,
    -2465, -2030), (230, -4318, 5999)), 1, 6, 2, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0182 : BasePool := (.node gPool3p74_pool74Part0180
    gPool3p74_pool74Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0183 : BasePool := (.leaf ⟨((6145, 4114, -2), (3470,
    -5185, -3970), (-2210, 3298, -6239)), 1, 6, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0184 : BasePool := (.leaf ⟨((1121, 1778, 7090), (-2030,
    -6815, 2030), (7022, -2254, -545)), 2, 1, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0185 : BasePool := (.node gPool3p74_pool74Part0183
    gPool3p74_pool74Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0186 : BasePool := (.node gPool3p74_pool74Part0182
    gPool3p74_pool74Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0187 : BasePool := (.node gPool3p74_pool74Part0179
    gPool3p74_pool74Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0188 : BasePool := (.node gPool3p74_pool74Part0172
    gPool3p74_pool74Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0189 : BasePool := (.node gPool3p74_pool74Part0157
    gPool3p74_pool74Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0190 : BasePool := (.leaf ⟨((-5903, 3250, -3046), (-50,
    -5105, -5350), (-4454, -4250, 4097)), 2, 3, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0191 : BasePool := (.leaf ⟨((-847, 1670, -7154), (2890,
    -6545, -1870), (-6754, -3010, 97)), 2, 3, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0192 : BasePool := (.node gPool3p74_pool74Part0190
    gPool3p74_pool74Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0193 : BasePool := (.leaf ⟨((-5489, 502, -4930), (-4090,
    3695, 4930), (2798, 6386, -2465)), 2, 4, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0194 : BasePool := (.leaf ⟨((-6785, -2270, -1870),
    (-1198,
    -2161, 6970), (-2686, 6698, 1615)), 2, 4, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0195 : BasePool := (.node gPool3p74_pool74Part0193
    gPool3p74_pool74Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0196 : BasePool := (.node gPool3p74_pool74Part0192
    gPool3p74_pool74Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0197 : BasePool := (.leaf ⟨((-5185, 638, -5234), (-1870,
    6641, 2662), (4930, 3190, -4495)), 2, 6,
    18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0198 : BasePool := (.leaf ⟨((145, 5510, 4930), (-2042,
    4769,
    -5270), (-7106, -1258, 1615)), 3, 1, 4,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0199 : BasePool := (.node gPool3p74_pool74Part0197
    gPool3p74_pool74Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0200 : BasePool := (.leaf ⟨((-4223, -3214, -5150),
    (-5714,
    4223, 2050), (2050, 5150, -4895)), 3, 1,
    7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0201 : BasePool := (.leaf ⟨((1073, -4286, 5930), (4814,
    4927, 2690), (-5510, 3470, 3505)), 3, 1, 14,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0202 : BasePool := (.node gPool3p74_pool74Part0200
    gPool3p74_pool74Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0203 : BasePool := (.node gPool3p74_pool74Part0199
    gPool3p74_pool74Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0204 : BasePool := (.node gPool3p74_pool74Part0196
    gPool3p74_pool74Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0205 : BasePool := (.leaf ⟨((-6001, -170, -4318), (3382,
    4415, -4874), (2690, -5930,
    -3505)), 3, 2, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0206 : BasePool := (.leaf ⟨((-145, -2630, -6910), (7366,
    545, -362), (638, -6890, 2609)),
    3, 2, 16, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0207 : BasePool := (.node gPool3p74_pool74Part0205
    gPool3p74_pool74Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0208 : BasePool := (.leaf ⟨((-2353, 754, -6970), (6946,
    1247, -2210), (950, -7250,
    -1105)), 3, 4, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0209 : BasePool := (.leaf ⟨((-1601, -1882, 6970), (-5930,
    4415, -170), (-4118, -5626,
    -2465)), 3, 4, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0210 : BasePool := (.node gPool3p74_pool74Part0208
    gPool3p74_pool74Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0211 : BasePool := (.node gPool3p74_pool74Part0207
    gPool3p74_pool74Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0212 : BasePool := (.leaf ⟨((-2095, 6022, 3746), (-4790,
    1679, -5378),
    (-5230, -3950, 3425)), 3, 5, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0213 : BasePool := (.leaf ⟨((401, 4318, -5990), (-3470,
    -5185, -3970),
    (-6518, 3026, 1745)), 4, 1, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0214 : BasePool := (.node gPool3p74_pool74Part0212
    gPool3p74_pool74Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0215 : BasePool := (.leaf ⟨((-4097, 2210, -5746), (6110,
    2305,
    -3470), (754, -6670, -3103)), 4, 2, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0216 : BasePool := (.leaf ⟨((-1951, -782, 7090), (2210,
    -7055,
    -170), (6782, 2074, 2095)), 4, 4, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0217 : BasePool := (.node gPool3p74_pool74Part0215
    gPool3p74_pool74Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0218 : BasePool := (.node gPool3p74_pool74Part0214
    gPool3p74_pool74Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0219 : BasePool := (.node gPool3p74_pool74Part0211
    gPool3p74_pool74Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0220 : BasePool := (.node gPool3p74_pool74Part0204
    gPool3p74_pool74Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0221 : BasePool := (.leaf ⟨((-5311,
    3298, -3950), (-670, 5185, 5230), (5102, 4114, -3425)), 4, 4, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0222 : BasePool := (.leaf ⟨((-3695, -5410,
    -3430), (1490, -4577, 5614), (-6230, 2114, 3377)), 4, 5, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0223 : BasePool := (.node gPool3p74_pool74Part0221
    gPool3p74_pool74Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0224 : BasePool := (.leaf ⟨((-3295,
    1090, 6530), (-5510, -4495, -2030), (3670, -5770, 2815)), 3, 0, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0225 : BasePool := (.leaf ⟨((5455, 1234,
    -4838), (-4930, 2465, -4930), (790, 6862, 2641)), 1, 5, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0226 : BasePool := (.node gPool3p74_pool74Part0224
    gPool3p74_pool74Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0227 : BasePool := (.node gPool3p74_pool74Part0223
    gPool3p74_pool74Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0228 : BasePool := (.leaf ⟨((-2975, -2822, 6154), (-2650,
    6671, 1778), (-6230, -1490, -3695)), 1, 5, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0229 : BasePool := (.leaf ⟨((6305, -3730, 1010), (3170,
    3887, -5434), (2210, 5066, 4913)), 1, 5, 6, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0230 : BasePool := (.node gPool3p74_pool74Part0228
    gPool3p74_pool74Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0231 : BasePool := (.leaf ⟨((2575, -1454, 6778), (-2270,
    6655, 2290), (-6550, -2878, 1871)), 1, 5, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0232 : BasePool := (.leaf ⟨((-6785, 1870, 2270), (2686,
    1615, 6698), (1198, 6970, -2161)), 2, 2, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0233 : BasePool := (.node gPool3p74_pool74Part0231
    gPool3p74_pool74Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0234 : BasePool := (.node gPool3p74_pool74Part0230
    gPool3p74_pool74Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0235 : BasePool := (.node gPool3p74_pool74Part0227
    gPool3p74_pool74Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0236 : BasePool := (.leaf ⟨((-1073, -670, 7286), (7250,
    895,
    1150), (-986, 7310, 527)), 4, 2, 5, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0237 : BasePool := (.leaf ⟨((-4495, 5770, 1090), (5626,
    4625, -1282), (-1682, 50, -7201)), 4, 2, 14, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0238 : BasePool := (.node gPool3p74_pool74Part0236
    gPool3p74_pool74Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0239 : BasePool := (.leaf ⟨((49, 4610, -5782), (4418,
    -4655,
    -3674), (-5930, -3430, -2785)), 4, 3, 15, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0240 : BasePool := (.leaf ⟨((3285, -4356, 4992), (5220,
    5133, 1044), (-4080, 3060, 5355)), 0, 5, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0241 : BasePool := (.node gPool3p74_pool74Part0239
    gPool3p74_pool74Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0242 : BasePool := (.node gPool3p74_pool74Part0238
    gPool3p74_pool74Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0243 : BasePool := (.leaf ⟨((-5215, -4130, 3230), (4318,
    -799, 5950), (-2974, 6082, 2975)), 3, 4,
    1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0244 : BasePool := (.leaf ⟨((2975, 406, 6758), (5270,
    4495,
    -2590), (-4250, 5858, 1519)), 3, 5, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0245 : BasePool := (.node gPool3p74_pool74Part0243
    gPool3p74_pool74Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0246 : BasePool := (.leaf ⟨((2465, -4118, -5626), (-6970,
    -1601, -1882), (-170, 5930, -4415)), 3, 6, 18,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0247 : BasePool := (.leaf ⟨((-6721, -1078, -2890),
    (-1910,
    6895, 1870), (2422, 2446, -6545)), 1, 1, 4,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0248 : BasePool := (.node gPool3p74_pool74Part0246
    gPool3p74_pool74Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0249 : BasePool := (.node gPool3p74_pool74Part0245
    gPool3p74_pool74Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0250 : BasePool := (.node gPool3p74_pool74Part0242
    gPool3p74_pool74Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0251 : BasePool := (.node gPool3p74_pool74Part0235
    gPool3p74_pool74Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0252 : BasePool := (.node gPool3p74_pool74Part0220
    gPool3p74_pool74Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0253 : BasePool := (.node gPool3p74_pool74Part0189
    gPool3p74_pool74Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0254 : BasePool := (.node gPool3p74_pool74Part0126
    gPool3p74_pool74Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0255 : BasePool := (.leaf ⟨((6785, 2938, 134),
    (-2570, 5759, 3862), (1430, -3590, 6305)), 3, 5, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0256 : BasePool := (.leaf ⟨((-401, -4682, 5710),
    (-7190, -1055, -1370), (1682, -5626, -4495)), 1, 4, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0257 : BasePool := (.node gPool3p74_pool74Part0255
    gPool3p74_pool74Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0258 : BasePool := (.leaf ⟨((-1615, 6830,
    -2330), (-2686, -2785, -6302), (-6698, -530, 3089)), 2, 3, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0259 : BasePool := (.leaf ⟨((145, 5510,
    4930), (-2290, -4655, 5270), (7030, -1630, 1615)), 3, 0, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0260 : BasePool := (.node gPool3p74_pool74Part0258
    gPool3p74_pool74Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0261 : BasePool := (.node gPool3p74_pool74Part0257
    gPool3p74_pool74Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0262 : BasePool := (.leaf ⟨((1615, -1870, -6970), (5678,
    -4079, 2410), (-4454, -5878, 545)), 4, 4, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0263 : BasePool := (.leaf ⟨((-4223, -86, 6070), (-5914,
    1727, -4090), (-1370, -7190, -1055)), 1, 4, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0264 : BasePool := (.node gPool3p74_pool74Part0262
    gPool3p74_pool74Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0265 : BasePool := (.leaf ⟨((1105, 6970, 2210), (-6694,
    65,
    3142), (2942, -2470, 6319)), 2, 3, 5, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0266 : BasePool := (.leaf ⟨((6257, 3926, 350), (1274,
    -1393,
    -7150), (-3730, 6110, -1855)), 1, 1, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0267 : BasePool := (.node gPool3p74_pool74Part0265
    gPool3p74_pool74Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0268 : BasePool := (.node gPool3p74_pool74Part0264
    gPool3p74_pool74Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0269 : BasePool := (.node gPool3p74_pool74Part0261
    gPool3p74_pool74Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0270 : BasePool := (.leaf ⟨((5423, 4370, 2486), (4930,
    -3905, -3890), (-986, 4510, -5777)), 1, 3,
    18, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0271 : BasePool := (.leaf ⟨((-6385, -3178, -1954), (3130,
    -6671, 622), (-2030, -290, 7105)), 1, 5, 8,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0272 : BasePool := (.node gPool3p74_pool74Part0270
    gPool3p74_pool74Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0273 : BasePool := (.leaf ⟨((-4415, 3694, 4642), (5630,
    785,
    4730), (1870, 6358, -3281)), 1, 5, 12,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0274 : BasePool := (.leaf ⟨((-5345, 3010, -4130), (4690,
    5263, -2234), (2030, -4234, -5713)), 1, 6, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0275 : BasePool := (.node gPool3p74_pool74Part0273
    gPool3p74_pool74Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0276 : BasePool := (.node gPool3p74_pool74Part0272
    gPool3p74_pool74Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0277 : BasePool := (.leaf ⟨((5105, 50, -5350), (4990,
    2623,
    4786), (1930, -6914, 1777)), 1, 6, 9,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0278 : BasePool := (.leaf ⟨((-6641, 2662, -1870), (3190,
    4495, -4930), (-638, -5234, -5185)), 2, 1, 1, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0279 : BasePool := (.node gPool3p74_pool74Part0277
    gPool3p74_pool74Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0280 : BasePool := (.leaf ⟨((3409, -3338, -5650), (-70,
    -6385, 3730), (-6562, -1666, -2975)), 2, 1, 8,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0281 : BasePool := (.leaf ⟨((-2639, 4798, 4970), (6670,
    385,
    3170), (1798, 5614, -4465)), 2, 1, 14, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0282 : BasePool := (.node gPool3p74_pool74Part0280
    gPool3p74_pool74Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0283 : BasePool := (.node gPool3p74_pool74Part0279
    gPool3p74_pool74Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0284 : BasePool := (.node gPool3p74_pool74Part0276
    gPool3p74_pool74Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0285 : BasePool := (.node gPool3p74_pool74Part0269
    gPool3p74_pool74Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0286 : BasePool := (.leaf ⟨((-3679, 3878, 5110), (-4550,
    2575, -5230), (-4522, -5746,
    1105)), 2, 1, 15, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0287 : BasePool := (.leaf ⟨((-4159, -3430, 5062), (-3562,
    6335, 1366), (-4970, -1670,
    -5215)), 2, 3, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0288 : BasePool := (.node gPool3p74_pool74Part0286
    gPool3p74_pool74Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0289 : BasePool := (.leaf ⟨((5615, 2630, 4030), (-4454,
    5185, 2822), (-1822,
    -4570, 5521)), 2, 3, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0290 : BasePool := (.leaf ⟨((-6385, -2182, -3026),
    (-3670,
    4751, 4318), (670, 5230,
    -5185)), 2, 5, 4, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0291 : BasePool := (.node gPool3p74_pool74Part0289
    gPool3p74_pool74Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0292 : BasePool := (.node gPool3p74_pool74Part0288
    gPool3p74_pool74Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0293 : BasePool := (.leaf ⟨((-6545, -3434, -238), (-470,
    385, 7370),
    (-3410, 6538, -559)), 2, 6, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0294 : BasePool := (.leaf ⟨((-5185, 3674, -3782), (170,
    -5185, -5270),
    (-5270, -3782, 3551)), 2, 6, 17, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0295 : BasePool := (.node gPool3p74_pool74Part0293
    gPool3p74_pool74Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0296 : BasePool := (.leaf ⟨((-7055, 2158, 506), (2210,
    6719,
    2158),
    (170, 2210, -7055)), 2, 6, 18, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0297 : BasePool := (.leaf ⟨((833, -7106, -1870), (-4994,
    833, -5390), (5390,
    1870, -4705)), 3, 1, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0298 : BasePool := (.node gPool3p74_pool74Part0296
    gPool3p74_pool74Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0299 : BasePool := (.node gPool3p74_pool74Part0295
    gPool3p74_pool74Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0300 : BasePool := (.node gPool3p74_pool74Part0292
    gPool3p74_pool74Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0301 : BasePool := (.leaf ⟨((3631, -6442, -50), (4010,
    2305,
    -5770), (5042, 2806, 4625)), 3, 1, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0302 : BasePool := (.leaf ⟨((-7183, -1694, 470), (-1294,
    6433, 3410),
    (-1190, 3230, -6545)), 3, 1, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0303 : BasePool := (.node gPool3p74_pool74Part0301
    gPool3p74_pool74Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0304 : BasePool := (.leaf ⟨((-5615, 4130, 2470), (4802,
    4561, 3290),
    (314, 4102, -6145)), 3, 1, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0305 : BasePool := (.leaf ⟨((-5537, -3850, 3034), (2470,
    -6145, -3290),
    (4234, -1450, 5887)), 3, 2, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0306 : BasePool := (.node gPool3p74_pool74Part0304
    gPool3p74_pool74Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0307 : BasePool := (.node gPool3p74_pool74Part0303
    gPool3p74_pool74Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0308 : BasePool := (.leaf ⟨((335, 3970, 6230), (6034,
    -3745,
    2062), (4262, 4990, -3409)), 3, 2, 7, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0309 : BasePool := (.leaf ⟨((4207, 1910, -5774), (-2650,
    6895, 350),
    (5474, 1870, 4607)), 3, 2, 8, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0310 : BasePool := (.node gPool3p74_pool74Part0308
    gPool3p74_pool74Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0311 : BasePool := (.leaf ⟨((-7391, 50, 238), (-238,
    -2975,
    -6766),
    (50, -6770, 2975)), 3, 3, 4, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0312 : BasePool := (.leaf ⟨((3521, -2030, -6178), (-5678,
    2465, -4046), (3170,
    6670, -385)), 3, 3, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0313 : BasePool := (.node gPool3p74_pool74Part0311
    gPool3p74_pool74Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0314 : BasePool := (.node gPool3p74_pool74Part0310
    gPool3p74_pool74Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0315 : BasePool := (.node gPool3p74_pool74Part0307
    gPool3p74_pool74Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0316 : BasePool := (.node gPool3p74_pool74Part0300
    gPool3p74_pool74Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0317 : BasePool := (.node gPool3p74_pool74Part0285
    gPool3p74_pool74Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0318 : BasePool := (.leaf ⟨((-3793, 5710,
    2774), (530, 3505, -6490), (-6326, -3130, -2207)), 3, 3, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0319 : BasePool := (.leaf ⟨((4145, -4730, 3890),
    (-6074, -3775, 1882), (782, -4250, -6001)), 3, 3, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0320 : BasePool := (.node gPool3p74_pool74Part0318
    gPool3p74_pool74Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0321 : BasePool := (.leaf ⟨((-6815, -2338,
    1666), (2030, -6959, -1462), (2030, -890, 7055)), 3, 5, 4, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0322 : BasePool := (.leaf ⟨((-4895, -1450, 5350),
    (2890, 5423, 4114), (-4730, 4814, -3023)), 3, 5, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0323 : BasePool := (.node gPool3p74_pool74Part0321
    gPool3p74_pool74Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0324 : BasePool := (.node gPool3p74_pool74Part0320
    gPool3p74_pool74Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0325 : BasePool := (.leaf ⟨((-4655, 3674,
    -4418), (3430, -2785, -5930), (-4610, -5782, 49)), 3, 5, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0326 : BasePool := (.leaf ⟨((2465, -6902, 986),
    (6230, 1711, -3598), (3130, 2030, 6385)), 3, 6, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0327 : BasePool := (.node gPool3p74_pool74Part0325
    gPool3p74_pool74Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0328 : BasePool := (.leaf ⟨((5345, -1190, -4970),
    (1498, -6511, 3170), (-4886, -3298, -4465)), 4, 1, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0329 : BasePool := (.leaf ⟨((7135, 230, -1930), (1178,
    5329, 4990), (1546, -5122, 5105)), 4, 1, 7, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0330 : BasePool := (.node gPool3p74_pool74Part0328
    gPool3p74_pool74Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0331 : BasePool := (.node gPool3p74_pool74Part0327
    gPool3p74_pool74Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0332 : BasePool := (.node gPool3p74_pool74Part0324
    gPool3p74_pool74Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0333 : BasePool := (.leaf ⟨((2735,
    -3470, -5930), (-478, 6271, -3890), (6854, 1822, 2095)), 4, 1, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0334 : BasePool := (.leaf ⟨((-5887,
    -4466, -290), (-4066, 5137, 3430), (-1870, 2890, -6545)), 4, 1, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0335 : BasePool := (.node gPool3p74_pool74Part0333
    gPool3p74_pool74Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0336 : BasePool := (.leaf ⟨((7135, -1930, 230), (1546,
    5105,
    -5122), (1178, 4990, 5329)), 4, 2, 6, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0337 : BasePool := (.leaf ⟨((-1871,
    6110, 3722), (-7022, -2305, 254), (1370, -3470, 6385)), 4, 2, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0338 : BasePool := (.node gPool3p74_pool74Part0336
    gPool3p74_pool74Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0339 : BasePool := (.node gPool3p74_pool74Part0335
    gPool3p74_pool74Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0340 : BasePool := (.leaf ⟨((6913, -2590, 434), (2030,
    4495,
    -5510), (1666, 5270, 4913)), 4, 2, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0341 : BasePool := (.leaf ⟨((-5665,
    -4730, -470), (1126, -625, -7282), (4618, -5650, 1199)), 4, 2, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0342 : BasePool := (.node gPool3p74_pool74Part0340
    gPool3p74_pool74Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0343 : BasePool := (.leaf ⟨((-4097, 5510, -2746), (-4250,
    -145, 6050), (4454, 4930, 3247)), 4, 2, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0344 : BasePool := (.leaf ⟨((4031, -5510, 2842), (5642,
    1855, -4406), (2570, 4570, 5215)), 4, 3, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0345 : BasePool := (.node gPool3p74_pool74Part0343
    gPool3p74_pool74Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0346 : BasePool := (.node gPool3p74_pool74Part0342
    gPool3p74_pool74Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0347 : BasePool := (.node gPool3p74_pool74Part0339
    gPool3p74_pool74Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0348 : BasePool := (.node gPool3p74_pool74Part0332
    gPool3p74_pool74Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0349 : BasePool := (.leaf ⟨((-2975, 986, 6698), (6230,
    -2465, 3130), (2650, 6902, 161)), 4,
    5, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0350 : BasePool := (.leaf ⟨((6145, 3950, -1150), (2210,
    -4913, -5066), (-3470, 3866, -5263)), 4, 6, 8,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0351 : BasePool := (.node gPool3p74_pool74Part0349
    gPool3p74_pool74Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0352 : BasePool := (.leaf ⟨((6335, 2030, 3230), (1742,
    4031,
    -5950), (-3394, 5858, 2975)), 1, 1, 1,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0353 : BasePool := (.leaf ⟨((-6385, 3026, -2182), (-670,
    -5185, -5230), (-3670, -4318, 4751)), 1, 5, 3,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0354 : BasePool := (.node gPool3p74_pool74Part0352
    gPool3p74_pool74Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0355 : BasePool := (.node gPool3p74_pool74Part0351
    gPool3p74_pool74Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0356 : BasePool := (.leaf ⟨((7105, 1798, -986), (1610,
    -2689, 6698), (1270, -6650, -2975)),
    1, 5, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0357 : BasePool := (.leaf ⟨((-4367, -4706, -3670),
    (-5794,
    4433, 1210), (1430, 3590, -6305)), 2, 1,
    9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0358 : BasePool := (.node gPool3p74_pool74Part0356
    gPool3p74_pool74Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0359 : BasePool := (.leaf ⟨((-5521, -4030, -2822), (1822,
    -5615, 4454), (-4570, 2630, 5185)), 2,
    3, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0360 : BasePool := (.leaf ⟨((4879, -3230, -4522), (722,
    6335, -3746), (5510, 2030, 4495)), 2, 3, 5,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0361 : BasePool := (.node gPool3p74_pool74Part0359
    gPool3p74_pool74Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0362 : BasePool := (.node gPool3p74_pool74Part0358
    gPool3p74_pool74Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0363 : BasePool := (.node gPool3p74_pool74Part0355
    gPool3p74_pool74Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0364 : BasePool := (.leaf ⟨((-3505, 5930, -2690), (-5510,
    -1073, 4814), (3470, 4286,
    4927)), 2, 6, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0365 : BasePool := (.leaf ⟨((-3551, 5270, -3782), (3782,
    5185, 3674), (5270, -170,
    -5185)), 3, 3, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0366 : BasePool := (.node gPool3p74_pool74Part0364
    gPool3p74_pool74Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0367 : BasePool := (.leaf ⟨((4321, 5510, -2378), (922,
    -3505, -6446), (-5930,
    3470, -2735)), 3, 3, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0368 : BasePool := (.leaf ⟨((-5983, -590, -4306), (2290,
    -6655, -2270), (-3694,
    -3170, 5567)), 3, 3, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0369 : BasePool := (.node gPool3p74_pool74Part0367
    gPool3p74_pool74Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0370 : BasePool := (.node gPool3p74_pool74Part0366
    gPool3p74_pool74Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0371 : BasePool := (.leaf ⟨((5375, -5066, 362), (-4730,
    -5185,
    -2330), (1850, 1462, -7009)), 3, 5, 2, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0372 : BasePool := (.leaf ⟨((-1297, 6154, -3890), (-1654,
    -4097,
    -5930), (-7090, -170, 2095)), 4, 1, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0373 : BasePool := (.node gPool3p74_pool74Part0371
    gPool3p74_pool74Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0374 : BasePool := (.leaf ⟨((-5089, 1330, -5198), (-1198,
    -7265, -686), (-5230, 370, 5215)), 4, 3, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0375 : BasePool := (.leaf ⟨((-4801, 1090, 5518), (782,
    -7055,
    2074), (5570, 1930, 4465)), 4, 3, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0376 : BasePool := (.node gPool3p74_pool74Part0374
    gPool3p74_pool74Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0377 : BasePool := (.node gPool3p74_pool74Part0373
    gPool3p74_pool74Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0378 : BasePool := (.node gPool3p74_pool74Part0370
    gPool3p74_pool74Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0379 : BasePool := (.node gPool3p74_pool74Part0363
    gPool3p74_pool74Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0380 : BasePool := (.node gPool3p74_pool74Part0348
    gPool3p74_pool74Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0381 : BasePool := (.node gPool3p74_pool74Part0317
    gPool3p74_pool74Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0382 : BasePool := (.leaf ⟨((-6815, -2254, 1778), (2030,
    -545, 7090), (-2030, 7022, 1121)), 4, 5, 6, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0383 : BasePool := (.leaf ⟨((6655, -2374, -2182), (470,
    5665, -4730), (3190, 4118, 5249)), 4, 5, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0384 : BasePool := (.node gPool3p74_pool74Part0382
    gPool3p74_pool74Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0385 : BasePool := (.leaf ⟨((1105, 4250, -5950), (3590,
    4927, 4186), (6370, -3514, -1327)), 4, 5, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0386 : BasePool := (.leaf ⟨((65,
    7306, -1142), (-2470, -1055, -6890), (-6970, 442, 2431)), 4, 5, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0387 : BasePool := (.node gPool3p74_pool74Part0385
    gPool3p74_pool74Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0388 : BasePool := (.node gPool3p74_pool74Part0384
    gPool3p74_pool74Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0389 : BasePool := (.leaf ⟨((6305, -1010, 3730), (-2210,
    4913, 5066), (-3170, -5434, 3887)), 4, 6, 6, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0390 : BasePool := (.leaf ⟨((-1825, -6770, 2350), (-4250,
    2975, 5270), (-5770, -50, -4625)), 4, 0, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0391 : BasePool := (.node gPool3p74_pool74Part0389
    gPool3p74_pool74Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0392 : BasePool := (.leaf ⟨((-2595, 3240, -6120), (-6120,
    -4131, 408), (-3240, 5208, 4131)), 0, 6, 1, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0393 : BasePool := (.leaf ⟨((4625, -2350, 5270), (3502,
    6511, -170), (-4586, 2602, 5185)), 1, 1, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0394 : BasePool := (.node gPool3p74_pool74Part0392
    gPool3p74_pool74Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0395 : BasePool := (.node gPool3p74_pool74Part0391
    gPool3p74_pool74Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0396 : BasePool := (.node gPool3p74_pool74Part0388
    gPool3p74_pool74Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0397 : BasePool := (.leaf ⟨((6145, 3950, 1150), (2210,
    -4913, 5066), (3470, -3866, -5263)), 3, 5,
    7, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0398 : BasePool := (.leaf ⟨((-2465, -6902, -986), (-2030,
    1711, -6902), (6670, -2030, -2465)), 1, 5, 1,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0399 : BasePool := (.node gPool3p74_pool74Part0397
    gPool3p74_pool74Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0400 : BasePool := (.leaf ⟨((-7245, -1428, 396), (-780,
    5355, 5040), (-1260, 4896, -5397)), 0, 5, 3,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0401 : BasePool := (.leaf ⟨((-1297, 6154, 3890), (-1654,
    -4097, 5930), (7090, 170, 2095)), 3, 1, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0402 : BasePool := (.node gPool3p74_pool74Part0400
    gPool3p74_pool74Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0403 : BasePool := (.node gPool3p74_pool74Part0399
    gPool3p74_pool74Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0404 : BasePool := (.leaf ⟨((4303, -2050, -5654), (3410,
    -4895, 4370), (-4954, -5150, -1903)), 3,
    3, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0405 : BasePool := (.leaf ⟨((5615, 1646, -4522), (4130,
    -5215, 3230), (-2470, -4978, -4879)), 1, 5, 1,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0406 : BasePool := (.node gPool3p74_pool74Part0404
    gPool3p74_pool74Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0407 : BasePool := (.leaf ⟨((847, 7346, -70), (7246,
    -847,
    -1210), (-1210, 70, -7295)), 4, 1, 7,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0408 : BasePool := (.leaf ⟨((6511, 170, 3502), (502,
    7265,
    -1286), (-3470, 1370, 6385)), 3, 3, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0409 : BasePool := (.node gPool3p74_pool74Part0407
    gPool3p74_pool74Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0410 : BasePool := (.node gPool3p74_pool74Part0406
    gPool3p74_pool74Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0411 : BasePool := (.node gPool3p74_pool74Part0403
    gPool3p74_pool74Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0412 : BasePool := (.node gPool3p74_pool74Part0396
    gPool3p74_pool74Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0413 : BasePool := (.leaf ⟨((-175, 7258, 1406), (6650,
    769,
    -3142), (-3230, 1190,
    -6545)), 3, 6, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0414 : BasePool := (.leaf ⟨((1995, 6660, 2520), (4284,
    -3213, 5100), (5688, 84, -4725)),
    0, 1, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0415 : BasePool := (.node gPool3p74_pool74Part0413
    gPool3p74_pool74Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0416 : BasePool := (.leaf ⟨((3775, 6074, 1882), (4730,
    -4145, 3890), (4250, -782, -6001)),
    3, 5, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0417 : BasePool := (.leaf ⟨((-3695, -3430, 5410), (-6230,
    3377, -2114), (-1490, -5614, -4577)), 3,
    5, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0418 : BasePool := (.node gPool3p74_pool74Part0416
    gPool3p74_pool74Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0419 : BasePool := (.node gPool3p74_pool74Part0415
    gPool3p74_pool74Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0420 : BasePool := (.leaf ⟨((-6895, -1310, 2330), (350,
    -6833, -2806), (2650, -2506,
    6433)), 3, 6, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0421 : BasePool := (.leaf ⟨((-959, 4838, 5510), (-6170,
    -3535, 2030), (3962, -4334, 4495)),
    4, 1, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0422 : BasePool := (.node gPool3p74_pool74Part0420
    gPool3p74_pool74Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0423 : BasePool := (.leaf ⟨((-4607, -2926, -4990), (5474,
    -143, -4970), (1870, -6790,
    2255)), 4, 1, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0424 : BasePool := (.leaf ⟨((833, 1870, -7106), (-5390,
    -4705, -1870), (-4994, 5390, 833)),
    4, 2, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0425 : BasePool := (.node gPool3p74_pool74Part0423
    gPool3p74_pool74Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0426 : BasePool := (.node gPool3p74_pool74Part0422
    gPool3p74_pool74Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0427 : BasePool := (.node gPool3p74_pool74Part0419
    gPool3p74_pool74Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0428 : BasePool := (.leaf ⟨((-6545, 470, 3410), (-3434,
    -385, -6538),
    (-238, -7370, 559)), 4, 3, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0429 : BasePool := (.leaf ⟨((-545, 7022, -2254), (-7090,
    -1121, -1778),
    (-2030, 2030, 6815)), 4, 5, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0430 : BasePool := (.node gPool3p74_pool74Part0428
    gPool3p74_pool74Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0431 : BasePool := (.leaf ⟨((-7201, 1630, 418), (782,
    1615,
    7174),
    (1490, 7030, -1745)), 4, 3, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0432 : BasePool := (.leaf ⟨((-6655, -2890, 1430), (442,
    2431, 6970), (-3194,
    6358, -2015)), 1, 1, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0433 : BasePool := (.node gPool3p74_pool74Part0431
    gPool3p74_pool74Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0434 : BasePool := (.node gPool3p74_pool74Part0430
    gPool3p74_pool74Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0435 : BasePool := (.leaf ⟨((4705, -1870, -5390), (-286,
    -7055,
    2198), (-5698, -1190, -4561)), 3, 3, 2, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0436 : BasePool := (.leaf ⟨((5105, 4990, -1930), (-50,
    -2623,
    -6914), (-5350, 4786, -1777)), 3, 5, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0437 : BasePool := (.node gPool3p74_pool74Part0435
    gPool3p74_pool74Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0438 : BasePool := (.leaf ⟨((-4895, -5542, -106), (2890,
    -2431, -6358), (4730, -4250, 3775)), 4, 5, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0439 : BasePool := (.leaf ⟨((-1055, -6994, -2158), (4030,
    1265, -6070), (6110, -2042, 3631)), 4, 6, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0440 : BasePool := (.node gPool3p74_pool74Part0438
    gPool3p74_pool74Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0441 : BasePool := (.node gPool3p74_pool74Part0437
    gPool3p74_pool74Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0442 : BasePool := (.node gPool3p74_pool74Part0434
    gPool3p74_pool74Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0443 : BasePool := (.node gPool3p74_pool74Part0427
    gPool3p74_pool74Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0444 : BasePool := (.node gPool3p74_pool74Part0412
    gPool3p74_pool74Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0445 : BasePool := (.leaf ⟨((-2975, 1270, 6650), (6154,
    3535, 2078), (-2822, 6370, -2479)), 2, 3, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0446 : BasePool := (.leaf ⟨((145, 4930, -5510), (2386,
    5185,
    4702), (6998, -1870, -1489)), 1, 3, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0447 : BasePool := (.node gPool3p74_pool74Part0445
    gPool3p74_pool74Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0448 : BasePool := (.leaf ⟨((-1615, -5678, 4454), (6830,
    271, 2822), (-2330, 4730, 5185)), 3, 6, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0449 : BasePool := (.leaf ⟨((1343,
    5110, -5174), (1190, -5345, -4970), (-7174, 70, -1793)), 4, 3, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0450 : BasePool := (.node gPool3p74_pool74Part0448
    gPool3p74_pool74Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0451 : BasePool := (.node gPool3p74_pool74Part0447
    gPool3p74_pool74Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0452 : BasePool := (.leaf ⟨((-5903, 3046, 3250), (-4454,
    -4097, -4250), (50, -5350, 5105)), 1, 1, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0453 : BasePool := (.leaf ⟨((-6833, 2806, -350), (-2506,
    -6433, -2650), (-1310, -2330, 6895)), 1, 1, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0454 : BasePool := (.node gPool3p74_pool74Part0452
    gPool3p74_pool74Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0455 : BasePool := (.leaf ⟨((6671, 1490, 2822), (1778,
    3695,
    -6154), (-2650, 6230, 2975)), 1, 3, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0456 : BasePool := (.leaf ⟨((3151, 6670, -518), (-4318,
    2465, 5474), (5110, -2030, 4945)), 1, 3, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0457 : BasePool := (.node gPool3p74_pool74Part0455
    gPool3p74_pool74Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0458 : BasePool := (.node gPool3p74_pool74Part0454
    gPool3p74_pool74Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0459 : BasePool := (.node gPool3p74_pool74Part0451
    gPool3p74_pool74Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0460 : BasePool := (.leaf ⟨((-4945, 518, 5474), (-5110,
    -3151, -4318), (2030, -6670, 2465)), 1, 5,
    4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0461 : BasePool := (.leaf ⟨((5665, 3502, 3214), (1870,
    -6239, 3502), (4370, -1870, -5665)), 1, 6, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0462 : BasePool := (.node gPool3p74_pool74Part0460
    gPool3p74_pool74Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0463 : BasePool := (.leaf ⟨((-4321, 3422, 4930), (5630,
    4415, 1870), (-2078, 4846, -5185)), 2, 1, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0464 : BasePool := (.leaf ⟨((785, 5630, -4730), (7138,
    559,
    1850), (1766, -4762, -5375)), 2, 1, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0465 : BasePool := (.node gPool3p74_pool74Part0463
    gPool3p74_pool74Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0466 : BasePool := (.node gPool3p74_pool74Part0462
    gPool3p74_pool74Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0467 : BasePool := (.leaf ⟨((833, -1870, -7106), (5390,
    -4705, 1870), (-4994, -5390, 833)), 2, 2, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0468 : BasePool := (.leaf ⟨((-6671, -290, -3178), (622,
    7105, -1954), (3130, -2030, -6385)), 2, 2, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0469 : BasePool := (.node gPool3p74_pool74Part0467
    gPool3p74_pool74Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0470 : BasePool := (.leaf ⟨((-6335, -1670, -3430), (1366,
    5215, -5062), (3562, -4970, -4159)), 2, 2, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0471 : BasePool := (.leaf ⟨((6895, -2330, 1310), (406,
    4495,
    5858), (-2642, -5390, 4319)), 2, 2, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0472 : BasePool := (.node gPool3p74_pool74Part0470
    gPool3p74_pool74Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0473 : BasePool := (.node gPool3p74_pool74Part0469
    gPool3p74_pool74Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0474 : BasePool := (.node gPool3p74_pool74Part0466
    gPool3p74_pool74Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0475 : BasePool := (.node gPool3p74_pool74Part0459
    gPool3p74_pool74Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0476 : BasePool := (.leaf ⟨((7265, -1330, 370), (994,
    6415,
    3542), (-958, -3430,
    6481)), 2, 2, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0477 : BasePool := (.leaf ⟨((5263, 4690, 2234), (3010,
    -5345, 4130), (4234, -2030, -5713)),
    2, 2, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0478 : BasePool := (.node gPool3p74_pool74Part0476
    gPool3p74_pool74Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0479 : BasePool := (.leaf ⟨((-4097, -4250, 4454), (-5350,
    5105, -50), (-3046, -3250,
    -5903)), 2, 2, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0480 : BasePool := (.leaf ⟨((-6239, -3950, 398), (3502,
    -5825, -2914), (1870, -2270,
    6785)), 2, 2, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0481 : BasePool := (.node gPool3p74_pool74Part0479
    gPool3p74_pool74Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0482 : BasePool := (.node gPool3p74_pool74Part0478
    gPool3p74_pool74Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0483 : BasePool := (.leaf ⟨((3631, 6442, 50), (-4010,
    2305,
    -5770),
    (-5042, 2806, 4625)), 2, 4, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0484 : BasePool := (.leaf ⟨((-3695, -1490, 6230), (1778,
    6671, 2650), (-6154,
    2822, -2975)), 2, 4, 13, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0485 : BasePool := (.node gPool3p74_pool74Part0483
    gPool3p74_pool74Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0486 : BasePool := (.leaf ⟨((5105, -4990, 1930), (50,
    -2623,
    -6914), (5350,
    4786, -1777)), 2, 5, 7, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0487 : BasePool := (.leaf ⟨((2735, -478, -6854), (-3470,
    6271, -1822), (5930, 3890,
    2095)), 2, 5, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0488 : BasePool := (.node gPool3p74_pool74Part0486
    gPool3p74_pool74Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0489 : BasePool := (.node gPool3p74_pool74Part0485
    gPool3p74_pool74Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0490 : BasePool := (.node gPool3p74_pool74Part0482
    gPool3p74_pool74Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0491 : BasePool := (.leaf ⟨((-7295, 1210, -70), (70, 847,
    7346),
    (1210, 7246, -847)), 2, 5, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0492 : BasePool := (.leaf ⟨((-6305, 1010, 3730), (3662,
    3841, 5150), (-1234,
    6238, -3775)), 3, 1, 5, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0493 : BasePool := (.node gPool3p74_pool74Part0491
    gPool3p74_pool74Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0494 : BasePool := (.leaf ⟨((4145, 5410, 2870), (-3058,
    4831, -4690),
    (-5306, 1442, 4945)), 3, 1, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0495 : BasePool := (.leaf ⟨((2737, -2134, -6530), (3434,
    -5663, 3290),
    (-5950, -4250, -1105)), 3, 1, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0496 : BasePool := (.node gPool3p74_pool74Part0494
    gPool3p74_pool74Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0497 : BasePool := (.node gPool3p74_pool74Part0493
    gPool3p74_pool74Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0498 : BasePool := (.leaf ⟨((-2465, -6670, -2030),
    (-4318,
    3151, -5110), (5474, -518, -4945)), 3, 1, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0499 : BasePool := (.leaf ⟨((-1919, -7030, 1258), (-1258,
    1615, 7106), (-7030, 1630, -1615)), 3, 2, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0500 : BasePool := (.node gPool3p74_pool74Part0498
    gPool3p74_pool74Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0501 : BasePool := (.leaf ⟨((4847, 5110, -2254),
    (-3850, 895, -6250), (-4046, 5270, 3247)), 3, 2, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0502 : BasePool := (.leaf ⟨((-2479, -6650, 2078), (2822,
    -2975, -6154), (6370, -1270, 3535)), 3, 2, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0503 : BasePool := (.node gPool3p74_pool74Part0501
    gPool3p74_pool74Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0504 : BasePool := (.node gPool3p74_pool74Part0500
    gPool3p74_pool74Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0505 : BasePool := (.node gPool3p74_pool74Part0497
    gPool3p74_pool74Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0506 : BasePool := (.node gPool3p74_pool74Part0490
    gPool3p74_pool74Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0507 : BasePool := (.node gPool3p74_pool74Part0475
    gPool3p74_pool74Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0508 : BasePool := (.node gPool3p74_pool74Part0444
    gPool3p74_pool74Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0509 : BasePool := (.node gPool3p74_pool74Part0381
    gPool3p74_pool74Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p74_pool74Part0510 : BasePool := (.node gPool3p74_pool74Part0254
    gPool3p74_pool74Part0509)

/-- Generated certificate root. -/
noncomputable def pool74 : BasePool := gPool3p74_pool74Part0510

theorem pool74_ok : poolValid 17 29 dirs17 dirs29 pool74 = true := by
  decide +kernel

end Sun273568.Quad.Geo3
