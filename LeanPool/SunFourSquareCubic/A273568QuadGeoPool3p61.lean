/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable3

/-! # Quad Geo Pool3p61 -/

@[expose] public section

namespace Sun273568.Quad.Geo3
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool61` for the quad geo pool3p61 case. -/
noncomputable abbrev gPool3p61_pool61Part0000 : BasePool := (.leaf ⟨((435, 1044, -7308), (-180,
    -7317, -1056), (-7380, 240, -405)), 0, 5, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0001 : BasePool := (.leaf ⟨((6453, 3240, -1596), (3096,
    -6645,
    -972), (-1860, 180, -7155)), 0, 2, 12, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0002 : BasePool := (.node gPool3p61_pool61Part0000
    gPool3p61_pool61Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0003 : BasePool := (.leaf ⟨((-2595, -2952, 6264), (1080,
    6435, 3480), (-6840, 2136, -1827)), 0, 5, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0004 : BasePool := (.leaf ⟨((-2595, 2952, -6264), (-1080,
    6435,
    3480), (6840, 2136, -1827)), 0, 5, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0005 : BasePool := (.node gPool3p61_pool61Part0003
    gPool3p61_pool61Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0006 : BasePool := (.node gPool3p61_pool61Part0002
    gPool3p61_pool61Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0007 : BasePool := (.leaf ⟨((4365, -4620, 3780),
    (-5964, -3573, 2520), (252, -4536, -5835)), 0, 4, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0008 : BasePool := (.leaf ⟨((-3555, -1584, 6288),
    (5040, 3837, 3816), (-4080, 6120, -765)), 0, 5, 9, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0009 : BasePool := (.node gPool3p61_pool61Part0007
    gPool3p61_pool61Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0010 : BasePool := (.leaf ⟨((-1969, 6158, 3590),
    (-6530, -65, -3470), (-2858, -4094, 5455)), 1, 1, 15, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0011 : BasePool := (.leaf ⟨((5441, 4790, -1462),
    (-4262, 3295, -5066), (-2630, 4570, 5185)), 1, 2, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0012 : BasePool := (.node gPool3p61_pool61Part0010
    gPool3p61_pool61Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0013 : BasePool := (.node gPool3p61_pool61Part0009
    gPool3p61_pool61Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0014 : BasePool := (.node gPool3p61_pool61Part0006
    gPool3p61_pool61Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0015 : BasePool := (.leaf ⟨((-2207, 3130, -6326), (-6490,
    -3505, 530), (-2774, 5710, 3793)), 1, 2, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0016 : BasePool := (.leaf ⟨((-3425, -230, 6550), (-6554,
    145, -3422), (-22, -7390, -271)), 1, 2, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0017 : BasePool := (.node gPool3p61_pool61Part0015
    gPool3p61_pool61Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0018 : BasePool := (.leaf ⟨((3313, -6050, -2666), (5630,
    4145, -2410), (3466, -950, 6463)), 1, 2, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0019 : BasePool := (.leaf ⟨((1711, -6230, 3598), (6902,
    2465, 986), (-2030, 3130, 6385)), 1, 2, 15, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0020 : BasePool := (.node gPool3p61_pool61Part0018
    gPool3p61_pool61Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0021 : BasePool := (.node gPool3p61_pool61Part0017
    gPool3p61_pool61Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0022 : BasePool := (.leaf ⟨((-3199, -4390, 5018), (6118,
    -4145, 274), (2650, 4270, 5425)), 1, 2, 16, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0023 : BasePool := (.leaf ⟨((4097, 6110, -754), (-2210,
    2305, 6670), (5746, -3470, 3103)), 1, 2, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0024 : BasePool := (.node gPool3p61_pool61Part0022
    gPool3p61_pool61Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0025 : BasePool := (.leaf ⟨((-5423, -986, 4930), (-5014,
    527, -5410), (370, -7310, -1055)), 1, 4, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0026 : BasePool := (.leaf ⟨((1247, 4454, -5770), (6554,
    -3247, -1090), (-3190, -4930, -4495)), 1, 4, 2, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0027 : BasePool := (.node gPool3p61_pool61Part0025
    gPool3p61_pool61Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0028 : BasePool := (.node gPool3p61_pool61Part0024
    gPool3p61_pool61Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0029 : BasePool := (.node gPool3p61_pool61Part0021
    gPool3p61_pool61Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0030 : BasePool := (.node gPool3p61_pool61Part0014
    gPool3p61_pool61Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0031 : BasePool := (.leaf ⟨((5105, 4310, 3170), (-4538,
    5809, -590), (-2834, -1538, 6655)),
    1, 4, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0032 : BasePool := (.leaf ⟨((-6721, -2422, 1910), (-2890,
    6545, -1870), (-1078, -2446, -6895)), 1,
    4, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0033 : BasePool := (.node gPool3p61_pool61Part0031
    gPool3p61_pool61Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0034 : BasePool := (.leaf ⟨((2465, 2030, -6670), (4318,
    -5999, -230), (-5474, -3818, -3185)),
    1, 4, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0035 : BasePool := (.leaf ⟨((-3185, -5198, 4186), (6670,
    -2639, 1798), (230, 4550, 5825)), 1, 5,
    8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0036 : BasePool := (.node gPool3p61_pool61Part0034
    gPool3p61_pool61Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0037 : BasePool := (.node gPool3p61_pool61Part0033
    gPool3p61_pool61Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0038 : BasePool := (.leaf ⟨((-145, 3950, -6250), (4930,
    -4607, -3026), (-5510, -4226,
    -2543)), 1, 5, 8, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0039 : BasePool := (.leaf ⟨((-7105, -2050, 50), (290,
    -1183,
    -7294), (2030, -7006, 1217)),
    1, 5, 16, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0040 : BasePool := (.node gPool3p61_pool61Part0038
    gPool3p61_pool61Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0041 : BasePool := (.leaf ⟨((4145, -5542, 2606), (-2410,
    -4369, -5458), (5630, 2210,
    -4255)), 1, 6, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0042 : BasePool := (.leaf ⟨((1055, -7306, -442), (2470,
    -65,
    6970), (-6890, -1142, 2431)),
    1, 6, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0043 : BasePool := (.node gPool3p61_pool61Part0041
    gPool3p61_pool61Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0044 : BasePool := (.node gPool3p61_pool61Part0040
    gPool3p61_pool61Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0045 : BasePool := (.node gPool3p61_pool61Part0037
    gPool3p61_pool61Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0046 : BasePool := (.leaf ⟨((-3295, 6530, -1090), (-6610,
    -3313, 134),
    (-370, 1034, 7313)), 1, 6, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0047 : BasePool := (.leaf ⟨((2305, -6110, -3470), (-2210,
    -4097, 5746),
    (-6670, -754, -3103)), 1, 6, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0048 : BasePool := (.node gPool3p61_pool61Part0046
    gPool3p61_pool61Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0049 : BasePool := (.leaf ⟨((-4495, -406, 5858), (2330,
    -6895,
    1310), (5390, 2642, 4319)), 1, 6, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0050 : BasePool := (.leaf ⟨((-6655, -3190, -470), (2182,
    -5249, 4730),
    (-2374, 4118, 5665)), 2, 1, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0051 : BasePool := (.node gPool3p61_pool61Part0049
    gPool3p61_pool61Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0052 : BasePool := (.node gPool3p61_pool61Part0048
    gPool3p61_pool61Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0053 : BasePool := (.leaf ⟨((3857, -5974, -2030), (-1574,
    1393, -7090), (6110, 4130, -545)), 2, 1, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0054 : BasePool := (.leaf ⟨((2641, -6362, 2690), (1910,
    -2095,
    -6830), (6638, 3134, 895)), 2, 1, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0055 : BasePool := (.node gPool3p61_pool61Part0053
    gPool3p61_pool61Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0056 : BasePool := (.leaf ⟨((-1055, -6890, -2470), (-442,
    -2431, 6970), (-7306, 1142, -65)), 2, 1, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0057 : BasePool := (.leaf ⟨((-3631, -2158, 6070), (6110,
    1055,
    4030), (-2042, 6994, 1265)), 2, 1, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0058 : BasePool := (.node gPool3p61_pool61Part0056
    gPool3p61_pool61Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0059 : BasePool := (.node gPool3p61_pool61Part0055
    gPool3p61_pool61Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0060 : BasePool := (.node gPool3p61_pool61Part0052
    gPool3p61_pool61Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0061 : BasePool := (.node gPool3p61_pool61Part0045
    gPool3p61_pool61Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0062 : BasePool := (.node gPool3p61_pool61Part0030
    gPool3p61_pool61Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0063 : BasePool := (.leaf ⟨((5423, 4814, 1450), (2686,
    -4577, 5150), (4250, -3250, -5105)), 2, 1, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0064 : BasePool := (.leaf ⟨((2479, 6370, 2822), (-2078,
    3535, -6154), (-6650, 1270, 2975)), 2, 2, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0065 : BasePool := (.node gPool3p61_pool61Part0063
    gPool3p61_pool61Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0066 : BasePool := (.leaf ⟨((1247, -5770, -4454), (3190,
    4495, -4930), (6554, -1090, 3247)), 2, 2, 1, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0067 : BasePool := (.leaf ⟨((-5185, -4930, 1870), (5234,
    -4495, 2662), (-638, 3190, 6641)), 2, 2, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0068 : BasePool := (.node gPool3p61_pool61Part0066
    gPool3p61_pool61Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0069 : BasePool := (.node gPool3p61_pool61Part0065
    gPool3p61_pool61Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0070 : BasePool := (.leaf ⟨((-1871, 6550, -2878), (-6778,
    -2575, -1454), (-2290, 2270, 6655)), 2, 2, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0071 : BasePool := (.leaf ⟨((-3233, -4010, 5306), (6650,
    -1855, 2650), (-106, 5930, 4417)), 2, 2, 8, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0072 : BasePool := (.node gPool3p61_pool61Part0070
    gPool3p61_pool61Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0073 : BasePool := (.leaf ⟨((-5887, -1450, 4234), (3290,
    -6145, 2470), (3034, 3850, 5537)), 2, 2, 11, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0074 : BasePool := (.leaf ⟨((2641, -1910, 6638), (-6362,
    2095, 3134), (-2690, -6830, -895)), 2, 2, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0075 : BasePool := (.node gPool3p61_pool61Part0073
    gPool3p61_pool61Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0076 : BasePool := (.node gPool3p61_pool61Part0072
    gPool3p61_pool61Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0077 : BasePool := (.node gPool3p61_pool61Part0069
    gPool3p61_pool61Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0078 : BasePool := (.leaf ⟨((-4913, -3950, 3866), (2210,
    -6145, -3470), (5066, -1150, 5263)), 2, 2,
    17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0079 : BasePool := (.leaf ⟨((2465, -3430, 6070), (-986,
    -6545, -3298), (6902, 290, -2639)), 2, 2, 17,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0080 : BasePool := (.node gPool3p61_pool61Part0078
    gPool3p61_pool61Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0081 : BasePool := (.leaf ⟨((-65, 2470, -6970), (3142,
    6319,
    2210), (6694, -2942, -1105)), 2, 4, 1,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0082 : BasePool := (.leaf ⟨((-2255, 6790, -1870), (6182,
    2849, 2890), (3374, -682, -6545)), 2, 4, 4, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0083 : BasePool := (.node gPool3p61_pool61Part0081
    gPool3p61_pool61Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0084 : BasePool := (.node gPool3p61_pool61Part0080
    gPool3p61_pool61Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0085 : BasePool := (.leaf ⟨((-1247, -6554, -3190), (5546,
    1247, -4730), (4730, -3190, 4705)), 2, 4,
    10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0086 : BasePool := (.leaf ⟨((-5185, -1870, 4930), (-4702,
    -1489, -5510), (2386, -6998, -145)), 2, 4, 12,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0087 : BasePool := (.node gPool3p61_pool61Part0085
    gPool3p61_pool61Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0088 : BasePool := (.leaf ⟨((671, 5822, 4510), (4510,
    -3905,
    4370), (5822, 2354, -3905)), 2, 4, 12,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0089 : BasePool := (.leaf ⟨((3361, -698, -6550), (-1930,
    -7135, -230), (-6298, 1814, -3425)), 2, 4, 15,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0090 : BasePool := (.node gPool3p61_pool61Part0088
    gPool3p61_pool61Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0091 : BasePool := (.node gPool3p61_pool61Part0087
    gPool3p61_pool61Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0092 : BasePool := (.node gPool3p61_pool61Part0084
    gPool3p61_pool61Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0093 : BasePool := (.node gPool3p61_pool61Part0077
    gPool3p61_pool61Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0094 : BasePool := (.leaf ⟨((3247, 2254, -6250), (-4046,
    -4847, -3850),
    (-5270, 5110, -895)), 2, 4, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0095 : BasePool := (.leaf ⟨((-5215, -2974, 4318), (-3230,
    -2975, -5950),
    (4130, -6082, 799)), 2, 5, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0096 : BasePool := (.node gPool3p61_pool61Part0094
    gPool3p61_pool61Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0097 : BasePool := (.leaf ⟨((-2305, -6670, -2210),
    (-3470,
    3103,
    -5746), (6110, -754, -4097)), 2, 5, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0098 : BasePool := (.leaf ⟨((785, -3694, 6358), (5630,
    4415,
    1870),
    (-4730, 4642, 3281)), 2, 5, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0099 : BasePool := (.node gPool3p61_pool61Part0097
    gPool3p61_pool61Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0100 : BasePool := (.node gPool3p61_pool61Part0096
    gPool3p61_pool61Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0101 : BasePool := (.leaf ⟨((895, -2690, 6830), (-1150,
    -6847, -2546), (7250, -754, -1247)), 2, 5, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0102 : BasePool := (.leaf ⟨((-2095, 7058, 694), (6610,
    1681,
    2858), (2570, 1430, -6785)), 2, 5, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0103 : BasePool := (.node gPool3p61_pool61Part0101
    gPool3p61_pool61Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0104 : BasePool := (.leaf ⟨((7105, 1450, -1450), (1610,
    -7183,
    706), (-1270, -994, -7217)), 2, 5, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0105 : BasePool := (.leaf ⟨((4145, 950, -6050), (-4730,
    5137, -2434),
    (3890, 5234, 3487)), 2, 5, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0106 : BasePool := (.node gPool3p61_pool61Part0104
    gPool3p61_pool61Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0107 : BasePool := (.node gPool3p61_pool61Part0103
    gPool3p61_pool61Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0108 : BasePool := (.node gPool3p61_pool61Part0100
    gPool3p61_pool61Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0109 : BasePool := (.leaf ⟨((895, 6490, -3430), (3850,
    2527, 5786), (6250, -2486, -3073)), 2, 5, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0110 : BasePool := (.leaf ⟨((-335, 6034, 4262), (-3970,
    -3745,
    4990), (6230, -2062, 3409)), 2, 5, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0111 : BasePool := (.node gPool3p61_pool61Part0109
    gPool3p61_pool61Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0112 : BasePool := (.leaf ⟨((-895, 3134, -6638), (-6830,
    2095, 1910), (2690, 6362, 2641)), 2, 5, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0113 : BasePool := (.leaf ⟨((2305, -6110, 3470), (-2210,
    -4097,
    -5746), (6670, 754, -3103)), 2, 5, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0114 : BasePool := (.node gPool3p61_pool61Part0112
    gPool3p61_pool61Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0115 : BasePool := (.node gPool3p61_pool61Part0111
    gPool3p61_pool61Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0116 : BasePool := (.leaf ⟨((-2095, 6362, -3134),
    (1910, -2641, -6638), (-6830, -2690, -895)), 2, 5, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0117 : BasePool := (.leaf ⟨((3905, 6278, 154), (-790,
    671, -7322), (-6230, 3850, 1025)), 2, 5, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0118 : BasePool := (.node gPool3p61_pool61Part0116
    gPool3p61_pool61Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0119 : BasePool := (.leaf ⟨((1745, -6862, 2134),
    (-5410, 191, 5038), (-4730, -2750, -4975)), 2, 5, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0120 : BasePool := (.leaf ⟨((-335, -6986, 2402),
    (-6230, -1025, -3850), (3970, -2198, -5839)), 2, 5, 15, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0121 : BasePool := (.node gPool3p61_pool61Part0119
    gPool3p61_pool61Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0122 : BasePool := (.node gPool3p61_pool61Part0118
    gPool3p61_pool61Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0123 : BasePool := (.node gPool3p61_pool61Part0115
    gPool3p61_pool61Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0124 : BasePool := (.node gPool3p61_pool61Part0108
    gPool3p61_pool61Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0125 : BasePool := (.node gPool3p61_pool61Part0093
    gPool3p61_pool61Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0126 : BasePool := (.node gPool3p61_pool61Part0062
    gPool3p61_pool61Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0127 : BasePool := (.leaf ⟨((-3745, -5902, -2414), (-290,
    -2639, 6902), (-6370, 3590, 1105)), 2, 6,
    4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0128 : BasePool := (.leaf ⟨((2975, -6562, 1666), (50,
    1841,
    7162), (-6770, -2870, 785)), 2, 6, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0129 : BasePool := (.node gPool3p61_pool61Part0127
    gPool3p61_pool61Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0130 : BasePool := (.leaf ⟨((-3745, -4990, 3970), (6370,
    -3137, 2066), (290, 4466, 5887)), 2, 6, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0131 : BasePool := (.leaf ⟨((-4495, 5858, 406), (-5390,
    -4319, 2642), (2330, 1310, 6895)), 2, 6, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0132 : BasePool := (.node gPool3p61_pool61Part0130
    gPool3p61_pool61Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0133 : BasePool := (.node gPool3p61_pool61Part0129
    gPool3p61_pool61Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0134 : BasePool := (.leaf ⟨((-1105, 7226, -1118), (-170,
    1105, 7310), (7310, 1118, 1)), 2, 6, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0135 : BasePool := (.leaf ⟨((2833, -106, -6830), (-4394,
    5633, -1910), (5230, 4790, 2095)), 3, 1, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0136 : BasePool := (.node gPool3p61_pool61Part0134
    gPool3p61_pool61Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0137 : BasePool := (.leaf ⟨((2609, 6862, 890), (-1870,
    1615,
    -6970), (-6662, 2234, 2305)), 3, 1, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0138 : BasePool := (.leaf ⟨((-2849, 6818, -290), (-6530,
    -2815, -2030), (-1982, -526, 7105)), 3, 1, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0139 : BasePool := (.node gPool3p61_pool61Part0137
    gPool3p61_pool61Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0140 : BasePool := (.node gPool3p61_pool61Part0136
    gPool3p61_pool61Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0141 : BasePool := (.node gPool3p61_pool61Part0133
    gPool3p61_pool61Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0142 : BasePool := (.leaf ⟨((-1055, -4090, 6070), (698,
    -6161, -4030), (7286, -2, 1265)), 3, 1, 10,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0143 : BasePool := (.leaf ⟨((-6319, -2942, -2470), (2210,
    1105, -6970), (3142, -6694, -65)), 3, 1, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0144 : BasePool := (.node gPool3p61_pool61Part0142
    gPool3p61_pool61Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0145 : BasePool := (.leaf ⟨((-5455, -3890, -3130), (4418,
    -1601, -5710), (2326, -6082, 3505)), 3, 1, 10,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0146 : BasePool := (.leaf ⟨((145, -7390, -230), (-3422,
    -271, 6550), (-6554, -22, -3425)), 3, 1, 10, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0147 : BasePool := (.node gPool3p61_pool61Part0145
    gPool3p61_pool61Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0148 : BasePool := (.node gPool3p61_pool61Part0144
    gPool3p61_pool61Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0149 : BasePool := (.leaf ⟨((4561, 2198, -5390), (1190,
    -7055, -1870), (-5698, 286, -4705)), 3, 1,
    11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0150 : BasePool := (.leaf ⟨((2353, -6946, -950), (-754,
    -1247, 7250), (-6970, -2210, -1105)), 3, 1, 11,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0151 : BasePool := (.node gPool3p61_pool61Part0149
    gPool3p61_pool61Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0152 : BasePool := (.leaf ⟨((-5551, -4718, -1270),
    (-3170,
    2015, 6370), (-3718, 5326, -3535)), 3, 1,
    12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0153 : BasePool := (.leaf ⟨((2785, 6830, -530), (6802,
    -2689, 1090), (814, -898, -7295)), 3, 1, 15,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0154 : BasePool := (.node gPool3p61_pool61Part0152
    gPool3p61_pool61Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0155 : BasePool := (.node gPool3p61_pool61Part0151
    gPool3p61_pool61Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0156 : BasePool := (.node gPool3p61_pool61Part0148
    gPool3p61_pool61Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0157 : BasePool := (.node gPool3p61_pool61Part0141
    gPool3p61_pool61Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0158 : BasePool := (.leaf ⟨((-2255, -4990, -4970), (7042,
    -1519, -1670),
    (106, -5242, 5215)), 3, 1, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0159 : BasePool := (.leaf ⟨((-337, 6634, -3250), (-1066,
    -3263, -6550),
    (-7310, 170, 1105)), 3, 1, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0160 : BasePool := (.node gPool3p61_pool61Part0158
    gPool3p61_pool61Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0161 : BasePool := (.leaf ⟨((2239, -7030, 502), (2602,
    335,
    -6914),
    (6550, 2270, 2575)), 3, 2, 6, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0162 : BasePool := (.leaf ⟨((6385, 3470, -1370), (-254,
    -2305, -7022), (-3722,
    6110, -1871)), 3, 2, 16, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0163 : BasePool := (.node gPool3p61_pool61Part0161
    gPool3p61_pool61Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0164 : BasePool := (.node gPool3p61_pool61Part0160
    gPool3p61_pool61Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0165 : BasePool := (.leaf ⟨((-1247, 2546, -6830), (754,
    -6847,
    -2690), (-7250, -1150, 895)), 3, 4, 6, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0166 : BasePool := (.leaf ⟨((2095, -2410, 6670), (-4118,
    5249, 3190),
    (-5774, -4618, 145)), 3, 4, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0167 : BasePool := (.node gPool3p61_pool61Part0165
    gPool3p61_pool61Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0168 : BasePool := (.leaf ⟨((1393, 3926, -6110), (1274,
    -6257,
    -3730), (-7150, -350, -1855)), 3, 4, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0169 : BasePool := (.leaf ⟨((3841, -6238, -1010), (-5150,
    -3775,
    3730), (-3662, -1234, -6305)), 3, 4, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0170 : BasePool := (.node gPool3p61_pool61Part0168
    gPool3p61_pool61Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0171 : BasePool := (.node gPool3p61_pool61Part0167
    gPool3p61_pool61Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0172 : BasePool := (.node gPool3p61_pool61Part0164
    gPool3p61_pool61Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0173 : BasePool := (.leaf ⟨((6655, 3194,
    442), (-1430, 2015, 6970), (2890, -6358, 2431)), 3, 5, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0174 : BasePool := (.leaf ⟨((-6305, -3046, -2378),
    (-3670, 3295, 5510), (-1210, 5878, -4321)), 3, 5, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0175 : BasePool := (.node gPool3p61_pool61Part0173
    gPool3p61_pool61Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0176 : BasePool := (.leaf ⟨((-1615, -4454,
    5678), (6970, 545, 2410), (-1870, 5878, 4079)), 3, 5, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0177 : BasePool := (.leaf ⟨((-5615, -502, 4786),
    (-2630, -5839, -3698), (4030, -4510, 4255)), 3, 6, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0178 : BasePool := (.node gPool3p61_pool61Part0176
    gPool3p61_pool61Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0179 : BasePool := (.node gPool3p61_pool61Part0175
    gPool3p61_pool61Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0180 : BasePool := (.leaf ⟨((2255,
    -6554, -2578), (6970, 2465, -170), (1010, -2378, 6929)), 3, 6, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0181 : BasePool := (.leaf ⟨((1855, 4010,
    -5930), (6650, -3233, -106), (-2650, -5306, -4417)), 3, 6, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0182 : BasePool := (.node gPool3p61_pool61Part0180
    gPool3p61_pool61Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0183 : BasePool := (.leaf ⟨((-1055,
    -2158, 6994), (6110, 3631, 2042), (-4030, 6070, 1265)), 3, 6, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0184 : BasePool := (.leaf ⟨((2641, 4838,
    -4930), (790, -5455, -4930), (-6862, 1234, -2465)), 4, 1, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0185 : BasePool := (.node gPool3p61_pool61Part0183
    gPool3p61_pool61Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0186 : BasePool := (.node gPool3p61_pool61Part0182
    gPool3p61_pool61Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0187 : BasePool := (.node gPool3p61_pool61Part0179
    gPool3p61_pool61Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0188 : BasePool := (.node gPool3p61_pool61Part0172
    gPool3p61_pool61Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0189 : BasePool := (.node gPool3p61_pool61Part0157
    gPool3p61_pool61Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0190 : BasePool := (.leaf ⟨((-4655, -5590, -1330), (-22,
    1729, -7190), (5746, -4522, -1105)), 4, 1,
    11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0191 : BasePool := (.leaf ⟨((-6001, -4118, -1310), (-170,
    2465, -6970), (4318, -5626, -2095)), 4, 1, 17,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0192 : BasePool := (.node gPool3p61_pool61Part0190
    gPool3p61_pool61Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0193 : BasePool := (.leaf ⟨((-5185, -2630, 4570), (1462,
    5441, 4790), (-5066, 4262, -3295)), 4, 1,
    17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0194 : BasePool := (.leaf ⟨((2465, -2030, 6670), (-4318,
    -5999, -230), (5474, -3818, -3185)), 4, 1, 18,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0195 : BasePool := (.node gPool3p61_pool61Part0193
    gPool3p61_pool61Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0196 : BasePool := (.node gPool3p61_pool61Part0192
    gPool3p61_pool61Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0197 : BasePool := (.leaf ⟨((-4577, 5150, -2686), (-3250,
    -5105, -4250), (-4814, -1450,
    5423)), 4, 2, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0198 : BasePool := (.leaf ⟨((-545, -6970, -2410), (4454,
    1615, -5678), (5878, -1870, 4079)),
    4, 2, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0199 : BasePool := (.node gPool3p61_pool61Part0197
    gPool3p61_pool61Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0200 : BasePool := (.leaf ⟨((-5489, -4930, -502), (2798,
    -2465, -6386), (4090, -4930,
    3695)), 4, 2, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0201 : BasePool := (.leaf ⟨((-6785, -1870, 2270), (-2686,
    1615, -6698), (1198, -6970,
    -2161)), 4, 2, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0202 : BasePool := (.node gPool3p61_pool61Part0200
    gPool3p61_pool61Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0203 : BasePool := (.node gPool3p61_pool61Part0199
    gPool3p61_pool61Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0204 : BasePool := (.node gPool3p61_pool61Part0196
    gPool3p61_pool61Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0205 : BasePool := (.leaf ⟨((4561, 4130, -4102), (4802,
    -5615,
    -314), (-3290, -2470, -6145)), 4, 2, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0206 : BasePool := (.leaf ⟨((-1681, 6610, -2858), (7058,
    2095,
    694), (1430, -2570, -6785)), 4, 2, 16, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0207 : BasePool := (.node gPool3p61_pool61Part0205
    gPool3p61_pool61Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0208 : BasePool := (.leaf ⟨((2431, 4250, -5542), (6358,
    -3775, -106), (-2890, -4730, -4895)), 4, 2, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0209 : BasePool := (.leaf ⟨((-2639, 6902, 290), (6070,
    2465,
    -3430), (-3298, -986, -6545)), 4, 4, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0210 : BasePool := (.node gPool3p61_pool61Part0208
    gPool3p61_pool61Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0211 : BasePool := (.node gPool3p61_pool61Part0207
    gPool3p61_pool61Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0212 : BasePool := (.leaf ⟨((2273, 6886, 1450),
    (-314, -1423, 7250), (7030, -2290, -145)), 4, 4, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0213 : BasePool := (.leaf ⟨((-5329, 5122, -230), (-4990,
    -5105, 1930), (1178, 1546, 7135)), 4, 4, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0214 : BasePool := (.node gPool3p61_pool61Part0212
    gPool3p61_pool61Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0215 : BasePool := (.leaf ⟨((4223, 5986, -1010), (2414,
    -527, 6970), (5570, -4310, -2255)), 4, 4, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0216 : BasePool := (.leaf ⟨((1393, -5974, 4130), (1574,
    -3857,
    -6110), (7090, 2030, 545)), 4, 4, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0217 : BasePool := (.node gPool3p61_pool61Part0215
    gPool3p61_pool61Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0218 : BasePool := (.node gPool3p61_pool61Part0214
    gPool3p61_pool61Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0219 : BasePool := (.node gPool3p61_pool61Part0211
    gPool3p61_pool61Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0220 : BasePool := (.node gPool3p61_pool61Part0204
    gPool3p61_pool61Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0221 : BasePool := (.leaf ⟨((4913,
    -434, -5510), (-1666, 6913, -2030), (5270, 2590, 4495)), 4, 4, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0222 : BasePool := (.leaf ⟨((1745, 2410,
    -6770), (-7030, 2017, -1094), (1490, 6694, 2767)), 4, 5, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0223 : BasePool := (.node gPool3p61_pool61Part0221
    gPool3p61_pool61Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0224 : BasePool := (.leaf ⟨((3295, 5510,
    -3670), (-4570, -1073, -5714), (-4790, 4814, 2927)), 4, 5, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0225 : BasePool := (.leaf ⟨((785, 7342, 406),
    (-6770, 881, -2842), (-2870, -70, 6815)), 4, 5, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0226 : BasePool := (.node gPool3p61_pool61Part0224
    gPool3p61_pool61Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0227 : BasePool := (.node gPool3p61_pool61Part0223
    gPool3p61_pool61Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0228 : BasePool := (.leaf ⟨((5825, 3778,
    -2546), (-3950, 2129, -5878), (-2270, 5990, 3695)), 4, 5, 8, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0229 : BasePool := (.leaf ⟨((1825, -4006,
    5942), (5770, -2815, -3670), (4250, 5542, 2431)), 4, 5, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0230 : BasePool := (.node gPool3p61_pool61Part0228
    gPool3p61_pool61Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0231 : BasePool := (.leaf ⟨((2975, 6766,
    238), (-3730, 1855, -6110), (-5650, 2338, 4159)), 4, 5, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0232 : BasePool := (.leaf ⟨((2975, 6562, 1666),
    (-5650, 3409, -3338), (-3730, 70, 6385)), 4, 5, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0233 : BasePool := (.node gPool3p61_pool61Part0231
    gPool3p61_pool61Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0234 : BasePool := (.node gPool3p61_pool61Part0230
    gPool3p61_pool61Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0235 : BasePool := (.node gPool3p61_pool61Part0227
    gPool3p61_pool61Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0236 : BasePool := (.leaf ⟨((4655, 3430, -4610), (5270,
    -4913, 1666), (-2290, -4334, -5537)), 4, 5, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0237 : BasePool := (.leaf ⟨((-3505, 6490, -530), (-3130,
    -2207, -6326), (-5710, -2774, 3793)), 4, 5, 15, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0238 : BasePool := (.node gPool3p61_pool61Part0236
    gPool3p61_pool61Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0239 : BasePool := (.leaf ⟨((-6385, -2942, -2294), (670,
    3569, -6442), (3670, -5770, -2815)), 4, 6, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0240 : BasePool := (.leaf ⟨((3905, -5822, -2354), (-4510,
    -671, -5822), (4370, 4510, -3905)), 4, 6, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0241 : BasePool := (.node gPool3p61_pool61Part0239
    gPool3p61_pool61Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0242 : BasePool := (.node gPool3p61_pool61Part0238
    gPool3p61_pool61Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0243 : BasePool := (.leaf ⟨((-2575, -6602, -2114),
    (-4550,
    3311, -4798), (5230, -370, -5215)), 4,
    6, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0244 : BasePool := (.leaf ⟨((2305, 6110, 3470), (2210,
    -4097, 5746), (6670, -754, -3103)), 4, 6, 14,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0245 : BasePool := (.node gPool3p61_pool61Part0243
    gPool3p61_pool61Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0246 : BasePool := (.leaf ⟨((-5185, -5234, -638), (4930,
    -4495, -3190), (1870, -2662, 6641)), 4, 6,
    18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0247 : BasePool := (.leaf ⟨((-6545, 470, -3410), (-1870,
    5665, 4370), (2890, 4730, -4895)), 3, 0, 17,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0248 : BasePool := (.node gPool3p61_pool61Part0246
    gPool3p61_pool61Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0249 : BasePool := (.node gPool3p61_pool61Part0245
    gPool3p61_pool61Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0250 : BasePool := (.node gPool3p61_pool61Part0242
    gPool3p61_pool61Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0251 : BasePool := (.node gPool3p61_pool61Part0235
    gPool3p61_pool61Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0252 : BasePool := (.node gPool3p61_pool61Part0220
    gPool3p61_pool61Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0253 : BasePool := (.node gPool3p61_pool61Part0189
    gPool3p61_pool61Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0254 : BasePool := (.node gPool3p61_pool61Part0126
    gPool3p61_pool61Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0255 : BasePool := (.leaf ⟨((4587, -1584, -5580),
    (5760, 405, 4620), (-684, -7212, 1485)), 0, 1, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0256 : BasePool := (.leaf ⟨((3051, -6720, 468), (-240,
    405, 7380), (-6732, -3060, -51)), 0, 2, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0257 : BasePool := (.node gPool3p61_pool61Part0255
    gPool3p61_pool61Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0258 : BasePool := (.leaf ⟨((2927, 1190, 6686), (2570,
    6545, -2290), (-6286, 3230, 2177)), 1, 2, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0259 : BasePool := (.leaf ⟨((-3295, -6610, -370), (6530,
    -3313,
    1034), (-1090, 134, 7313)), 1, 6, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0260 : BasePool := (.node gPool3p61_pool61Part0258
    gPool3p61_pool61Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0261 : BasePool := (.node gPool3p61_pool61Part0257
    gPool3p61_pool61Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0262 : BasePool := (.leaf ⟨((-7135, 530, 1870), (1406,
    -3505, 6358), (1342, 6490, 3281)), 2, 2, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0263 : BasePool := (.leaf ⟨((65, -6694, 3142), (6970,
    1105,
    2210), (-2470, 2942, 6319)), 2, 6, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0264 : BasePool := (.node gPool3p61_pool61Part0262
    gPool3p61_pool61Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0265 : BasePool := (.leaf ⟨((3535, 2030, -6170), (5858,
    -4031,
    2030), (-2806, -5858, -3535)), 3, 1, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0266 : BasePool := (.leaf ⟨((-5249, -2182, -4730), (3190,
    -6655,
    -470), (-4118, -2374, 5665)), 3, 1, 16, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0267 : BasePool := (.node gPool3p61_pool61Part0265
    gPool3p61_pool61Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0268 : BasePool := (.node gPool3p61_pool61Part0264
    gPool3p61_pool61Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0269 : BasePool := (.node gPool3p61_pool61Part0261
    gPool3p61_pool61Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0270 : BasePool := (.leaf ⟨((-1105, -7190,
    -1330), (4522, -1729, 5590), (-5746, 22, 4655)), 3, 1, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0271 : BasePool := (.leaf ⟨((-2095, -1310, 6970),
    (-4318, 6001, -170), (-5626, -4118, -2465)), 4, 1, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0272 : BasePool := (.node gPool3p61_pool61Part0270
    gPool3p61_pool61Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0273 : BasePool := (.leaf ⟨((527, -6914,
    -2570), (2414, -2273, 6610), (-6970, -1310, 2095)), 4, 1, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0274 : BasePool := (.leaf ⟨((6001, 2690,
    -3382), (-4318, 3505, -4874), (-170, 5930, 4415)), 4, 2, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0275 : BasePool := (.node gPool3p61_pool61Part0273
    gPool3p61_pool61Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0276 : BasePool := (.node gPool3p61_pool61Part0272
    gPool3p61_pool61Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0277 : BasePool := (.leaf ⟨((-2305, -6662, -2234), (890,
    -2609, 6862), (-6970, 1870, 1615)), 4, 6, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0278 : BasePool := (.leaf ⟨((5215, -3230, -4130), (-1670,
    -6545, 3010), (-4970, -1190, -5345)), 1, 0, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0279 : BasePool := (.node gPool3p61_pool61Part0277
    gPool3p61_pool61Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0280 : BasePool := (.leaf ⟨((-4415, -5630, -1870), (3694,
    -785, -6358), (4642, -4730, 3281)), 2, 2, 1, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0281 : BasePool := (.leaf ⟨((3745, -5270, -3590), (6374,
    2975, 2282), (-182, -4250, 6049)), 1, 2, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0282 : BasePool := (.node gPool3p61_pool61Part0280
    gPool3p61_pool61Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0283 : BasePool := (.node gPool3p61_pool61Part0279
    gPool3p61_pool61Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0284 : BasePool := (.node gPool3p61_pool61Part0276
    gPool3p61_pool61Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0285 : BasePool := (.node gPool3p61_pool61Part0269
    gPool3p61_pool61Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0286 : BasePool := (.leaf ⟨((4465, -4970, 3170), (4886,
    5345, 1498), (-3298, 1190,
    6511)), 2, 2, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0287 : BasePool := (.leaf ⟨((5423, 4114, 2890), (4814,
    -3023, -4730), (-1450, 5350,
    -4895)), 4, 1, 11, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0288 : BasePool := (.node gPool3p61_pool61Part0286
    gPool3p61_pool61Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0289 : BasePool := (.leaf ⟨((-3905, -6070, 1610), (986,
    -2465, -6902), (6202,
    -3430, 2111)), 4, 2, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0290 : BasePool := (.leaf ⟨((-7105, 1610, 1270), (-290,
    3745, -6370), (-2030,
    -6170, -3535)), 2, 0, 5, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0291 : BasePool := (.node gPool3p61_pool61Part0289
    gPool3p61_pool61Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0292 : BasePool := (.node gPool3p61_pool61Part0288
    gPool3p61_pool61Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0293 : BasePool := (.leaf ⟨((-5423, -5014, 370), (986,
    -527,
    7310),
    (-4930, 5410, 1055)), 3, 1, 17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0294 : BasePool := (.leaf ⟨((2833, -106, 6830), (-4394,
    5633, 1910), (-5230,
    -4790, 2095)), 4, 1, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0295 : BasePool := (.node gPool3p61_pool61Part0293
    gPool3p61_pool61Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0296 : BasePool := (.leaf ⟨((2595, -3240, 6120), (4824,
    -3843, -4080), (4968,
    5424, 765)), 0, 1, 1, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0297 : BasePool := (.leaf ⟨((-2639, -6902, -290), (-6070,
    2465, -3430), (3298, -986,
    -6545)), 1, 1, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0298 : BasePool := (.node gPool3p61_pool61Part0296
    gPool3p61_pool61Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0299 : BasePool := (.node gPool3p61_pool61Part0295
    gPool3p61_pool61Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0300 : BasePool := (.node gPool3p61_pool61Part0292
    gPool3p61_pool61Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0301 : BasePool := (.leaf ⟨((-1055, 4090, -6070), (-698,
    -6161,
    -4030), (-7286, -2, 1265)), 2, 4, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0302 : BasePool := (.leaf ⟨((2513, -1610, -6766), (5930,
    4255, 1190),
    (3634, -5830, 2737)), 3, 2, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0303 : BasePool := (.node gPool3p61_pool61Part0301
    gPool3p61_pool61Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0304 : BasePool := (.leaf ⟨((-2815, 5770, -3670), (-4006,
    1825,
    5942), (5542, 4250, 2431)), 3, 2, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0305 : BasePool := (.leaf ⟨((6385, 1286, 3502), (1370,
    -7265, 170),
    (3470, 502, -6511)), 3, 6, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0306 : BasePool := (.node gPool3p61_pool61Part0304
    gPool3p61_pool61Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0307 : BasePool := (.node gPool3p61_pool61Part0303
    gPool3p61_pool61Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0308 : BasePool := (.leaf ⟨((2465, -6902, 986), (6070,
    2639,
    3298), (-3430, -290, 6545)), 3, 6, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0309 : BasePool := (.leaf ⟨((-6239, -3298, 2210), (-3970,
    5185, -3470),
    (-2, -4114, -6145)), 4, 4, 3, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0310 : BasePool := (.node gPool3p61_pool61Part0308
    gPool3p61_pool61Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0311 : BasePool := (.leaf ⟨((5713, 4466, -1450), (-4466,
    4463, -3850),
    (-1450, 3850, 6145)), 4, 4, 5, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0312 : BasePool := (.leaf ⟨((2465, -170, 6970), (2378,
    -6929, -1010), (6554,
    2578, -2255)), 4, 4, 7, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0313 : BasePool := (.node gPool3p61_pool61Part0311
    gPool3p61_pool61Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0314 : BasePool := (.node gPool3p61_pool61Part0310
    gPool3p61_pool61Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0315 : BasePool := (.node gPool3p61_pool61Part0307
    gPool3p61_pool61Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0316 : BasePool := (.node gPool3p61_pool61Part0300
    gPool3p61_pool61Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0317 : BasePool := (.node gPool3p61_pool61Part0285
    gPool3p61_pool61Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0318 : BasePool := (.leaf ⟨((6481, -958,
    -3430), (370, 7265, -1330), (3542, 994, 6415)), 4, 4, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0319 : BasePool := (.leaf ⟨((-3505, 6490, -530),
    (6358, 3281, -1870), (-1406, -1342, -7135)), 4, 4, 15, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0320 : BasePool := (.node gPool3p61_pool61Part0318
    gPool3p61_pool61Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0321 : BasePool := (.leaf ⟨((5185, 5066,
    1462), (5270, -4913, -1666), (-170, 2210, -7055)), 3, 6, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0322 : BasePool := (.leaf ⟨((5887, 3970, 2066),
    (-290, 3745, -6370), (-4466, 4990, 3137)), 2, 2, 5, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0323 : BasePool := (.node gPool3p61_pool61Part0321
    gPool3p61_pool61Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0324 : BasePool := (.node gPool3p61_pool61Part0320
    gPool3p61_pool61Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0325 : BasePool := (.leaf ⟨((2641, 6638,
    -1910), (-2690, -895, -6830), (-6362, 3134, 2095)), 3, 1, 16, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0326 : BasePool := (.leaf ⟨((-2015, -6970,
    1430), (6370, -1105, 3590), (-3170, 2210, 6305)), 4, 0, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0327 : BasePool := (.node gPool3p61_pool61Part0325
    gPool3p61_pool61Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0328 : BasePool := (.leaf ⟨((5235, 2988,
    -4284), (-180, 6165, 4080), (5220, -2784, 4437)), 0, 6, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0329 : BasePool := (.leaf ⟨((-4725, 1512, 5484),
    (-2520, 5835, -3780), (-5100, -4284, -3213)), 0, 6, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0330 : BasePool := (.node gPool3p61_pool61Part0328
    gPool3p61_pool61Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0331 : BasePool := (.node gPool3p61_pool61Part0327
    gPool3p61_pool61Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0332 : BasePool := (.node gPool3p61_pool61Part0324
    gPool3p61_pool61Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0333 : BasePool := (.leaf ⟨((-4255, 2210, 5630), (5458,
    4369, 2410), (-2606, 5542, -4145)), 1, 1, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0334 : BasePool := (.leaf ⟨((2305,
    5770, -4010), (2806, -4625, -5042), (-6442, 50, -3631)), 1, 2, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0335 : BasePool := (.node gPool3p61_pool61Part0333
    gPool3p61_pool61Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0336 : BasePool := (.leaf ⟨((3023, 4114, 5350), (-4814,
    5423, -1450), (-4730, -2890, 4895)), 4, 1, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0337 : BasePool := (.leaf ⟨((3745, 1610, 6170), (-4922,
    5279, 1610), (-4054, -4922, 3745)), 4, 1, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0338 : BasePool := (.node gPool3p61_pool61Part0336
    gPool3p61_pool61Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0339 : BasePool := (.node gPool3p61_pool61Part0335
    gPool3p61_pool61Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0340 : BasePool := (.leaf ⟨((5345, 70, 5110), (-2534,
    -6385,
    2738), (4438, -3730, -4591)), 4, 2, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0341 : BasePool := (.leaf ⟨((785, -4730, -5630), (6358,
    3281, -1870), (3694, -4642, 4415)), 4, 4, 10, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0342 : BasePool := (.node gPool3p61_pool61Part0340
    gPool3p61_pool61Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0343 : BasePool := (.leaf ⟨((2305, -2806, -6442), (5770,
    4625, 50), (4010, -5042, 3631)), 4, 6, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0344 : BasePool := (.leaf ⟨((-3617, 1594, -6250), (-5606,
    2767, 3950), (3190, 6670, -145)), 2, 1, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0345 : BasePool := (.node gPool3p61_pool61Part0343
    gPool3p61_pool61Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0346 : BasePool := (.node gPool3p61_pool61Part0342
    gPool3p61_pool61Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0347 : BasePool := (.node gPool3p61_pool61Part0339
    gPool3p61_pool61Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0348 : BasePool := (.node gPool3p61_pool61Part0332
    gPool3p61_pool61Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0349 : BasePool := (.leaf ⟨((2465, 2378, -6554), (6970,
    -671, 2378), (170, -6970,
    -2465)), 2, 6, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0350 : BasePool := (.leaf ⟨((2465, 2378, -6554), (170,
    6929,
    2578), (6970, -1010, 2255)),
    2, 6, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0351 : BasePool := (.node gPool3p61_pool61Part0349
    gPool3p61_pool61Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0352 : BasePool := (.leaf ⟨((-1485, 5580, 4620), (6732,
    2805, -1224), (-2676, 3960,
    -5643)), 0, 2, 7, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0353 : BasePool := (.leaf ⟨((-7265, -1330, 370), (-170,
    -1105, -7310), (1370, -7190,
    1055)), 3, 0, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0354 : BasePool := (.node gPool3p61_pool61Part0352
    gPool3p61_pool61Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0355 : BasePool := (.node gPool3p61_pool61Part0351
    gPool3p61_pool61Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0356 : BasePool := (.leaf ⟨((5235, -4284, 2988), (-5220,
    -4437, 2784),
    (180, -4080, -6165)), 0, 5, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0357 : BasePool := (.leaf ⟨((4255, -5930, 1190), (-5630,
    -4415, -1870),
    (2210, 170, -7055)), 2, 0, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0358 : BasePool := (.node gPool3p61_pool61Part0356
    gPool3p61_pool61Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0359 : BasePool := (.leaf ⟨((-4053, -5796, 2160), (3780,
    -4365,
    -4620), (4896, -1428, 5355)), 0, 4, 5, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0360 : BasePool := (.leaf ⟨((4223, -5986, 1010), (-2414,
    -527, 6970),
    (-5570, -4310, -2255)), 1, 1, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0361 : BasePool := (.node gPool3p61_pool61Part0359
    gPool3p61_pool61Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0362 : BasePool := (.node gPool3p61_pool61Part0358
    gPool3p61_pool61Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0363 : BasePool := (.node gPool3p61_pool61Part0355
    gPool3p61_pool61Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0364 : BasePool := (.leaf ⟨((-5215, -4978, 1646),
    (-3230, 4879, 4522), (-4130, 2470, -5615)), 1, 5, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0365 : BasePool := (.leaf ⟨((-3505, -6490, 530), (3130,
    -2207, -6326), (5710, -2774, 3793)), 1, 5, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0366 : BasePool := (.node gPool3p61_pool61Part0364
    gPool3p61_pool61Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0367 : BasePool := (.leaf ⟨((4655, -3430, 4610),
    (-5270, -4913, 1666), (2290, -4334, -5537)), 1, 5, 10, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0368 : BasePool := (.leaf ⟨((6655, -2270, 2290),
    (3170, 5567, -3694), (-590, 4306, 5983)), 1, 5, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0369 : BasePool := (.node gPool3p61_pool61Part0367
    gPool3p61_pool61Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0370 : BasePool := (.node gPool3p61_pool61Part0366
    gPool3p61_pool61Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0371 : BasePool := (.leaf ⟨((-1519,
    -5242, 4990), (1670, -5215, -4970), (7042, 106, 2255)), 2, 1, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0372 : BasePool := (.leaf ⟨((145, 6670,
    -3190), (6050, 1727, 3886), (4250, -2686, -5423)), 2, 5, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0373 : BasePool := (.node gPool3p61_pool61Part0371
    gPool3p61_pool61Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0374 : BasePool := (.leaf ⟨((3695, 314,
    -6398), (-3430, 6335, -1670), (5410, 3802, 3311)), 2, 5, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0375 : BasePool := (.leaf ⟨((-5615, 502,
    -4786), (2630, -5839, -3698), (-4030, -4510, 4255)), 2, 6, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0376 : BasePool := (.node gPool3p61_pool61Part0374
    gPool3p61_pool61Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0377 : BasePool := (.node gPool3p61_pool61Part0373
    gPool3p61_pool61Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0378 : BasePool := (.node gPool3p61_pool61Part0370
    gPool3p61_pool61Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0379 : BasePool := (.node gPool3p61_pool61Part0363
    gPool3p61_pool61Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0380 : BasePool := (.node gPool3p61_pool61Part0348
    gPool3p61_pool61Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0381 : BasePool := (.node gPool3p61_pool61Part0317
    gPool3p61_pool61Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0382 : BasePool := (.leaf ⟨((1855, -4010, 5930), (-6650,
    -3233, -106), (2650, -5306,
    -4417)), 2, 6, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0383 : BasePool := (.leaf ⟨((-1055, 2158, -6994), (-6110,
    3631, 2042), (4030, 6070,
    1265)), 2, 6, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0384 : BasePool := (.node gPool3p61_pool61Part0382
    gPool3p61_pool61Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0385 : BasePool := (.leaf ⟨((1423, -6886, 2290), (-314,
    2273, 7030), (-7250,
    -1450, 145)), 3, 1, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0386 : BasePool := (.leaf ⟨((2609, -6662, -1870), (890,
    2305, -6970), (6862, 2234,
    1615)), 3, 4, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0387 : BasePool := (.node gPool3p61_pool61Part0385
    gPool3p61_pool61Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0388 : BasePool := (.node gPool3p61_pool61Part0384
    gPool3p61_pool61Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0389 : BasePool := (.leaf ⟨((3505, 5510, -3470), (922,
    -4321, -5930),
    (-6446, 2378, -2735)), 3, 4, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0390 : BasePool := (.leaf ⟨((-1055, -6070, 4090), (1370,
    -4223, -5914),
    (7190, -86, 1727)), 3, 5, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0391 : BasePool := (.node gPool3p61_pool61Part0389
    gPool3p61_pool61Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0392 : BasePool := (.leaf ⟨((2305, 6110, -3470), (2210,
    -4097, -5746),
    (-6670, 754, -3103)), 3, 5, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0393 : BasePool := (.leaf ⟨((5825, 2914, -3502), (-2270,
    6785, 1870), (3950,
    -398, 6239)), 3, 6, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0394 : BasePool := (.node gPool3p61_pool61Part0392
    gPool3p61_pool61Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0395 : BasePool := (.node gPool3p61_pool61Part0391
    gPool3p61_pool61Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0396 : BasePool := (.node gPool3p61_pool61Part0388
    gPool3p61_pool61Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0397 : BasePool := (.leaf ⟨((6145, -3850, 1450), (2470,
    5537,
    4234), (-3290, -3034, 5887)), 3, 6, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0398 : BasePool := (.leaf ⟨((2465, -2378, 6554), (-170,
    6929, 2578),
    (-6970, -1010, 2255)), 3, 6, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0399 : BasePool := (.node gPool3p61_pool61Part0397
    gPool3p61_pool61Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0400 : BasePool := (.leaf ⟨((5729, 4522, -1190), (-3430,
    2785,
    -5930), (-3178, 5146, 4255)), 4, 1, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0401 : BasePool := (.leaf ⟨((-4303, 4954, -3410), (5654,
    1903,
    -4370), (-2050, -5150, -4895)), 4, 4, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0402 : BasePool := (.node gPool3p61_pool61Part0400
    gPool3p61_pool61Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0403 : BasePool := (.node gPool3p61_pool61Part0399
    gPool3p61_pool61Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0404 : BasePool := (.leaf ⟨((-6001, 4318, -170),
    (2690, 3505, -5930), (-3382, -4874, -4415)), 4, 4, 8, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0405 : BasePool := (.leaf ⟨((-385, -3170, 6670),
    (6178, 3521, 2030), (-4046, 5678, 2465)), 4, 4, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0406 : BasePool := (.node gPool3p61_pool61Part0404
    gPool3p61_pool61Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0407 : BasePool := (.leaf ⟨((-3185, 5198, -4186),
    (-6670, -2639, 1798), (-230, 4550, 5825)), 4, 5, 5, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0408 : BasePool := (.leaf ⟨((-5215, 4978, -1646), (3230,
    4879, 4522), (4130, 2470, -5615)), 4, 5, 6, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0409 : BasePool := (.node gPool3p61_pool61Part0407
    gPool3p61_pool61Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0410 : BasePool := (.node gPool3p61_pool61Part0406
    gPool3p61_pool61Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0411 : BasePool := (.node gPool3p61_pool61Part0403
    gPool3p61_pool61Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0412 : BasePool := (.node gPool3p61_pool61Part0396
    gPool3p61_pool61Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0413 : BasePool := (.leaf ⟨((6655, 2270, -2290), (-3170,
    5567, -3694), (590, 4306, 5983)), 4, 5, 14, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0414 : BasePool := (.leaf ⟨((-1855, -6110, 3730), (7150,
    -1393, 1274), (-350, 3926, 6257)), 4, 6, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0415 : BasePool := (.node gPool3p61_pool61Part0413
    gPool3p61_pool61Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0416 : BasePool := (.leaf ⟨((-895, 6250, 3850), (3430,
    -3073, 5786), (6490, 2486, -2527)), 4, 5, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0417 : BasePool := (.leaf ⟨((-4495, -1682, 5626), (-5710,
    -401, -4682), (1370, -7190, -1055)), 4, 6, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0418 : BasePool := (.node gPool3p61_pool61Part0416
    gPool3p61_pool61Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0419 : BasePool := (.node gPool3p61_pool61Part0415
    gPool3p61_pool61Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0420 : BasePool := (.leaf ⟨((-2465, -986, 6902), (-170,
    7327, 986), (-6970, 170, -2465)), 2, 5, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0421 : BasePool := (.leaf ⟨((3775, 6238, 1234), (-5150,
    3841, -3662), (-3730, 1010, 6305)), 1, 5, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0422 : BasePool := (.node gPool3p61_pool61Part0420
    gPool3p61_pool61Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0423 : BasePool := (.leaf ⟨((-1055, 4090, 6070), (7190,
    1727, 86), (-1370, 5914, -4223)), 1, 5, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0424 : BasePool := (.leaf ⟨((1105, -6902, 2414), (-3290,
    1711, 6398), (-6530, -2030, -2815)), 2, 5, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0425 : BasePool := (.node gPool3p61_pool61Part0423
    gPool3p61_pool61Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0426 : BasePool := (.node gPool3p61_pool61Part0422
    gPool3p61_pool61Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0427 : BasePool := (.node gPool3p61_pool61Part0419
    gPool3p61_pool61Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0428 : BasePool := (.leaf ⟨((-1055, 6070, -4090), (-1370,
    -4223, -5914), (-7190, -86,
    1727)), 2, 5, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0429 : BasePool := (.leaf ⟨((5809, -238, -4570), (2290,
    6545, 2570), (3962, -3434, 5215)),
    4, 1, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0430 : BasePool := (.node gPool3p61_pool61Part0428
    gPool3p61_pool61Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0431 : BasePool := (.leaf ⟨((145, -3190, -6670), (-4618,
    -5249, 2410), (-5774, 4118,
    -2095)), 4, 1, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0432 : BasePool := (.leaf ⟨((3905, 790, -6230), (1610,
    -7217, 94), (-6070, -1406, -3983)),
    4, 5, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0433 : BasePool := (.node gPool3p61_pool61Part0431
    gPool3p61_pool61Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0434 : BasePool := (.node gPool3p61_pool61Part0430
    gPool3p61_pool61Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0435 : BasePool := (.leaf ⟨((4587, 1584, 5580), (-5760,
    405,
    4620), (684, -7212,
    1485)), 0, 4, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0436 : BasePool := (.leaf ⟨((-3915, -4296, 4572), (3480,
    2997, 5796), (-5220, 5220, 435)),
    0, 5, 14, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0437 : BasePool := (.node gPool3p61_pool61Part0435
    gPool3p61_pool61Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0438 : BasePool := (.leaf ⟨((-2815, 2030, -6530), (6398,
    -1711, -3290), (-2414, -6902,
    -1105)), 2, 1, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0439 : BasePool := (.leaf ⟨((-2815, -2030, 6530), (-6398,
    -1711, -3290), (2414, -6902,
    -1105)), 3, 4, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0440 : BasePool := (.node gPool3p61_pool61Part0438
    gPool3p61_pool61Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0441 : BasePool := (.node gPool3p61_pool61Part0437
    gPool3p61_pool61Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0442 : BasePool := (.node gPool3p61_pool61Part0434
    gPool3p61_pool61Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0443 : BasePool := (.node gPool3p61_pool61Part0427
    gPool3p61_pool61Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0444 : BasePool := (.node gPool3p61_pool61Part0412
    gPool3p61_pool61Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0445 : BasePool := (.leaf ⟨((-4255, -2210, -5630),
    (-5458, 4369, 2410), (2606, 5542, -4145)), 4, 4, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0446 : BasePool := (.leaf ⟨((-6315, 3456, -1692), (-720,
    2133, 7044), (3780, 6180, -1485)), 0, 5, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0447 : BasePool := (.node gPool3p61_pool61Part0445
    gPool3p61_pool61Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0448 : BasePool := (.leaf ⟨((-1615, -5270, 4930),
    (-1630, -4655, -5510), (7030, -2290, -145)), 4, 0, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0449 : BasePool := (.leaf ⟨((-1327, -4886, -5390),
    (6986, 673, -2330), (2030, -5510, 4495)), 4, 1, 15, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0450 : BasePool := (.node gPool3p61_pool61Part0448
    gPool3p61_pool61Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0451 : BasePool := (.node gPool3p61_pool61Part0447
    gPool3p61_pool61Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0452 : BasePool := (.leaf ⟨((7105, 2030,
    290), (1450, -5713, 4466), (1450, -4234, -5887)), 4, 5, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0453 : BasePool := (.leaf ⟨((7395, 0, 0), (0,
    2325, 7020), (0, -7020, 2325)), 0, 0, 17, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0454 : BasePool := (.node gPool3p61_pool61Part0452
    gPool3p61_pool61Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0455 : BasePool := (.leaf ⟨((-4437, -5220, 2784), (-4284,
    5235, 2988), (-4080, 180, -6165)), 0, 2, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0456 : BasePool := (.leaf ⟨((1395, 5916, -4212), (1860,
    -4437,
    -5616), (-7020, 0, -2325)), 0, 5, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0457 : BasePool := (.node gPool3p61_pool61Part0455
    gPool3p61_pool61Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0458 : BasePool := (.node gPool3p61_pool61Part0454
    gPool3p61_pool61Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0459 : BasePool := (.node gPool3p61_pool61Part0451
    gPool3p61_pool61Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0460 : BasePool := (.leaf ⟨((191, -6862, 2750),
    (-5410, 1745, 4730), (-5038, -2134, -4975)), 1, 1, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0461 : BasePool := (.leaf ⟨((-1615, 6830, 2330),
    (5678, -271, 4730), (4454, 2822, -5185)), 1, 1, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0462 : BasePool := (.node gPool3p61_pool61Part0460
    gPool3p61_pool61Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0463 : BasePool := (.leaf ⟨((145, 6670, -3190),
    (-5774, 2095, 4118), (4618, 2410, 5249)), 2, 2, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0464 : BasePool := (.leaf ⟨((5825, -3950, -2270), (3778,
    2129, 5990), (-2546, -5878, 3695)), 4, 1, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0465 : BasePool := (.node gPool3p61_pool61Part0463
    gPool3p61_pool61Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0466 : BasePool := (.node gPool3p61_pool61Part0462
    gPool3p61_pool61Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0467 : BasePool := (.leaf ⟨((-6305, -3730,
    1010), (1234, -3775, -6238), (3662, -5150, 3841)), 4, 2, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0468 : BasePool := (.leaf ⟨((-5185, 4702, 2386),
    (1870, -1489, 6998), (4930, 5510, -145)), 4, 5, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0469 : BasePool := (.node gPool3p61_pool61Part0467
    gPool3p61_pool61Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0470 : BasePool := (.leaf ⟨((-6305, -3590,
    1430), (-2210, 1105, -6970), (3170, -6370, -2015)), 2, 0, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0471 : BasePool := (.leaf ⟨((5455, -790,
    4930), (170, 7327, 986), (-4990, -614, 5423)), 3, 5, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0472 : BasePool := (.node gPool3p61_pool61Part0470
    gPool3p61_pool61Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0473 : BasePool := (.node gPool3p61_pool61Part0469
    gPool3p61_pool61Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0474 : BasePool := (.node gPool3p61_pool61Part0466
    gPool3p61_pool61Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0475 : BasePool := (.node gPool3p61_pool61Part0459
    gPool3p61_pool61Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0476 : BasePool := (.leaf ⟨((-6335, -3230, -2030), (-722,
    4879, -5510), (3746, -4522, -4495)), 1, 1, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0477 : BasePool := (.leaf ⟨((1055, 2402, 6914), (-5410,
    4961, -898), (-4930, -4930, 2465)), 1, 6, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0478 : BasePool := (.node gPool3p61_pool61Part0476
    gPool3p61_pool61Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0479 : BasePool := (.leaf ⟨((6769, 1142, 2750), (2650,
    -5425, -4270), (1358, 4894, -5375)), 4, 1, 11, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0480 : BasePool := (.leaf ⟨((1395, -5916, 4212), (-1860,
    -4437, -5616), (7020, 0, -2325)), 0, 5, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0481 : BasePool := (.node gPool3p61_pool61Part0479
    gPool3p61_pool61Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0482 : BasePool := (.node gPool3p61_pool61Part0478
    gPool3p61_pool61Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0483 : BasePool := (.leaf ⟨((-7135, -1546, 1178), (-1930,
    5105, -4990), (230, -5122, -5329)), 1, 6, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0484 : BasePool := (.leaf ⟨((2305, -890, -6970), (-4010,
    5857, -2074), (5770, 4426, 1343)), 2, 5, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0485 : BasePool := (.node gPool3p61_pool61Part0483
    gPool3p61_pool61Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0486 : BasePool := (.leaf ⟨((2767, -6694, 1490), (-1094,
    -2017, -7030), (6770, 2410, -1745)), 4, 1, 13, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0487 : BasePool := (.leaf ⟨((625, -958, -7306), (5650,
    4769,
    -142), (4730, -5570, 1135)), 4, 6, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0488 : BasePool := (.node gPool3p61_pool61Part0486
    gPool3p61_pool61Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0489 : BasePool := (.node gPool3p61_pool61Part0485
    gPool3p61_pool61Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0490 : BasePool := (.node gPool3p61_pool61Part0482
    gPool3p61_pool61Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0491 : BasePool := (.leaf ⟨((-2805, -6840, 180), (-6120,
    2421, -3372), (3060, -1428,
    -6579)), 0, 5, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0492 : BasePool := (.leaf ⟨((-2805, 6840, -180), (6120,
    2421, -3372), (-3060, -1428,
    -6579)), 0, 5, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0493 : BasePool := (.node gPool3p61_pool61Part0491
    gPool3p61_pool61Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0494 : BasePool := (.leaf ⟨((-145, 4250, 6050), (-3190,
    5423, -3886), (-6670,
    -2686, 1727)), 1, 5, 3, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0495 : BasePool := (.leaf ⟨((-6385, 2942, 2294), (-670,
    3569, -6442), (-3670, -5770,
    -2815)), 1, 6, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0496 : BasePool := (.node gPool3p61_pool61Part0494
    gPool3p61_pool61Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0497 : BasePool := (.node gPool3p61_pool61Part0493
    gPool3p61_pool61Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0498 : BasePool := (.leaf ⟨((1615, 2914, -6602), (-4930,
    -4495, -3190),
    (-5270, 5098, 961)), 1, 6, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0499 : BasePool := (.leaf ⟨((-2465, -4118, 5626), (4930,
    -5249, -1682),
    (4930, 3190, 4495)), 1, 5, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0500 : BasePool := (.node gPool3p61_pool61Part0498
    gPool3p61_pool61Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0501 : BasePool := (.leaf ⟨((527, 7310, -986), (-2414,
    1105,
    6902),
    (6970, -170, 2465)), 2, 3, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0502 : BasePool := (.leaf ⟨((-2575, 4550, -5230), (2270,
    5825, 3950), (6550,
    -230, -3425)), 1, 0, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0503 : BasePool := (.node gPool3p61_pool61Part0501
    gPool3p61_pool61Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0504 : BasePool := (.node gPool3p61_pool61Part0500
    gPool3p61_pool61Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0505 : BasePool := (.node gPool3p61_pool61Part0497
    gPool3p61_pool61Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0506 : BasePool := (.node gPool3p61_pool61Part0490
    gPool3p61_pool61Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0507 : BasePool := (.node gPool3p61_pool61Part0475
    gPool3p61_pool61Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0508 : BasePool := (.node gPool3p61_pool61Part0444
    gPool3p61_pool61Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0509 : BasePool := (.node gPool3p61_pool61Part0381
    gPool3p61_pool61Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p61_pool61Part0510 : BasePool := (.node gPool3p61_pool61Part0254
    gPool3p61_pool61Part0509)

/-- Generated certificate root. -/
noncomputable def pool61 : BasePool := gPool3p61_pool61Part0510

theorem pool61_ok : poolValid 17 29 dirs17 dirs29 pool61 = true := by
  decide +kernel

end Sun273568.Quad.Geo3
