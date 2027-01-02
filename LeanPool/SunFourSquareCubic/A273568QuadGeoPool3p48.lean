/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable3

/-! # Quad Geo Pool3p48 -/

@[expose] public section

namespace Sun273568.Quad.Geo3
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool48` for the quad geo pool3p48 case. -/
noncomputable abbrev gPool3p48_pool48Part0000 : BasePool := (.leaf ⟨((3983, -6070, -1406), (-6230,
    -3905, -790), (-94, 1610, -7217)), 2, 2, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0001 : BasePool := (.leaf ⟨((145, -230, -7390), (-6554,
    -3425,
    -22), (-3422, 6550, -271)), 2, 2, 13, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0002 : BasePool := (.node gPool3p48_pool48Part0000
    gPool3p48_pool48Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0003 : BasePool := (.leaf ⟨((1073, 5930, -4286), (-5510,
    3505,
    3470), (4814, 2690, 4927)), 2, 2, 16, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0004 : BasePool := (.leaf ⟨((-2465, 3130, 6230), (986,
    -6385, 3598),
    (6902, 2030, 1711)), 2, 2, 18, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0005 : BasePool := (.node gPool3p48_pool48Part0003
    gPool3p48_pool48Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0006 : BasePool := (.node gPool3p48_pool48Part0002
    gPool3p48_pool48Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0007 : BasePool := (.leaf ⟨((7057, -26, 2210), (-26,
    7393,
    170), (-2210, -170, 7055)), 2, 4, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0008 : BasePool := (.leaf ⟨((-2575, -5746, -3878),
    (-5230,
    -1105,
    5110), (-4550, 4522, -3679)), 2, 5, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0009 : BasePool := (.node gPool3p48_pool48Part0007
    gPool3p48_pool48Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0010 : BasePool := (.leaf ⟨((-4495, 2030, -5510), (-2590,
    -6913, -434), (-5270, 1666, 4913)), 2, 5, 13, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0011 : BasePool := (.leaf ⟨((4705, 1870, 5390), (5390,
    833,
    -4994), (-1870, 7106, -833)), 2, 6, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0012 : BasePool := (.node gPool3p48_pool48Part0010
    gPool3p48_pool48Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0013 : BasePool := (.node gPool3p48_pool48Part0009
    gPool3p48_pool48Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0014 : BasePool := (.node gPool3p48_pool48Part0006
    gPool3p48_pool48Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0015 : BasePool := (.leaf ⟨((-5455, 3590,
    -3470), (-3130, -6463, -1766), (-3890, 166, 6287)), 2, 6, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0016 : BasePool := (.leaf ⟨((7057, -874,
    2030), (826, 7343, 290), (-2050, -50, 7105)), 4, 1, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0017 : BasePool := (.node gPool3p48_pool48Part0015
    gPool3p48_pool48Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0018 : BasePool := (.leaf ⟨((-2465, -3130,
    6230), (-986, -6385, -3598), (6902, -2030, 1711)), 4, 2, 17, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0019 : BasePool := (.leaf ⟨((-5423, -370,
    -5014), (4930, 1055, -5410), (986, -7310, -527)), 4, 2, 17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0020 : BasePool := (.node gPool3p48_pool48Part0018
    gPool3p48_pool48Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0021 : BasePool := (.node gPool3p48_pool48Part0017
    gPool3p48_pool48Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0022 : BasePool := (.leaf ⟨((-3617, -3190, 5606), (-6250,
    145, -3950), (1594, -6670, -2767)), 4, 3, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0023 : BasePool := (.leaf ⟨((4321, -1210, -5878), (-2378,
    6305, -3046), (5510, 3670, 3295)), 4, 3, 14, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0024 : BasePool := (.node gPool3p48_pool48Part0022
    gPool3p48_pool48Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0025 : BasePool := (.leaf ⟨((-4913, -3430, 4334), (-5270,
    4655, -2290), (-1666, -4610, -5537)), 4, 3, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0026 : BasePool := (.leaf ⟨((4097, 1930, -5846), (-170,
    7055, 2210), (6154, -1090, 3953)), 4, 3, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0027 : BasePool := (.node gPool3p48_pool48Part0025
    gPool3p48_pool48Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0028 : BasePool := (.node gPool3p48_pool48Part0024
    gPool3p48_pool48Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0029 : BasePool := (.node gPool3p48_pool48Part0021
    gPool3p48_pool48Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0030 : BasePool := (.node gPool3p48_pool48Part0014
    gPool3p48_pool48Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0031 : BasePool := (.leaf ⟨((-4625, -1282, -5626), (-50,
    -7201, 1682), (-5770, 1090,
    4495)), 4, 5, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0032 : BasePool := (.leaf ⟨((-2465, 5474, -4318), (2030,
    4945, 5110), (6670, 518, -3151)),
    4, 5, 16, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0033 : BasePool := (.node gPool3p48_pool48Part0031
    gPool3p48_pool48Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0034 : BasePool := (.leaf ⟨((-2975, -986, 6698), (4250,
    5423, 2686), (-5270, 4930,
    -1615)), 2, 6, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0035 : BasePool := (.leaf ⟨((3857, 5510, 3074), (2030,
    -4495, 5510), (5974, -2030, -3857)),
    1, 3, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0036 : BasePool := (.node gPool3p48_pool48Part0034
    gPool3p48_pool48Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0037 : BasePool := (.node gPool3p48_pool48Part0033
    gPool3p48_pool48Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0038 : BasePool := (.leaf ⟨((4945, 2870, -4690), (2030,
    -6815, -2030), (-5110, 70,
    -5345)), 4, 0, 10, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0039 : BasePool := (.leaf ⟨((2255, 1010, 6970), (2578,
    -6929, 170), (6554, 2378, -2465)),
    2, 4, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0040 : BasePool := (.node gPool3p48_pool48Part0038
    gPool3p48_pool48Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0041 : BasePool := (.leaf ⟨((5887, 1450, 4234), (290,
    -7105,
    2030), (4466, -1450, -5713)),
    1, 3, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0042 : BasePool := (.leaf ⟨((-2431, 6970, 442), (4250,
    1105,
    5950), (5542, 2210, -4369)), 4, 2, 0,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0043 : BasePool := (.node gPool3p48_pool48Part0041
    gPool3p48_pool48Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0044 : BasePool := (.node gPool3p48_pool48Part0040
    gPool3p48_pool48Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0045 : BasePool := (.node gPool3p48_pool48Part0037
    gPool3p48_pool48Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0046 : BasePool := (.leaf ⟨((4495, -2030, 5510), (-1370,
    6385, 3470), (-5710, -3130,
    3505)), 2, 0, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0047 : BasePool := (.leaf ⟨((1105, -7310, -170), (5110,
    895,
    -5270), (5230, 670, 5185)),
    1, 0, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0048 : BasePool := (.node gPool3p48_pool48Part0046
    gPool3p48_pool48Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0049 : BasePool := (.leaf ⟨((-6385, -3130, 2030), (-3470,
    3505, -5510), (1370, -5710,
    -4495)), 1, 0, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0050 : BasePool := (.leaf ⟨((4415, 5930, -170), (-5630,
    4255, 2210), (1870, -1190, 7055)),
    2, 0, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0051 : BasePool := (.node gPool3p48_pool48Part0049
    gPool3p48_pool48Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0052 : BasePool := (.node gPool3p48_pool48Part0048
    gPool3p48_pool48Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0053 : BasePool := (.leaf ⟨((2575, 6550, 2270), (5230,
    -3425, 3950), (4550, 230,
    -5825)), 2, 0, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0054 : BasePool := (.leaf ⟨((5215, -4130, 3230), (-4970,
    -5345, 1190), (1670, -3010,
    -6545)), 2, 0, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0055 : BasePool := (.node gPool3p48_pool48Part0053
    gPool3p48_pool48Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0056 : BasePool := (.leaf ⟨((385, 7370, 470), (6670,
    -145,
    -3190), (-3170, 590,
    -6655)), 4, 0, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0057 : BasePool := (.leaf ⟨((-6435, 3480, -1080), (-2136,
    -1827, 6840), (2952, 6264,
    2595)), 0, 4, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0058 : BasePool := (.node gPool3p48_pool48Part0056
    gPool3p48_pool48Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0059 : BasePool := (.node gPool3p48_pool48Part0055
    gPool3p48_pool48Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0060 : BasePool := (.node gPool3p48_pool48Part0052
    gPool3p48_pool48Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0061 : BasePool := (.node gPool3p48_pool48Part0045
    gPool3p48_pool48Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0062 : BasePool := (.node gPool3p48_pool48Part0030
    gPool3p48_pool48Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0063 : BasePool := (.leaf ⟨((4255, 4030, 4510),
    (-4786, 5615, -502), (-3698, -2630, 5839)), 1, 3, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0064 : BasePool := (.leaf ⟨((-4495, -4930, -3190),
    (5710, -4607, -926), (-1370, -3026, 6607)), 1, 5, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0065 : BasePool := (.node gPool3p48_pool48Part0063
    gPool3p48_pool48Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0066 : BasePool := (.leaf ⟨((-5375, 2674,
    -4318), (-4270, 1025, 5950), (2750, 6818, 799)), 2, 5, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0067 : BasePool := (.leaf ⟨((-1265, -2042, -6994),
    (-6070, -3631, 2158), (-4030, 6110, -1055)), 2, 6, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0068 : BasePool := (.node gPool3p48_pool48Part0066
    gPool3p48_pool48Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0069 : BasePool := (.node gPool3p48_pool48Part0065
    gPool3p48_pool48Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0070 : BasePool := (.leaf ⟨((7295,
    -530, 1090), (-814, 2785, 6802), (-898, -6830, 2689)), 4, 3, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0071 : BasePool := (.leaf ⟨((-4097, 5746,
    2210), (-2210, 1105, -6970), (-5746, -4522, 1105)), 2, 4, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0072 : BasePool := (.node gPool3p48_pool48Part0070
    gPool3p48_pool48Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0073 : BasePool := (.leaf ⟨((-6165,
    -180, 4080), (2988, -5235, 4284), (2784, 5220, 4437)), 0, 2, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0074 : BasePool := (.leaf ⟨((-5835, -4536,
    -252), (-2520, 3573, -5964), (3780, -4620, -4365)), 0, 6, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0075 : BasePool := (.node gPool3p48_pool48Part0073
    gPool3p48_pool48Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0076 : BasePool := (.node gPool3p48_pool48Part0072
    gPool3p48_pool48Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0077 : BasePool := (.node gPool3p48_pool48Part0069
    gPool3p48_pool48Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0078 : BasePool := (.leaf ⟨((-6001, 782, -4250), (3890,
    4145, -4730), (1882, -6074, -3775)), 2, 1, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0079 : BasePool := (.leaf ⟨((2785, 3430, 5930), (-4522,
    5729, -1190), (-5146, -3178, 4255)), 2, 1, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0080 : BasePool := (.node gPool3p48_pool48Part0078
    gPool3p48_pool48Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0081 : BasePool := (.leaf ⟨((2689, 1798, 6650), (-1610,
    7105, -1270), (-6698, -986, 2975)), 2, 4, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0082 : BasePool := (.leaf ⟨((1615, 7030, -1630), (1258,
    -1919, -7030), (-7106, 1258, -1615)), 2, 4, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0083 : BasePool := (.node gPool3p48_pool48Part0081
    gPool3p48_pool48Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0084 : BasePool := (.node gPool3p48_pool48Part0080
    gPool3p48_pool48Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0085 : BasePool := (.leaf ⟨((-1745, -1490, -7030),
    (-6770,
    2767, 1094), (2410, 6694, -2017)), 2, 6,
    12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0086 : BasePool := (.leaf ⟨((401, 4318, 5990), (-3470,
    -5185, 3970), (6518, -3026, 1745)), 3, 1, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0087 : BasePool := (.node gPool3p48_pool48Part0085
    gPool3p48_pool48Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0088 : BasePool := (.leaf ⟨((-4255, -1190, 5930), (3178,
    5729, 3430), (-5146, 4522, -2785)), 3, 1, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0089 : BasePool := (.leaf ⟨((-719, 7358, -170), (-5150,
    -625, -5270), (-5258, -394, 5185)), 3, 1, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0090 : BasePool := (.node gPool3p48_pool48Part0088
    gPool3p48_pool48Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0091 : BasePool := (.node gPool3p48_pool48Part0087
    gPool3p48_pool48Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0092 : BasePool := (.node gPool3p48_pool48Part0084
    gPool3p48_pool48Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0093 : BasePool := (.node gPool3p48_pool48Part0077
    gPool3p48_pool48Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0094 : BasePool := (.leaf ⟨((1969, 2858, -6530), (-3590,
    -5455, -3470), (-6158, 4094,
    -65)), 3, 4, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0095 : BasePool := (.leaf ⟨((4255, 1610, 5830), (518,
    -7199,
    1610), (6026, -518, -4255)), 3,
    4, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0096 : BasePool := (.node gPool3p48_pool48Part0094
    gPool3p48_pool48Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0097 : BasePool := (.leaf ⟨((6385, 2738, -2534), (-3730,
    4591, -4438), (-70, 5110, 5345)), 3,
    6, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0098 : BasePool := (.leaf ⟨((-335, 4262, 6034), (6230,
    3409,
    -2062), (-3970, 4990, -3745)), 3, 6, 13,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0099 : BasePool := (.node gPool3p48_pool48Part0097
    gPool3p48_pool48Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0100 : BasePool := (.node gPool3p48_pool48Part0096
    gPool3p48_pool48Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0101 : BasePool := (.leaf ⟨((5423, -986, -4930), (4814,
    -1073, 5510), (-1450, -7250, -145)),
    3, 1, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0102 : BasePool := (.leaf ⟨((1343, 2074, -6970), (1190,
    -7055, -1870), (-7174, -782, -1615)), 3, 1,
    0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0103 : BasePool := (.node gPool3p48_pool48Part0101
    gPool3p48_pool48Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0104 : BasePool := (.leaf ⟨((4145, 3890, -4730), (782,
    -6001, -4250), (-6074, 1882, -3775)), 2,
    4, 12, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0105 : BasePool := (.leaf ⟨((-4495, 2030, -5510), (-5390,
    1327, 4886), (2330, 6986, 673)), 2, 5, 13,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0106 : BasePool := (.node gPool3p48_pool48Part0104
    gPool3p48_pool48Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0107 : BasePool := (.node gPool3p48_pool48Part0103
    gPool3p48_pool48Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0108 : BasePool := (.node gPool3p48_pool48Part0100
    gPool3p48_pool48Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0109 : BasePool := (.leaf ⟨((1073, -986, 7250), (-314,
    -7327, -950), (7310, -170,
    -1105)), 3, 1, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0110 : BasePool := (.leaf ⟨((-5599, -4310, -2182), (-982,
    -2255, 6974), (-4730, 5570,
    1135)), 3, 2, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0111 : BasePool := (.node gPool3p48_pool48Part0109
    gPool3p48_pool48Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0112 : BasePool := (.leaf ⟨((1025, -3850, -6230), (-7322,
    -671, -790), (-154, 6278,
    -3905)), 2, 1, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0113 : BasePool := (.leaf ⟨((-625, 5150, -5270), (4730,
    -3775, -4250), (-5650, -3730,
    -2975)), 2, 0, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0114 : BasePool := (.node gPool3p48_pool48Part0112
    gPool3p48_pool48Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0115 : BasePool := (.node gPool3p48_pool48Part0111
    gPool3p48_pool48Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0116 : BasePool := (.leaf ⟨((2735, 5930, -3470), (-2378,
    4321, 5510),
    (6446, -922, 3505)), 2, 1, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0117 : BasePool := (.leaf ⟨((-5425, 4894, 1142), (-4270,
    -5375, 2750), (2650,
    1358, 6769)), 3, 5, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0118 : BasePool := (.node gPool3p48_pool48Part0116
    gPool3p48_pool48Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0119 : BasePool := (.leaf ⟨((1245, -504, -7272), (-3960,
    6147, -1104),
    (6120, 4080, 765)), 0, 5, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0120 : BasePool := (.leaf ⟨((1395, 180, 7260), (-4500,
    -5781, 1008), (5700,
    -4608, -981)), 0, 6, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0121 : BasePool := (.node gPool3p48_pool48Part0119
    gPool3p48_pool48Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0122 : BasePool := (.node gPool3p48_pool48Part0118
    gPool3p48_pool48Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0123 : BasePool := (.node gPool3p48_pool48Part0115
    gPool3p48_pool48Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0124 : BasePool := (.node gPool3p48_pool48Part0108
    gPool3p48_pool48Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0125 : BasePool := (.node gPool3p48_pool48Part0093
    gPool3p48_pool48Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0126 : BasePool := (.node gPool3p48_pool48Part0062
    gPool3p48_pool48Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0127 : BasePool := (.leaf ⟨((4725,
    -2520, 5100), (-5688, -1995, 4284), (-84, -6660, -3213)), 0, 3, 4, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0128 : BasePool := (.leaf ⟨((-5427, 3540,
    -3564), (-4236, -405, 6048), (2700, 6480, 2325)), 0, 3, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0129 : BasePool := (.node gPool3p48_pool48Part0127
    gPool3p48_pool48Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0130 : BasePool := (.leaf ⟨((7155,
    -1380, 1260), (-1860, -4779, 5328), (-180, -5472, -4971)), 0, 5, 10, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0131 : BasePool := (.leaf ⟨((6287,
    3470, 1766), (3890, -5455, -3130), (-166, 3590, -6463)), 1, 2, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0132 : BasePool := (.node gPool3p48_pool48Part0130
    gPool3p48_pool48Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0133 : BasePool := (.node gPool3p48_pool48Part0129
    gPool3p48_pool48Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0134 : BasePool := (.leaf ⟨((4607, 350, 5774), (1870,
    6895,
    -1910), (-5474, 2650, 4207)), 1, 3, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0135 : BasePool := (.leaf ⟨((1105,
    -3590, 6370), (-6902, -2639, -290), (2414, -5902, -3745)), 1, 4, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0136 : BasePool := (.node gPool3p48_pool48Part0134
    gPool3p48_pool48Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0137 : BasePool := (.leaf ⟨((1745, -3970, 5990), (-5410,
    -4783, -1594), (4730, -4006, -4033)), 1, 5, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0138 : BasePool := (.leaf ⟨((7055, 2030, 890), (-1870,
    3857,
    6026), (1190, -5974, 4193)), 1, 5, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0139 : BasePool := (.node gPool3p48_pool48Part0137
    gPool3p48_pool48Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0140 : BasePool := (.node gPool3p48_pool48Part0136
    gPool3p48_pool48Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0141 : BasePool := (.node gPool3p48_pool48Part0133
    gPool3p48_pool48Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0142 : BasePool := (.leaf ⟨((-7327, 170, -986), (-790,
    -5455, 4930), (-614, 4990, 5423)), 2, 2, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0143 : BasePool := (.leaf ⟨((3263, -5110, 4234), (-5110,
    -4945, -2030), (4234, -2030, -5713)), 2, 2, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0144 : BasePool := (.node gPool3p48_pool48Part0142
    gPool3p48_pool48Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0145 : BasePool := (.leaf ⟨((4831, 5410, 1442), (-3058,
    4145, -5306), (-4690, 2870, 4945)), 2, 3, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0146 : BasePool := (.leaf ⟨((-2095, -2074, -6782), (-170,
    -7055, 2210), (-7090, 782, 1951)), 2, 5, 3, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0147 : BasePool := (.node gPool3p48_pool48Part0145
    gPool3p48_pool48Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0148 : BasePool := (.node gPool3p48_pool48Part0144
    gPool3p48_pool48Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0149 : BasePool := (.leaf ⟨((6655, -1430, -2890), (-470,
    6127, -4114), (3190, 3886, 5423)), 2, 5,
    4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0150 : BasePool := (.leaf ⟨((769, -5458, -4930), (-3890,
    3905, -4930), (6242, 3106, -2465)), 4, 1, 4,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0151 : BasePool := (.node gPool3p48_pool48Part0149
    gPool3p48_pool48Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0152 : BasePool := (.leaf ⟨((383, -1406, -7250), (2606,
    -6767, 1450), (-6910, -2630, 145)), 4, 1, 9,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0153 : BasePool := (.leaf ⟨((4079, 5878, 1870), (-2410,
    -545, 6970), (5678, -4454, 1615)), 4, 4, 4, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0154 : BasePool := (.node gPool3p48_pool48Part0152
    gPool3p48_pool48Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0155 : BasePool := (.node gPool3p48_pool48Part0151
    gPool3p48_pool48Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0156 : BasePool := (.node gPool3p48_pool48Part0148
    gPool3p48_pool48Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0157 : BasePool := (.node gPool3p48_pool48Part0141
    gPool3p48_pool48Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0158 : BasePool := (.leaf ⟨((-3745, 5902, -2414), (290,
    -2639, -6902), (-6370, -3590,
    1105)), 4, 5, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0159 : BasePool := (.leaf ⟨((-4495, -5510, -2030), (5270,
    -4913, 1666), (-2590, -434,
    6913)), 4, 5, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0160 : BasePool := (.node gPool3p48_pool48Part0158
    gPool3p48_pool48Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0161 : BasePool := (.leaf ⟨((1615, 5522, 4646), (4930,
    -4321, 3422), (5270, 2350,
    -4625)), 4, 5, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0162 : BasePool := (.leaf ⟨((2547, 1380, -6804), (6396,
    -3285, 1728), (-2700, -6480,
    -2325)), 0, 2, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0163 : BasePool := (.node gPool3p48_pool48Part0161
    gPool3p48_pool48Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0164 : BasePool := (.node gPool3p48_pool48Part0160
    gPool3p48_pool48Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0165 : BasePool := (.leaf ⟨((799, -7310, 782), (7282,
    895,
    926), (-1010,
    670, 7295)), 2, 2, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0166 : BasePool := (.leaf ⟨((-4751, 4318, -3670), (5230,
    5185, -670), (2182, -3026,
    -6385)), 2, 4, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0167 : BasePool := (.node gPool3p48_pool48Part0165
    gPool3p48_pool48Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0168 : BasePool := (.leaf ⟨((-5185, -4930, -1870), (170,
    2465, -6970), (5270,
    -4930, -1615)), 1, 0, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0169 : BasePool := (.leaf ⟨((-6525, -2784, 2088), (0,
    -4437,
    -5916), (3480, -5220,
    3915)), 0, 5, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0170 : BasePool := (.node gPool3p48_pool48Part0168
    gPool3p48_pool48Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0171 : BasePool := (.node gPool3p48_pool48Part0167
    gPool3p48_pool48Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0172 : BasePool := (.node gPool3p48_pool48Part0164
    gPool3p48_pool48Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0173 : BasePool := (.leaf ⟨((-7105, 2030, -290), (986,
    2465,
    -6902), (-1798, -6670, -2639)), 2, 2, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0174 : BasePool := (.leaf ⟨((-3905, -3890, -4930), (790,
    5455,
    -4930), (6230, -3130, -2465)), 2, 0, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0175 : BasePool := (.node gPool3p48_pool48Part0173
    gPool3p48_pool48Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0176 : BasePool := (.leaf ⟨((6545, 3230, -1190), (3430,
    -6335, 1670), (-290, -2030, -7105)), 2, 0, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0177 : BasePool := (.leaf ⟨((-4145, -950, -6050), (-5950,
    -1105, 4250), (-1450, 7250, -145)), 1, 0, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0178 : BasePool := (.node gPool3p48_pool48Part0176
    gPool3p48_pool48Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0179 : BasePool := (.node gPool3p48_pool48Part0175
    gPool3p48_pool48Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0180 : BasePool := (.leaf ⟨((-6385, -3130,
    -2030), (-3470, 3505, 5510), (-1370, 5710, -4495)), 2, 0, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0181 : BasePool := (.leaf ⟨((-7295, 530, 1090),
    (230, 7135, -1930), (-1190, -1870, -7055)), 3, 0, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0182 : BasePool := (.node gPool3p48_pool48Part0180
    gPool3p48_pool48Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0183 : BasePool := (.leaf ⟨((607, -26, -7370),
    (7226, 1457, 590), (1450, -7250, 145)), 1, 4, 5, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0184 : BasePool := (.leaf ⟨((-4465, -3298, 4886), (-3170,
    6511, 1498), (-4970, -1190, -5345)), 1, 5, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0185 : BasePool := (.node gPool3p48_pool48Part0183
    gPool3p48_pool48Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0186 : BasePool := (.node gPool3p48_pool48Part0182
    gPool3p48_pool48Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0187 : BasePool := (.node gPool3p48_pool48Part0179
    gPool3p48_pool48Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0188 : BasePool := (.node gPool3p48_pool48Part0172
    gPool3p48_pool48Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0189 : BasePool := (.node gPool3p48_pool48Part0157
    gPool3p48_pool48Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0190 : BasePool := (.leaf ⟨((5105, 5150, -1450), (-3170,
    1297, -6554), (-4310, 5146, 3103)), 1, 5, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0191 : BasePool := (.leaf ⟨((4465, -446, 5878), (-5570,
    2095, 4390), (-1930, -7078, 929)), 1, 6, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0192 : BasePool := (.node gPool3p48_pool48Part0190
    gPool3p48_pool48Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0193 : BasePool := (.leaf ⟨((-5263, -4234, 3010), (-2234,
    5713, 4130), (-4690, 2030, -5345)), 2, 1, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0194 : BasePool := (.leaf ⟨((3247, -4454, -4930), (-6554,
    -1247, -3190), (1090, 5770, -4495)), 2, 1, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0195 : BasePool := (.node gPool3p48_pool48Part0193
    gPool3p48_pool48Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0196 : BasePool := (.node gPool3p48_pool48Part0192
    gPool3p48_pool48Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0197 : BasePool := (.leaf ⟨((-6959, 2338, 890), (-2030,
    -6815, 2030), (1462, 1666, 7055)), 2, 1, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0198 : BasePool := (.leaf ⟨((-1745, 3970, 5990), (3026,
    -5185, 4318), (6518, 3470, -401)), 2, 2, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0199 : BasePool := (.node gPool3p48_pool48Part0197
    gPool3p48_pool48Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0200 : BasePool := (.leaf ⟨((-545, -2030, -7090), (2254,
    -6815, 1778), (-7022, -2030, 1121)), 2, 3, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0201 : BasePool := (.leaf ⟨((833, 7106, 1870), (1694,
    -2017,
    6910), (7150, -350, -1855)), 2, 4, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0202 : BasePool := (.node gPool3p48_pool48Part0200
    gPool3p48_pool48Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0203 : BasePool := (.node gPool3p48_pool48Part0199
    gPool3p48_pool48Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0204 : BasePool := (.node gPool3p48_pool48Part0196
    gPool3p48_pool48Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0205 : BasePool := (.leaf ⟨((1615, 4930, 5270), (-782,
    -5249, 5150), (7174, -1682, -625)),
    2, 4, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0206 : BasePool := (.leaf ⟨((1825, 6862, 2066), (2350,
    1441,
    -6862), (-6770, 2350, -1825)), 2, 5,
    13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0207 : BasePool := (.node gPool3p48_pool48Part0205
    gPool3p48_pool48Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0208 : BasePool := (.leaf ⟨((1135, 7294, -442), (-4270,
    1025, 5950), (5930, -658, 4369)), 2, 6,
    4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0209 : BasePool := (.leaf ⟨((7009, 638, -2270), (2290,
    -145,
    7030), (562, -7366, -335)), 3, 4, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0210 : BasePool := (.node gPool3p48_pool48Part0208
    gPool3p48_pool48Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0211 : BasePool := (.node gPool3p48_pool48Part0207
    gPool3p48_pool48Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0212 : BasePool := (.leaf ⟨((2129, 5878, 3950), (5990,
    -3695, 2270), (3778, 2546, -5825)), 3, 4,
    13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0213 : BasePool := (.leaf ⟨((-2431, -5942, -3670), (4250,
    1825, -5770), (5542, -4006, 2815)), 3, 4, 17,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0214 : BasePool := (.node gPool3p48_pool48Part0212
    gPool3p48_pool48Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0215 : BasePool := (.leaf ⟨((145, 3950, 6250), (-6670,
    2767,
    -1594), (-3190, -5606, 3617)), 3, 5, 6,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0216 : BasePool := (.leaf ⟨((-7295, -1210, -70), (-70,
    847,
    -7346), (1210, -7246, -847)), 4, 6, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0217 : BasePool := (.node gPool3p48_pool48Part0215
    gPool3p48_pool48Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0218 : BasePool := (.node gPool3p48_pool48Part0214
    gPool3p48_pool48Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0219 : BasePool := (.node gPool3p48_pool48Part0211
    gPool3p48_pool48Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0220 : BasePool := (.node gPool3p48_pool48Part0204
    gPool3p48_pool48Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0221 : BasePool := (.leaf ⟨((-5345, 4970, 1190), (-70,
    -1793, 7174), (5110, 5174,
    1343)), 4, 6, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0222 : BasePool := (.leaf ⟨((6815, -2030, -2030), (-2842,
    -4031, -5510), (406, 5858,
    -4495)), 4, 1, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0223 : BasePool := (.node gPool3p48_pool48Part0221
    gPool3p48_pool48Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0224 : BasePool := (.leaf ⟨((3295, 3670, 5510), (-6530,
    2815, 2030), (-1090, -5770,
    4495)), 2, 0, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0225 : BasePool := (.leaf ⟨((-7395, 0, 0), (0, 5355,
    -5100),
    (0, -5100, -5355)), 0, 0, 0,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0226 : BasePool := (.node gPool3p48_pool48Part0224
    gPool3p48_pool48Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0227 : BasePool := (.node gPool3p48_pool48Part0223
    gPool3p48_pool48Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0228 : BasePool := (.leaf ⟨((2465, 4930, 4930), (-6670,
    145,
    3190), (2030, -5510, 4495)), 4,
    0, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0229 : BasePool := (.leaf ⟨((6545, 1190, -3230), (-1870,
    7055, -1190), (2890, 1870, 6545)), 2, 0, 0,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0230 : BasePool := (.node gPool3p48_pool48Part0228
    gPool3p48_pool48Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0231 : BasePool := (.leaf ⟨((-7055, 2210, 170), (170,
    1105,
    -7310), (-2210, -6970, -1105)), 4, 0, 0,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0232 : BasePool := (.leaf ⟨((765, 4080, 6120), (2448,
    5661,
    -4080), (-6936, 2448, -765)), 0, 4, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0233 : BasePool := (.node gPool3p48_pool48Part0231
    gPool3p48_pool48Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0234 : BasePool := (.node gPool3p48_pool48Part0230
    gPool3p48_pool48Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0235 : BasePool := (.node gPool3p48_pool48Part0227
    gPool3p48_pool48Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0236 : BasePool := (.leaf ⟨((-5661, 4080, -2448), (2448,
    -765, -6936), (-4080, -6120,
    -765)), 0, 2, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0237 : BasePool := (.leaf ⟨((2639, 290, 6902), (-1798,
    -7105, 986), (6670, -2030, -2465)),
    1, 2, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0238 : BasePool := (.node gPool3p48_pool48Part0236
    gPool3p48_pool48Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0239 : BasePool := (.leaf ⟨((3103, 6670, 754), (1450,
    145,
    -7250), (-6554, 3190, -1247)), 1,
    2, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0240 : BasePool := (.leaf ⟨((4031, 5858, -2030), (-5510,
    4495, 2030), (2842, 406, 6815)), 2, 1, 8,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0241 : BasePool := (.node gPool3p48_pool48Part0239
    gPool3p48_pool48Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0242 : BasePool := (.node gPool3p48_pool48Part0238
    gPool3p48_pool48Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0243 : BasePool := (.leaf ⟨((4031, -2030, 5858), (-2842,
    -6815, -406), (5510, -2030, -4495)),
    3, 2, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0244 : BasePool := (.leaf ⟨((2639, 6670, 1798), (6902,
    -2465, -986), (-290, 2030, -7105)), 4, 3, 10,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0245 : BasePool := (.node gPool3p48_pool48Part0243
    gPool3p48_pool48Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0246 : BasePool := (.leaf ⟨((7245, -780, 1260), (540,
    7245,
    1380), (-1380, -1260, 7155)), 0, 0, 5,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0247 : BasePool := (.leaf ⟨((-2805, -3060, -6120), (5580,
    2805, -3960), (3960, -6120, 1245)), 0, 0, 2,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0248 : BasePool := (.node gPool3p48_pool48Part0246
    gPool3p48_pool48Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0249 : BasePool := (.node gPool3p48_pool48Part0245
    gPool3p48_pool48Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0250 : BasePool := (.node gPool3p48_pool48Part0242
    gPool3p48_pool48Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0251 : BasePool := (.node gPool3p48_pool48Part0235
    gPool3p48_pool48Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0252 : BasePool := (.node gPool3p48_pool48Part0220
    gPool3p48_pool48Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0253 : BasePool := (.node gPool3p48_pool48Part0189
    gPool3p48_pool48Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0254 : BasePool := (.node gPool3p48_pool48Part0126
    gPool3p48_pool48Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0255 : BasePool := (.leaf ⟨((2805, 6840, 180),
    (-6120, 2595, -3240), (-3060, 1080, 6645)), 0, 0, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0256 : BasePool := (.leaf ⟨((-6645, -1800, 2700),
    (1800, 3075, 6480), (-2700, 6480, -2325)), 0, 0, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0257 : BasePool := (.node gPool3p48_pool48Part0255
    gPool3p48_pool48Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0258 : BasePool := (.leaf ⟨((-6165, -4080,
    -180), (720, -765, -7320), (4020, -6120, 1035)), 0, 0, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0259 : BasePool := (.leaf ⟨((-6645, -1080, -3060),
    (3240, -2595, -6120), (-180, -6840, 2805)), 0, 0, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0260 : BasePool := (.node gPool3p48_pool48Part0258
    gPool3p48_pool48Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0261 : BasePool := (.node gPool3p48_pool48Part0257
    gPool3p48_pool48Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0262 : BasePool := (.leaf ⟨((5423,
    4930, -986), (4114, -5185, -3298), (-2890, 1870, -6545)), 4, 2, 0, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0263 : BasePool := (.leaf ⟨((-5185, 170,
    -5270), (-4454, -4097, 4250), (-2822, 6154, 2975)), 2, 1, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0264 : BasePool := (.node gPool3p48_pool48Part0262
    gPool3p48_pool48Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0265 : BasePool := (.leaf ⟨((-5185,
    -5270, 170), (2822, -2975, -6154), (4454, -4250, 4097)), 3, 2, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0266 : BasePool := (.leaf ⟨((6315, 3780,
    -720), (-3780, 5835, -2520), (-720, 2520, 6915)), 0, 0, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0267 : BasePool := (.node gPool3p48_pool48Part0265
    gPool3p48_pool48Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0268 : BasePool := (.node gPool3p48_pool48Part0264
    gPool3p48_pool48Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0269 : BasePool := (.node gPool3p48_pool48Part0261
    gPool3p48_pool48Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0270 : BasePool := (.leaf ⟨((-1615, -6698, 2686), (-5270,
    2975, 4250), (-4930, -986, -5423)), 4, 5, 0, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0271 : BasePool := (.leaf ⟨((-405, -5760, -4620), (-6720,
    2205, -2160), (3060, 4080, -5355)), 0, 0, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0272 : BasePool := (.node gPool3p48_pool48Part0270
    gPool3p48_pool48Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0273 : BasePool := (.leaf ⟨((-785, -6770, -2870), (-4730,
    -1745, 5410), (-5630, 2410, -4145)), 1, 0, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0274 : BasePool := (.leaf ⟨((-4655, -1630, 5510), (-5270,
    -1615, -4930), (2290, -7030, -145)), 4, 0, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0275 : BasePool := (.node gPool3p48_pool48Part0273
    gPool3p48_pool48Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0276 : BasePool := (.node gPool3p48_pool48Part0272
    gPool3p48_pool48Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0277 : BasePool := (.leaf ⟨((-4895, 2890, -4730), (-3410,
    -6545, -470), (-4370, 1870, 5665)), 1, 0,
    2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0278 : BasePool := (.leaf ⟨((-4415, 1870, -5630), (-170,
    -7055, -2210), (-5930, -1190, 4255)), 1, 0, 2,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0279 : BasePool := (.node gPool3p48_pool48Part0277
    gPool3p48_pool48Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0280 : BasePool := (.leaf ⟨((4145, 4730, 3890), (-4270,
    -1135, 5930), (4390, -5570, 2095)), 1, 0, 9,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0281 : BasePool := (.leaf ⟨((-5105, 1450, -5150), (-50,
    7105, 2050), (5350, 1450, -4895)), 1, 0, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0282 : BasePool := (.node gPool3p48_pool48Part0280
    gPool3p48_pool48Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0283 : BasePool := (.node gPool3p48_pool48Part0279
    gPool3p48_pool48Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0284 : BasePool := (.node gPool3p48_pool48Part0276
    gPool3p48_pool48Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0285 : BasePool := (.node gPool3p48_pool48Part0269
    gPool3p48_pool48Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0286 : BasePool := (.leaf ⟨((5425, 2650, 4270), (3230,
    2975,
    -5950), (-3850, 6230,
    1025)), 1, 0, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0287 : BasePool := (.leaf ⟨((4895, 4370, 3410), (4730,
    -5665, 470), (2890, 1870, -6545)),
    1, 0, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0288 : BasePool := (.node gPool3p48_pool48Part0286
    gPool3p48_pool48Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0289 : BasePool := (.leaf ⟨((-5455, 3890, -3130), (-790,
    3905, 6230), (4930, 4930,
    -2465)), 1, 0, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0290 : BasePool := (.leaf ⟨((1105, 5950, 4250), (-6550,
    -1105, 3250), (3250, -4250,
    5105)), 2, 0, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0291 : BasePool := (.node gPool3p48_pool48Part0289
    gPool3p48_pool48Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0292 : BasePool := (.node gPool3p48_pool48Part0288
    gPool3p48_pool48Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0293 : BasePool := (.leaf ⟨((2815, -2030, 6530), (5770,
    4495, -1090),
    (-3670, 5510, 3295)), 2, 0, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0294 : BasePool := (.leaf ⟨((-895, 670, -7310), (-5270,
    -5185, 170), (-5110,
    5230, 1105)), 4, 0, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0295 : BasePool := (.node gPool3p48_pool48Part0293
    gPool3p48_pool48Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0296 : BasePool := (.leaf ⟨((-6545, 470, 3410), (-1870,
    5665, -4370), (-2890,
    -4730, -4895)), 4, 0, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0297 : BasePool := (.leaf ⟨((-4625, 5770, -50), (-2350,
    -1825, 6770), (5270, 4250,
    2975)), 1, 0, 10, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0298 : BasePool := (.node gPool3p48_pool48Part0296
    gPool3p48_pool48Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0299 : BasePool := (.node gPool3p48_pool48Part0295
    gPool3p48_pool48Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0300 : BasePool := (.node gPool3p48_pool48Part0292
    gPool3p48_pool48Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0301 : BasePool := (.leaf ⟨((-5345, 4970, -1190), (4130,
    5215,
    3230), (3010, 1670, -6545)), 3, 0, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0302 : BasePool := (.leaf ⟨((4945, 2870, 4690), (2030,
    -6815, 2030),
    (5110, -70, -5345)), 3, 0, 9, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0303 : BasePool := (.node gPool3p48_pool48Part0301
    gPool3p48_pool48Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0304 : BasePool := (.leaf ⟨((7125, -1980, 0), (1188,
    4275,
    5916),
    (-1584, -5700, 4437)), 0, 3, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0305 : BasePool := (.leaf ⟨((-2805, -5580, -3960),
    (-6732,
    1485, 2676),
    (-1224, 4620, -5643)), 0, 3, 18, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0306 : BasePool := (.node gPool3p48_pool48Part0304
    gPool3p48_pool48Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0307 : BasePool := (.node gPool3p48_pool48Part0303
    gPool3p48_pool48Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0308 : BasePool := (.leaf ⟨((-3285, 4080, -5220), (-2784,
    4437, 5220), (6012, 4284, -435)), 0, 4, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0309 : BasePool := (.leaf ⟨((7245, -1260, 780), (-396,
    -5397,
    -5040), (1428, 4896, -5355)), 0, 4, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0310 : BasePool := (.node gPool3p48_pool48Part0308
    gPool3p48_pool48Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0311 : BasePool := (.leaf ⟨((2735, 5930, 3470), (3730,
    1855,
    -6110), (-5770, 4010, -2305)), 1, 0, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0312 : BasePool := (.leaf ⟨((-7105, 2030, -290), (1270,
    3535,
    -6370), (-1610, -6170, -3745)), 2, 0, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0313 : BasePool := (.node gPool3p48_pool48Part0311
    gPool3p48_pool48Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0314 : BasePool := (.node gPool3p48_pool48Part0310
    gPool3p48_pool48Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0315 : BasePool := (.node gPool3p48_pool48Part0307
    gPool3p48_pool48Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0316 : BasePool := (.node gPool3p48_pool48Part0300
    gPool3p48_pool48Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0317 : BasePool := (.node gPool3p48_pool48Part0285
    gPool3p48_pool48Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0318 : BasePool := (.leaf ⟨((-7105, -290, 2030), (1610,
    3745, 6170), (-1270, 6370, -3535)), 3, 0, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0319 : BasePool := (.leaf ⟨((-4145, -4270, 4390), (-4730,
    -1135, -5570), (3890, -5930, -2095)), 3, 0, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0320 : BasePool := (.node gPool3p48_pool48Part0318
    gPool3p48_pool48Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0321 : BasePool := (.leaf ⟨((-2735, -3730, -5770),
    (-5930,
    -1855, 4010), (-3470, 6110, -2305)), 4, 0, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0322 : BasePool := (.leaf ⟨((-2735, -5770, -3730),
    (-3470,
    -2305, 6110), (-5930, 4010, -1855)), 4, 0, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0323 : BasePool := (.node gPool3p48_pool48Part0321
    gPool3p48_pool48Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0324 : BasePool := (.node gPool3p48_pool48Part0320
    gPool3p48_pool48Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0325 : BasePool := (.leaf ⟨((-4851, -3060, -4668), (5580,
    -2805, -3960), (-132, -6120, 4149)), 0,
    2, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0326 : BasePool := (.leaf ⟨((2421, 6120, 3372), (6840,
    -2805, 180), (1428, 3060, -6579)), 0, 3, 2,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0327 : BasePool := (.node gPool3p48_pool48Part0325
    gPool3p48_pool48Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0328 : BasePool := (.leaf ⟨((3285, 6480, -1380), (-1728,
    2325, 6804), (6396, -2700, 2547)), 0, 3, 7,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0329 : BasePool := (.leaf ⟨((-765, 4080, 6120), (6672,
    -2205, 2304), (3096, 5760, -3453)), 0, 3, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0330 : BasePool := (.node gPool3p48_pool48Part0328
    gPool3p48_pool48Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0331 : BasePool := (.node gPool3p48_pool48Part0327
    gPool3p48_pool48Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0332 : BasePool := (.node gPool3p48_pool48Part0324
    gPool3p48_pool48Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0333 : BasePool := (.leaf ⟨((7293, 1080, 576), (1224,
    -6435,
    -3432), (0, 3480, -6525)), 0,
    3, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0334 : BasePool := (.leaf ⟨((3723, 1836, 6120), (1260,
    -7155, 1380), (6264, 348, -3915)), 0, 4, 11,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0335 : BasePool := (.node gPool3p48_pool48Part0333
    gPool3p48_pool48Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0336 : BasePool := (.leaf ⟨((3915, 3480, 5220), (4776,
    -5643, 180), (4068, 3276, -5235)), 0, 4, 14,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0337 : BasePool := (.leaf ⟨((3213, 6516, -1380), (3060,
    -2805, -6120), (-5916, 2088, -3915)), 0, 4, 17,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0338 : BasePool := (.node gPool3p48_pool48Part0336
    gPool3p48_pool48Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0339 : BasePool := (.node gPool3p48_pool48Part0335
    gPool3p48_pool48Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0340 : BasePool := (.leaf ⟨((-3555, -6288, -1584),
    (-4080,
    765, 6120), (-5040, 3816,
    -3837)), 0, 5, 13, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0341 : BasePool := (.leaf ⟨((-6315, 3456, 1692), (-720,
    2133, -7044), (-3780, -6180,
    -1485)), 0, 6, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0342 : BasePool := (.node gPool3p48_pool48Part0340
    gPool3p48_pool48Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0343 : BasePool := (.leaf ⟨((-3555, -1584, -6288), (5040,
    3837, -3816), (4080,
    -6120, -765)), 0, 6, 10, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0344 : BasePool := (.leaf ⟨((2805, 3060, 6120), (-5580,
    4851, 132), (-3960, -4668,
    4149)), 0, 6, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0345 : BasePool := (.node gPool3p48_pool48Part0343
    gPool3p48_pool48Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0346 : BasePool := (.node gPool3p48_pool48Part0342
    gPool3p48_pool48Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0347 : BasePool := (.node gPool3p48_pool48Part0339
    gPool3p48_pool48Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0348 : BasePool := (.node gPool3p48_pool48Part0332
    gPool3p48_pool48Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0349 : BasePool := (.leaf ⟨((-7125, 1584, 1188), (0,
    4437,
    -5916), (-1980, -5700, -4275)), 0, 6, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0350 : BasePool := (.leaf ⟨((6545, -2890, 1870), (-3410,
    -4895,
    4370), (-470, -4730, -5665)), 2, 0, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0351 : BasePool := (.node gPool3p48_pool48Part0349
    gPool3p48_pool48Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0352 : BasePool := (.leaf ⟨((4975, -2750, 4730), (-4730,
    -5375, 1850), (2750, -4270, -5375)), 2, 0, 8, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0353 : BasePool := (.leaf ⟨((4851, 2268, -5100), (3132,
    -6699,
    0), (-4620, -2160, -5355)), 0, 1, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0354 : BasePool := (.node gPool3p48_pool48Part0352
    gPool3p48_pool48Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0355 : BasePool := (.node gPool3p48_pool48Part0351
    gPool3p48_pool48Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0356 : BasePool := (.leaf ⟨((-3555, -5040, -4080),
    (-1584, -3837, 6120), (-6288, 3816, 765)), 0, 1, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0357 : BasePool := (.leaf ⟨((981, 4608, 5700), (-1008,
    5781, -4500), (-7260, -180, 1395)), 0, 1, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0358 : BasePool := (.node gPool3p48_pool48Part0356
    gPool3p48_pool48Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0359 : BasePool := (.leaf ⟨((6147, -4104, -240),
    (1800, 3075, -6480), (3696, 5328, 3555)), 0, 1, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0360 : BasePool := (.leaf ⟨((3339, 6552, -780), (6552,
    -3189, 1260), (780, -1260, -7245)), 0, 1, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0361 : BasePool := (.node gPool3p48_pool48Part0359
    gPool3p48_pool48Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0362 : BasePool := (.node gPool3p48_pool48Part0358
    gPool3p48_pool48Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0363 : BasePool := (.node gPool3p48_pool48Part0355
    gPool3p48_pool48Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0364 : BasePool := (.leaf ⟨((-1395,
    -7260, -180), (2724, -693, 6840), (-6732, 1224, 2805)), 0, 1, 11, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0365 : BasePool := (.leaf ⟨((-3555, -4080,
    -5040), (-6288, 765, 3816), (-1584, 6120, -3837)), 0, 2, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0366 : BasePool := (.node gPool3p48_pool48Part0364
    gPool3p48_pool48Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0367 : BasePool := (.leaf ⟨((2589, 5040,
    4752), (6480, -3555, 240), (2448, 4080, -5661)), 0, 2, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0368 : BasePool := (.leaf ⟨((3723, 6120, -1836),
    (-4536, 1035, -5748), (-4500, 4020, 4275)), 0, 2, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0369 : BasePool := (.node gPool3p48_pool48Part0367
    gPool3p48_pool48Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0370 : BasePool := (.node gPool3p48_pool48Part0366
    gPool3p48_pool48Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0371 : BasePool := (.leaf ⟨((6147, -240,
    -4104), (3696, 3555, 5328), (1800, -6480, 3075)), 0, 2, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0372 : BasePool := (.leaf ⟨((5643, -180, -4776),
    (3276, -5235, 4068), (-3480, -5220, -3915)), 0, 2, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0373 : BasePool := (.node gPool3p48_pool48Part0371
    gPool3p48_pool48Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0374 : BasePool := (.leaf ⟨((4365, 3780,
    4620), (252, -5835, 4536), (5964, -2520, -3573)), 0, 2, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0375 : BasePool := (.leaf ⟨((-765, -7344, 408),
    (-6480, 867, 3456), (-3480, 0, -6525)), 0, 5, 3, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0376 : BasePool := (.node gPool3p48_pool48Part0374
    gPool3p48_pool48Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0377 : BasePool := (.node gPool3p48_pool48Part0373
    gPool3p48_pool48Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0378 : BasePool := (.node gPool3p48_pool48Part0370
    gPool3p48_pool48Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0379 : BasePool := (.node gPool3p48_pool48Part0363
    gPool3p48_pool48Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0380 : BasePool := (.node gPool3p48_pool48Part0348
    gPool3p48_pool48Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0381 : BasePool := (.node gPool3p48_pool48Part0317
    gPool3p48_pool48Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0382 : BasePool := (.leaf ⟨((3555, 3696, 5328), (-240,
    6147,
    -4104), (-6480, 1800, 3075)), 0, 5, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0383 : BasePool := (.leaf ⟨((-2595, -4968, -4824), (6120,
    765, -4080), (3240, -5424, 3843)), 0, 5, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0384 : BasePool := (.node gPool3p48_pool48Part0382
    gPool3p48_pool48Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0385 : BasePool := (.leaf ⟨((2805, 1224, 6732), (3960,
    5643,
    -2676), (-5580, 4620, 1485)), 0, 5, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0386 : BasePool := (.leaf ⟨((765, 3816, 6288), (6120,
    -3837,
    1584), (4080, 5040, -3555)), 0, 5, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0387 : BasePool := (.node gPool3p48_pool48Part0385
    gPool3p48_pool48Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0388 : BasePool := (.node gPool3p48_pool48Part0384
    gPool3p48_pool48Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0389 : BasePool := (.leaf ⟨((5235, 4284, 2988), (5220,
    -4437, -2784), (180, 4080, -6165)), 0, 6, 3, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0390 : BasePool := (.leaf ⟨((-2595, -4824, -4968),
    (-3240,
    -3843, 5424), (-6120, 4080, -765)), 0, 6, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0391 : BasePool := (.node gPool3p48_pool48Part0389
    gPool3p48_pool48Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0392 : BasePool := (.leaf ⟨((-3843, -4824, -4080), (3240,
    2595, -6120), (5424, -4968, 765)), 0, 1, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0393 : BasePool := (.leaf ⟨((5517, 3156, -3780), (4020,
    -6165, 720), (-2844, -2592, -6315)), 0, 1, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0394 : BasePool := (.node gPool3p48_pool48Part0392
    gPool3p48_pool48Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0395 : BasePool := (.node gPool3p48_pool48Part0391
    gPool3p48_pool48Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0396 : BasePool := (.node gPool3p48_pool48Part0388
    gPool3p48_pool48Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0397 : BasePool := (.leaf ⟨((3213, 4284, 5100), (6660,
    -1995, -2520), (-84, 5688, -4725)),
    0, 1, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0398 : BasePool := (.leaf ⟨((7029, -2028, 1080), (1428,
    6579, 3060), (-1800, -2700, 6645)), 0, 1,
    10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0399 : BasePool := (.node gPool3p48_pool48Part0397
    gPool3p48_pool48Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0400 : BasePool := (.leaf ⟨((3837, 5040, 3816), (-1584,
    -3555, 6288), (6120, -4080, -765)), 0,
    2, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0401 : BasePool := (.leaf ⟨((-6579, -3060, 1428), (-2700,
    6645, 1800), (-2028, 1080, -7029)), 0, 2, 8,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0402 : BasePool := (.node gPool3p48_pool48Part0400
    gPool3p48_pool48Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0403 : BasePool := (.node gPool3p48_pool48Part0399
    gPool3p48_pool48Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0404 : BasePool := (.leaf ⟨((-911, -6998, -2210), (-1430,
    -2015, 6970), (-7198, 1286,
    -1105)), 1, 1, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0405 : BasePool := (.leaf ⟨((-5215, -4570, 2570), (3962,
    -5809, -2290), (3434, -238,
    6545)), 1, 1, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0406 : BasePool := (.node gPool3p48_pool48Part0404
    gPool3p48_pool48Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0407 : BasePool := (.leaf ⟨((2591, -3262, 6110), (-3010,
    5345, 4130), (-6238,
    -3934, 545)), 1, 1, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0408 : BasePool := (.leaf ⟨((-2815, -3670, -5770), (5542,
    2431, -4250), (4006, -5942,
    1825)), 1, 1, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0409 : BasePool := (.node gPool3p48_pool48Part0407
    gPool3p48_pool48Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0410 : BasePool := (.node gPool3p48_pool48Part0406
    gPool3p48_pool48Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0411 : BasePool := (.node gPool3p48_pool48Part0403
    gPool3p48_pool48Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0412 : BasePool := (.node gPool3p48_pool48Part0396
    gPool3p48_pool48Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0413 : BasePool := (.leaf ⟨((-5263, 3866, 3470), (5066,
    4913, 2210), (-1150, 3950, -6145)), 1, 1, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0414 : BasePool := (.leaf ⟨((-3617, -5606, 3190), (1594,
    2767,
    6670), (-6250, 3950, -145)), 1, 1, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0415 : BasePool := (.node gPool3p48_pool48Part0413
    gPool3p48_pool48Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0416 : BasePool := (.leaf ⟨((-2849, -1982, -6530), (290,
    -7105, 2030), (-6818, 526, 2815)), 1, 1, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0417 : BasePool := (.leaf ⟨((-6127, -3886, 1430), (-4114,
    5423,
    -2890), (470, -3190, -6655)), 1, 1, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0418 : BasePool := (.node gPool3p48_pool48Part0416
    gPool3p48_pool48Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0419 : BasePool := (.node gPool3p48_pool48Part0415
    gPool3p48_pool48Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0420 : BasePool := (.leaf ⟨((4879, 4522, -3230),
    (-2470, 5615, 4130), (4978, -1646, 5215)), 1, 1, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0421 : BasePool := (.leaf ⟨((-1247, 754, -7250), (2546,
    -6847, -1150), (-6830, -2690, 895)), 1, 1, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0422 : BasePool := (.node gPool3p48_pool48Part0420
    gPool3p48_pool48Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0423 : BasePool := (.leaf ⟨((-5839, -502, -4510),
    (2630, 5615, -4030), (3698, -4786, -4255)), 1, 1, 14, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0424 : BasePool := (.leaf ⟨((-2975, -4250, -5270),
    (-4022, -3521, 5110), (-5446, 4922, -895)), 1, 1, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0425 : BasePool := (.node gPool3p48_pool48Part0423
    gPool3p48_pool48Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0426 : BasePool := (.node gPool3p48_pool48Part0422
    gPool3p48_pool48Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0427 : BasePool := (.node gPool3p48_pool48Part0419
    gPool3p48_pool48Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0428 : BasePool := (.leaf ⟨((-3679, 3878, -5110), (-4550,
    2575, 5230), (4522, 5746, 1105)), 1, 1, 16, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0429 : BasePool := (.leaf ⟨((-5729, 1078, -4550), (-1190,
    -7295, -230), (-4522, 554, 5825)), 1, 1, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0430 : BasePool := (.node gPool3p48_pool48Part0428
    gPool3p48_pool48Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0431 : BasePool := (.leaf ⟨((-911, -2210, -6998), (7198,
    1105, -1286), (1430, -6970, 2015)), 1, 2, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0432 : BasePool := (.leaf ⟨((-5215, 2570, -4570), (-3434,
    -6545, 238), (-3962, 2290, 5809)), 1, 2, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0433 : BasePool := (.node gPool3p48_pool48Part0431
    gPool3p48_pool48Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0434 : BasePool := (.node gPool3p48_pool48Part0430
    gPool3p48_pool48Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0435 : BasePool := (.leaf ⟨((-5263, 3470, 3866), (1150,
    6145, -3950), (-5066, -2210, -4913)), 1, 2, 9,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0436 : BasePool := (.leaf ⟨((5185, 1870, 4930), (-974,
    7135,
    -1682), (-5182, 530, 5249)), 1, 2, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0437 : BasePool := (.node gPool3p48_pool48Part0435
    gPool3p48_pool48Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0438 : BasePool := (.leaf ⟨((2591, 6110, -3262), (6238,
    -545, 3934), (3010, -4130, -5345)), 1, 2, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0439 : BasePool := (.leaf ⟨((-2815, -5770, -3670), (4006,
    1825, -5942), (5542, -4250, 2431)), 1, 2, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0440 : BasePool := (.node gPool3p48_pool48Part0438
    gPool3p48_pool48Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0441 : BasePool := (.node gPool3p48_pool48Part0437
    gPool3p48_pool48Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0442 : BasePool := (.node gPool3p48_pool48Part0434
    gPool3p48_pool48Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0443 : BasePool := (.node gPool3p48_pool48Part0427
    gPool3p48_pool48Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0444 : BasePool := (.node gPool3p48_pool48Part0412
    gPool3p48_pool48Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0445 : BasePool := (.leaf ⟨((-2975, -5270, -4250), (5446,
    895, -4922), (4022,
    -5110, 3521)), 1, 2, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0446 : BasePool := (.leaf ⟨((-6127, 1430, -3886), (-470,
    6655, 3190), (4114, 2890,
    -5423)), 1, 2, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0447 : BasePool := (.node gPool3p48_pool48Part0445
    gPool3p48_pool48Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0448 : BasePool := (.leaf ⟨((4879, -3230, 4522), (-4978,
    -5215, 1646), (2470,
    -4130, -5615)), 1, 2, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0449 : BasePool := (.leaf ⟨((-5839, -4510, -502), (-3698,
    4255, 4786), (-2630,
    4030, -5615)), 1, 2, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0450 : BasePool := (.node gPool3p48_pool48Part0448
    gPool3p48_pool48Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0451 : BasePool := (.node gPool3p48_pool48Part0447
    gPool3p48_pool48Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0452 : BasePool := (.leaf ⟨((6127, -470, 4114), (-1430,
    6655,
    2890), (-3886, -3190, 5423)), 1, 3, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0453 : BasePool := (.leaf ⟨((5215, 4570, -2570), (-4406,
    1855,
    -5642), (-2842, 5510, 4031)), 1, 3, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0454 : BasePool := (.node gPool3p48_pool48Part0452
    gPool3p48_pool48Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0455 : BasePool := (.leaf ⟨((-6847, -1150, 2546), (-2690,
    895, -6830), (754, -7250, -1247)), 1, 3, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0456 : BasePool := (.leaf ⟨((383, 7250, 1406), (6910,
    145,
    -2630), (-2606, 1450, -6767)), 1, 3, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0457 : BasePool := (.node gPool3p48_pool48Part0455
    gPool3p48_pool48Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0458 : BasePool := (.node gPool3p48_pool48Part0454
    gPool3p48_pool48Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0459 : BasePool := (.node gPool3p48_pool48Part0451
    gPool3p48_pool48Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0460 : BasePool := (.leaf ⟨((-2431, -6970,
    -442), (-1142, -65, 7306), (-6890, 2470, -1055)), 1, 3, 14, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0461 : BasePool := (.leaf ⟨((-7201, -1090,
    -1282), (1682, -4495, -5626), (50, -5770, 4625)), 1, 3, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0462 : BasePool := (.node gPool3p48_pool48Part0460
    gPool3p48_pool48Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0463 : BasePool := (.leaf ⟨((4465, 1930,
    -5570), (2074, -7055, -782), (-5518, -1090, -4801)), 1, 3, 16, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0464 : BasePool := (.leaf ⟨((-4913, -3950,
    -3866), (2210, -6145, 3470), (-5066, 1150, 5263)), 1, 3, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0465 : BasePool := (.node gPool3p48_pool48Part0463
    gPool3p48_pool48Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0466 : BasePool := (.node gPool3p48_pool48Part0462
    gPool3p48_pool48Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0467 : BasePool := (.leaf ⟨((-5759, 3862, -2570), (3590,
    6305, 1430), (2938, -134, -6785)), 1, 4, 7, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0468 : BasePool := (.leaf ⟨((5215, -2570, 4570), (-2842,
    4031, 5510), (-4406, -5642, 1855)), 1, 4, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0469 : BasePool := (.node gPool3p48_pool48Part0467
    gPool3p48_pool48Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0470 : BasePool := (.leaf ⟨((6239, -3502, -1870), (-3950,
    -5825, -2270), (-398, 2914, -6785)), 1, 4, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0471 : BasePool := (.leaf ⟨((-7201, -1282, -1090), (50,
    4625, -5770), (1682, -5626, -4495)), 1, 4, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0472 : BasePool := (.node gPool3p48_pool48Part0470
    gPool3p48_pool48Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0473 : BasePool := (.node gPool3p48_pool48Part0469
    gPool3p48_pool48Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0474 : BasePool := (.node gPool3p48_pool48Part0466
    gPool3p48_pool48Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0475 : BasePool := (.node gPool3p48_pool48Part0459
    gPool3p48_pool48Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0476 : BasePool := (.leaf ⟨((-4913, -3866, -3950),
    (-5066,
    5263, 1150), (2210, 3470,
    -6145)), 1, 4, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0477 : BasePool := (.leaf ⟨((4607, 5774, 350), (-5474,
    4207,
    2650), (1870, -1910, 6895)),
    1, 4, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0478 : BasePool := (.node gPool3p48_pool48Part0476
    gPool3p48_pool48Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0479 : BasePool := (.leaf ⟨((2465, 6902, 986), (3130,
    -161,
    -6698), (-6230, 2650, -2975)),
    1, 5, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0480 : BasePool := (.leaf ⟨((-3745, -4990, -3970), (6370,
    -3137, -2066), (-290, -4466, 5887)), 1, 5,
    5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0481 : BasePool := (.node gPool3p48_pool48Part0479
    gPool3p48_pool48Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0482 : BasePool := (.node gPool3p48_pool48Part0478
    gPool3p48_pool48Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0483 : BasePool := (.leaf ⟨((-7295, -1010, 670), (670,
    -6767, -2906), (1010, -2806,
    6767)), 1, 5, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0484 : BasePool := (.leaf ⟨((145, 3190, 6670), (4250,
    5423,
    -2686), (-6050, 3886, -1727)),
    1, 5, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0485 : BasePool := (.node gPool3p48_pool48Part0483
    gPool3p48_pool48Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0486 : BasePool := (.leaf ⟨((5105, 4538, 2834), (-4310,
    5809, -1538), (-3170, -590, 6655)),
    1, 5, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0487 : BasePool := (.leaf ⟨((6815, -2842, -406), (2870,
    6719, 1142), (-70, -1210, 7295)), 1, 5,
    10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0488 : BasePool := (.node gPool3p48_pool48Part0486
    gPool3p48_pool48Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0489 : BasePool := (.node gPool3p48_pool48Part0485
    gPool3p48_pool48Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0490 : BasePool := (.node gPool3p48_pool48Part0482
    gPool3p48_pool48Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0491 : BasePool := (.leaf ⟨((-1105, -4522, -5746),
    (-5110,
    -3679, 3878), (-5230,
    4550, -2575)), 1, 5, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0492 : BasePool := (.leaf ⟨((-6545, -3434, 238), (-470,
    385,
    -7370), (3410, -6538,
    -559)), 1, 5, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0493 : BasePool := (.node gPool3p48_pool48Part0491
    gPool3p48_pool48Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0494 : BasePool := (.leaf ⟨((-1265, -7274, 418), (5830,
    -1265, -4370), (4370,
    -418, 5951)), 1, 5, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0495 : BasePool := (.leaf ⟨((1825, -2066, 6862), (6770,
    -1825, -2350), (2350, 6862,
    1441)), 1, 5, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0496 : BasePool := (.node gPool3p48_pool48Part0494
    gPool3p48_pool48Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0497 : BasePool := (.node gPool3p48_pool48Part0493
    gPool3p48_pool48Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0498 : BasePool := (.leaf ⟨((6545, 1406, -3142), (3230,
    -175, 6650),
    (1190, -7258, -769)), 1, 5, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0499 : BasePool := (.leaf ⟨((-7055, -782, 2074), (2210,
    -1951, 6782), (-170,
    7090, 2095)), 1, 5, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0500 : BasePool := (.node gPool3p48_pool48Part0498
    gPool3p48_pool48Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0501 : BasePool := (.leaf ⟨((-6545, -986, 3298), (1670,
    -7105, 1190), (3010,
    1798, 6511)), 1, 6, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0502 : BasePool := (.leaf ⟨((2465, 986, 6902), (-6230,
    -2975, 2650), (3130, -6698,
    -161)), 1, 6, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0503 : BasePool := (.node gPool3p48_pool48Part0501
    gPool3p48_pool48Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0504 : BasePool := (.node gPool3p48_pool48Part0500
    gPool3p48_pool48Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0505 : BasePool := (.node gPool3p48_pool48Part0497
    gPool3p48_pool48Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0506 : BasePool := (.node gPool3p48_pool48Part0490
    gPool3p48_pool48Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0507 : BasePool := (.node gPool3p48_pool48Part0475
    gPool3p48_pool48Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0508 : BasePool := (.node gPool3p48_pool48Part0444
    gPool3p48_pool48Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0509 : BasePool := (.node gPool3p48_pool48Part0381
    gPool3p48_pool48Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p48_pool48Part0510 : BasePool := (.node gPool3p48_pool48Part0254
    gPool3p48_pool48Part0509)

/-- Generated certificate root. -/
noncomputable def pool48 : BasePool := gPool3p48_pool48Part0510

theorem pool48_ok : poolValid 17 29 dirs17 dirs29 pool48 = true := by
  decide +kernel

end Sun273568.Quad.Geo3
