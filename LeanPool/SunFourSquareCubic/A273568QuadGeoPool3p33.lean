/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable3

/-! # Quad Geo Pool3p33 -/

@[expose] public section

namespace Sun273568.Quad.Geo3
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool33` for the quad geo pool3p33 case. -/
noncomputable abbrev gPool3p33_pool33_part_0000 : BasePool := (.leaf ⟨((4145, -5306, 3058), (-2870,
    -4945, -4690), (5410, 1442, -4831)), 4, 6, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0001 : BasePool := (.leaf ⟨((1745, -6770, 2410), (-1490,
    -2767,
    -6694), (7030, 1094, -2017)), 4, 6, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0002 : BasePool := (.node gPool3p33_pool33_part_0000
    gPool3p33_pool33_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0003 : BasePool := (.leaf ⟨((-4895, -1450, -5350), (2890,
    5423, -4114), (4730, -4814, -3023)), 4, 6, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0004 : BasePool := (.leaf ⟨((-2975, -6154, 2822), (6230,
    -3695,
    -1490), (2650, 1778, 6671)), 4, 6, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0005 : BasePool := (.node gPool3p33_pool33_part_0003
    gPool3p33_pool33_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0006 : BasePool := (.node gPool3p33_pool33_part_0002
    gPool3p33_pool33_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0007 : BasePool := (.leaf ⟨((4145, -6050, -950),
    (-5630, -3313, -3466), (2410, 2666, -6463)), 4, 6, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0008 : BasePool := (.leaf ⟨((1105, 6902, 2414), (3590,
    -2639, 5902), (6370, 290, -3745)), 4, 6, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0009 : BasePool := (.node gPool3p33_pool33_part_0007
    gPool3p33_pool33_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0010 : BasePool := (.leaf ⟨((-1855, -6650, 2650), (4010,
    -3233, -5306), (5930, 106, 4417)), 4, 6, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0011 : BasePool := (.leaf ⟨((7055, 1666, 1462), (1870,
    -1855,
    -6910), (-1190, 6962, -2191)), 4, 6, 18, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0012 : BasePool := (.node gPool3p33_pool33_part_0010
    gPool3p33_pool33_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0013 : BasePool := (.node gPool3p33_pool33_part_0009
    gPool3p33_pool33_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0014 : BasePool := (.node gPool3p33_pool33_part_0006
    gPool3p33_pool33_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0015 : BasePool := (.leaf ⟨((-4321, -2378,
    5510), (-4930, -2465, -4930), (3422, -6554, -145)), 3, 1, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0016 : BasePool := (.leaf ⟨((799, 7310, -782),
    (5950, -1105, -4250), (-4318, -170, -6001)), 3, 3, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0017 : BasePool := (.node gPool3p33_pool33_part_0015
    gPool3p33_pool33_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0018 : BasePool := (.leaf ⟨((4495, 2030,
    -5510), (5770, -2815, 3670), (-1090, -6530, -3295)), 3, 0, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0019 : BasePool := (.leaf ⟨((5425, 3850,
    3230), (-4270, 1025, 5950), (2650, -6230, 2975)), 2, 0, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0020 : BasePool := (.node gPool3p33_pool33_part_0018
    gPool3p33_pool33_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0021 : BasePool := (.node gPool3p33_pool33_part_0017
    gPool3p33_pool33_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0022 : BasePool := (.leaf ⟨((5345, 2030, 4690), (-70,
    6815,
    -2870), (-5110, 2030, 4945)), 2, 0, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0023 : BasePool := (.leaf ⟨((-2805,
    3960, -5580), (6120, 4149, -132), (3060, -4668, -4851)), 0, 6, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0024 : BasePool := (.node gPool3p33_pool33_part_0022
    gPool3p33_pool33_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0025 : BasePool := (.leaf ⟨((-1615, -4930, -5270),
    (-7030,
    -145, 2290), (-1630, 5510, -4655)), 2, 0, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0026 : BasePool := (.leaf ⟨((3295, 4570, 4790), (370,
    5215,
    -5230), (-6610, 2570, 2095)), 2, 0, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0027 : BasePool := (.node gPool3p33_pool33_part_0025
    gPool3p33_pool33_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0028 : BasePool := (.node gPool3p33_pool33_part_0024
    gPool3p33_pool33_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0029 : BasePool := (.node gPool3p33_pool33_part_0021
    gPool3p33_pool33_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0030 : BasePool := (.node gPool3p33_pool33_part_0014
    gPool3p33_pool33_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0031 : BasePool := (.leaf ⟨((-4131, -5208, -3240), (-408,
    4131, -6120), (6120, -3240,
    -2595)), 0, 1, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0032 : BasePool := (.leaf ⟨((3213, 2484, -6180), (3060,
    -6645, -1080), (-5916, -2088,
    -3915)), 0, 1, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0033 : BasePool := (.node gPool3p33_pool33_part_0031
    gPool3p33_pool33_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0034 : BasePool := (.leaf ⟨((-1131, 7308, 0), (5292, 819,
    -5100), (-5040, -780,
    -5355)), 0, 4, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0035 : BasePool := (.leaf ⟨((-5835, -4284, -1512),
    (-3780,
    3213, 5484), (-2520, 5100,
    -4725)), 0, 5, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0036 : BasePool := (.node gPool3p33_pool33_part_0034
    gPool3p33_pool33_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0037 : BasePool := (.node gPool3p33_pool33_part_0033
    gPool3p33_pool33_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0038 : BasePool := (.leaf ⟨((-2805, -4248, 5364), (-6120,
    -1035, -4020),
    (3060, -5964, -3123)), 0, 6, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0039 : BasePool := (.leaf ⟨((-4321, 3422, 4930), (2350,
    -4625, 5270),
    (5522, 4646, 1615)), 2, 1, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0040 : BasePool := (.node gPool3p33_pool33_part_0038
    gPool3p33_pool33_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0041 : BasePool := (.leaf ⟨((-4561, -5698, -1190),
    (-5390,
    4705,
    -1870), (2198, -286, -7055)), 2, 1, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0042 : BasePool := (.leaf ⟨((-1343, 2326, 6890), (2074,
    -6593, 2630),
    (6970, 2410, 545)), 2, 1, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0043 : BasePool := (.node gPool3p33_pool33_part_0041
    gPool3p33_pool33_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0044 : BasePool := (.node gPool3p33_pool33_part_0040
    gPool3p33_pool33_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0045 : BasePool := (.node gPool3p33_pool33_part_0037
    gPool3p33_pool33_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0046 : BasePool := (.leaf ⟨((527, -5014, 5410), (-986,
    -5423, -4930), (7310, -370, -1055)), 2, 1, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0047 : BasePool := (.leaf ⟨((3695, -5878, -2546), (5990,
    2129, 3778), (-2270, -3950, 5825)), 2, 6, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0048 : BasePool := (.node gPool3p33_pool33_part_0046
    gPool3p33_pool33_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0049 : BasePool := (.leaf ⟨((145, -7250, -1450), (590,
    1457, -7226), (7370, 26, 607)), 2, 6, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0050 : BasePool := (.leaf ⟨((-895, -6250, 3850), (-3430,
    -3073,
    -5786), (6490, -2486, -2527)), 2, 6, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0051 : BasePool := (.node gPool3p33_pool33_part_0049
    gPool3p33_pool33_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0052 : BasePool := (.node gPool3p33_pool33_part_0048
    gPool3p33_pool33_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0053 : BasePool := (.leaf ⟨((-895, -7310, -670),
    (-7282, 799, 1010), (-926, 782, -7295)), 3, 1, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0054 : BasePool := (.leaf ⟨((-1457, 7250, -26), (-590,
    -145, -7370), (-7226, -1450, 607)), 3, 2, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0055 : BasePool := (.node gPool3p33_pool33_part_0053
    gPool3p33_pool33_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0056 : BasePool := (.leaf ⟨((-847, 1210, -7246), (-70,
    -7295, -1210), (-7346, -70, 847)), 3, 2, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0057 : BasePool := (.leaf ⟨((3841, 5150, -3662), (-6238,
    3775,
    -1234), (1010, 3730, 6305)), 3, 2, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0058 : BasePool := (.node gPool3p33_pool33_part_0056
    gPool3p33_pool33_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0059 : BasePool := (.node gPool3p33_pool33_part_0055
    gPool3p33_pool33_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0060 : BasePool := (.node gPool3p33_pool33_part_0052
    gPool3p33_pool33_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0061 : BasePool := (.node gPool3p33_pool33_part_0045
    gPool3p33_pool33_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0062 : BasePool := (.node gPool3p33_pool33_part_0030
    gPool3p33_pool33_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0063 : BasePool := (.leaf ⟨((625, 5270, -5150), (-7174,
    1615, 782), (1682, 4930, 5249)), 3, 3, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0064 : BasePool := (.leaf ⟨((3905,
    -6230, -790), (154, 1025, -7322), (6278, 3850, 671)), 3, 3, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0065 : BasePool := (.node gPool3p33_pool33_part_0063
    gPool3p33_pool33_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0066 : BasePool := (.leaf ⟨((-4207,
    -5474, -2650), (5774, -4607, 350), (-1910, -1870, 6895)), 3, 4, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0067 : BasePool := (.leaf ⟨((5185, 5066,
    1462), (4730, -5375, 1850), (2330, -362, -7009)), 3, 6, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0068 : BasePool := (.node gPool3p33_pool33_part_0066
    gPool3p33_pool33_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0069 : BasePool := (.node gPool3p33_pool33_part_0065
    gPool3p33_pool33_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0070 : BasePool := (.leaf ⟨((145,
    6554, -3422), (230, -3425, -6550), (-7390, 22, -271)), 3, 6, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0071 : BasePool := (.leaf ⟨((-1615, 5962,
    -4066), (6970, 209, -2462), (-1870, -4370, -5665)), 3, 6, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0072 : BasePool := (.node gPool3p33_pool33_part_0070
    gPool3p33_pool33_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0073 : BasePool := (.leaf ⟨((-145,
    -3190, 6670), (7250, 1247, 754), (-1450, 6554, 3103)), 2, 6, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0074 : BasePool := (.leaf ⟨((545, 6890,
    -2630), (-6970, 1343, 2074), (2410, 2326, 6593)), 2, 5, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0075 : BasePool := (.node gPool3p33_pool33_part_0073
    gPool3p33_pool33_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0076 : BasePool := (.node gPool3p33_pool33_part_0072
    gPool3p33_pool33_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0077 : BasePool := (.node gPool3p33_pool33_part_0069
    gPool3p33_pool33_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0078 : BasePool := (.leaf ⟨((-3953, -6154, 1090), (-5846,
    4097, 1930), (-2210, 170, -7055)), 3, 1, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0079 : BasePool := (.leaf ⟨((-1615, 1630, -7030), (782,
    7201, 1490), (7174, -418, -1745)), 3, 1, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0080 : BasePool := (.node gPool3p33_pool33_part_0078
    gPool3p33_pool33_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0081 : BasePool := (.leaf ⟨((2639, 6902, -290), (-6670,
    2465, -2030), (-1798, 986, 7105)), 2, 1, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0082 : BasePool := (.leaf ⟨((1105,
    -4250, -5950), (7250, -145, 1450), (-950, -6050, 4145)), 2, 0, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0083 : BasePool := (.node gPool3p33_pool33_part_0081
    gPool3p33_pool33_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0084 : BasePool := (.node gPool3p33_pool33_part_0080
    gPool3p33_pool33_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0085 : BasePool := (.leaf ⟨((3723, 6264, 1260), (6120,
    -3915, 1380), (1836, 348, -7155)), 0, 1, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0086 : BasePool := (.leaf ⟨((1855,
    -4010, 5930), (682, -5999, -4270), (7126, 1618, -1135)), 2, 1, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0087 : BasePool := (.node gPool3p33_pool33_part_0085
    gPool3p33_pool33_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0088 : BasePool := (.leaf ⟨((-4895, 106, -5542), (-4730,
    3775, 4250), (2890, 6358, -2431)), 2, 5, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0089 : BasePool := (.leaf ⟨((-4159, 238, 6110), (5650,
    2975,
    3730), (-2338, 6766, -1855)), 3, 1, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0090 : BasePool := (.node gPool3p33_pool33_part_0088
    gPool3p33_pool33_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0091 : BasePool := (.node gPool3p33_pool33_part_0087
    gPool3p33_pool33_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0092 : BasePool := (.node gPool3p33_pool33_part_0084
    gPool3p33_pool33_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0093 : BasePool := (.node gPool3p33_pool33_part_0077
    gPool3p33_pool33_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0094 : BasePool := (.leaf ⟨((2095, 4390, 5570), (3890,
    4145,
    -4730), (-5930, 4270, -1135)),
    2, 0, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0095 : BasePool := (.leaf ⟨((-4145, -1450, 5950), (-6050,
    -145, -4250), (950, -7250, -1105)), 3,
    0, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0096 : BasePool := (.node gPool3p33_pool33_part_0094
    gPool3p33_pool33_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0097 : BasePool := (.leaf ⟨((7295, 70, -1210), (670,
    -6385,
    3670), (-1010, -3730, -6305)), 3,
    0, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0098 : BasePool := (.leaf ⟨((7327, -614, -790), (-986,
    -5423, -4930), (-170, 4990, -5455)), 2, 1, 18,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0099 : BasePool := (.node gPool3p33_pool33_part_0097
    gPool3p33_pool33_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0100 : BasePool := (.node gPool3p33_pool33_part_0096
    gPool3p33_pool33_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0101 : BasePool := (.leaf ⟨((-3745, -2062, 6034), (-4990,
    -3409, -4262), (3970, -6230, 335)),
    2, 5, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0102 : BasePool := (.leaf ⟨((5185, -5066, -1462), (4570,
    3295, 4790), (-2630, -4262, 5441)), 2, 6,
    12, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0103 : BasePool := (.node gPool3p33_pool33_part_0101
    gPool3p33_pool33_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0104 : BasePool := (.leaf ⟨((2785, 5930, 3430), (5146,
    -4255, 3178), (4522, 1190, -5729)), 3, 2,
    12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0105 : BasePool := (.leaf ⟨((4495, 2030, -5510), (5510,
    -3857, 3074), (-2030, -5974, -3857)), 3, 5, 12,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0106 : BasePool := (.node gPool3p33_pool33_part_0104
    gPool3p33_pool33_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0107 : BasePool := (.node gPool3p33_pool33_part_0103
    gPool3p33_pool33_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0108 : BasePool := (.node gPool3p33_pool33_part_0100
    gPool3p33_pool33_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0109 : BasePool := (.leaf ⟨((-3905, -1610, -6070),
    (-4510,
    -4255, 4030), (-4370,
    5830, 1265)), 2, 0, 11, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0110 : BasePool := (.leaf ⟨((5455, 170, 4990), (3470,
    5185,
    -3970), (-3590, 5270,
    3745)), 3, 0, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0111 : BasePool := (.node gPool3p33_pool33_part_0109
    gPool3p33_pool33_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0112 : BasePool := (.leaf ⟨((6385, 1370, -3470), (2030,
    4495, 5510), (3130, -5710,
    3505)), 3, 0, 11, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0113 : BasePool := (.leaf ⟨((1899, -2400, 6732), (4080,
    -5355, -3060), (5868, 4500, -51)),
    0, 2, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0114 : BasePool := (.node gPool3p33_pool33_part_0112
    gPool3p33_pool33_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0115 : BasePool := (.node gPool3p33_pool33_part_0111
    gPool3p33_pool33_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0116 : BasePool := (.leaf ⟨((2205, -192, -7056), (-6720,
    2205, -2160), (2160, 7056,
    483)), 0, 5, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0117 : BasePool := (.leaf ⟨((-5455, 2858, -4094), (3590,
    -1969, -6158), (-3470, -6530,
    65)), 2, 6, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0118 : BasePool := (.node gPool3p33_pool33_part_0116
    gPool3p33_pool33_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0119 : BasePool := (.leaf ⟨((5665, 4370, 1870), (-3214,
    5665, -3502), (-3502, 1870,
    6239)), 3, 2, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0120 : BasePool := (.leaf ⟨((-545, -6970, 2410), (4454,
    1615, 5678), (-5878, 1870, 4079)),
    3, 3, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0121 : BasePool := (.node gPool3p33_pool33_part_0119
    gPool3p33_pool33_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0122 : BasePool := (.node gPool3p33_pool33_part_0118
    gPool3p33_pool33_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0123 : BasePool := (.node gPool3p33_pool33_part_0115
    gPool3p33_pool33_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0124 : BasePool := (.node gPool3p33_pool33_part_0108
    gPool3p33_pool33_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0125 : BasePool := (.node gPool3p33_pool33_part_0093
    gPool3p33_pool33_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0126 : BasePool := (.node gPool3p33_pool33_part_0062
    gPool3p33_pool33_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0127 : BasePool := (.leaf ⟨((-6305, -3670, 1210),
    (-1430, 4367, 5794), (-3590, 4706, -4433)), 3, 6, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0128 : BasePool := (.leaf ⟨((145, -7250, -1450),
    (3190, -1247, 6554), (-6670, -754, 3103)), 2, 5, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0129 : BasePool := (.node gPool3p33_pool33_part_0127
    gPool3p33_pool33_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0130 : BasePool := (.leaf ⟨((2305, 6670, 2210),
    (-6970, 2465, -170), (-890, -2030, 7055)), 2, 0, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0131 : BasePool := (.leaf ⟨((-3425, 3950, 5230), (230,
    -5825, 4550), (6550, 2270, 2575)), 3, 0, 6, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0132 : BasePool := (.node gPool3p33_pool33_part_0130
    gPool3p33_pool33_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0133 : BasePool := (.node gPool3p33_pool33_part_0129
    gPool3p33_pool33_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0134 : BasePool := (.leaf ⟨((-6147, -504,
    -4080), (-3960, -1245, 6120), (-1104, 7272, 765)), 0, 4, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0135 : BasePool := (.leaf ⟨((405, 7308, 1056),
    (-7380, 435, -180), (-240, -1044, 7317)), 0, 6, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0136 : BasePool := (.node gPool3p33_pool33_part_0134
    gPool3p33_pool33_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0137 : BasePool := (.leaf ⟨((5455, 4990, 170),
    (-3590, 3745, 5270), (3470, -3970, 5185)), 2, 0, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0138 : BasePool := (.leaf ⟨((-2975, 5270, -4250), (5650,
    -625, -4730), (-3730, -5150, -3775)), 3, 0, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0139 : BasePool := (.node gPool3p33_pool33_part_0137
    gPool3p33_pool33_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0140 : BasePool := (.node gPool3p33_pool33_part_0136
    gPool3p33_pool33_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0141 : BasePool := (.node gPool3p33_pool33_part_0133
    gPool3p33_pool33_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0142 : BasePool := (.leaf ⟨((-819,
    7308, 780), (5292, 1131, -5040), (-5100, 0, -5355)), 0, 1, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0143 : BasePool := (.leaf ⟨((7293, 576, -1080),
    (0, -6525, -3480), (-1224, 3432, -6435)), 0, 4, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0144 : BasePool := (.node gPool3p33_pool33_part_0142
    gPool3p33_pool33_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0145 : BasePool := (.leaf ⟨((-765, 408, 7344),
    (3480, 6525, 0), (-6480, 3456, -867)), 0, 5, 4, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0146 : BasePool := (.leaf ⟨((-2465, 3430, -6070), (6902,
    2111, -1610), (986, -6202, -3905)), 2, 1, 17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0147 : BasePool := (.node gPool3p33_pool33_part_0145
    gPool3p33_pool33_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0148 : BasePool := (.node gPool3p33_pool33_part_0144
    gPool3p33_pool33_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0149 : BasePool := (.leaf ⟨((2305, 5770,
    4010), (2806, -4625, 5042), (6442, -50, -3631)), 2, 3, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0150 : BasePool := (.leaf ⟨((-2255, 6970, 1010),
    (4310, 527, 5986), (5570, 2414, -4223)), 2, 5, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0151 : BasePool := (.node gPool3p33_pool33_part_0149
    gPool3p33_pool33_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0152 : BasePool := (.leaf ⟨((1135, 7126, -1618),
    (-5930, 1855, 4010), (4270, 682, 5999)), 2, 6, 6, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0153 : BasePool := (.leaf ⟨((145, -6998, -2386), (5510,
    -1489, 4702), (-4930, -1870, 5185)), 2, 6, 6, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0154 : BasePool := (.node gPool3p33_pool33_part_0152
    gPool3p33_pool33_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0155 : BasePool := (.node gPool3p33_pool33_part_0151
    gPool3p33_pool33_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0156 : BasePool := (.node gPool3p33_pool33_part_0148
    gPool3p33_pool33_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0157 : BasePool := (.node gPool3p33_pool33_part_0141
    gPool3p33_pool33_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0158 : BasePool := (.leaf ⟨((2575, -1454, -6778), (-2270,
    6655, -2290), (6550, 2878, 1871)), 2, 6, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0159 : BasePool := (.leaf ⟨((-3551, -5518, -3410),
    (-3410,
    4895, -4370), (5518, -526, -4895)), 3, 1, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0160 : BasePool := (.node gPool3p33_pool33_part_0158
    gPool3p33_pool33_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0161 : BasePool := (.leaf ⟨((-6463, 3466, 950), (2666,
    3313,
    6050), (2410, 5630, -4145)), 3, 1, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0162 : BasePool := (.leaf ⟨((-5215, 4570, 2570), (-3962,
    -5809, 2290), (3434, 238, 6545)), 3, 4, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0163 : BasePool := (.node gPool3p33_pool33_part_0161
    gPool3p33_pool33_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0164 : BasePool := (.node gPool3p33_pool33_part_0160
    gPool3p33_pool33_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0165 : BasePool := (.leaf ⟨((-4655, -5746, 22), (-1330,
    1105, 7190), (-5590, 4522, -1729)), 3, 5, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0166 : BasePool := (.leaf ⟨((-895, 7282, 926), (-7310,
    -799,
    -782), (-670, -1010, 7295)), 3, 5, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0167 : BasePool := (.node gPool3p33_pool33_part_0165
    gPool3p33_pool33_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0168 : BasePool := (.leaf ⟨((2465, 5626, 4118), (-6970,
    2095, 1310), (-170, -4318, 6001)), 3, 5, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0169 : BasePool := (.leaf ⟨((1105,
    4250, 5950), (3290, -5663, 3434), (6530, 2134, -2737)), 3, 6, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0170 : BasePool := (.node gPool3p33_pool33_part_0168
    gPool3p33_pool33_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0171 : BasePool := (.node gPool3p33_pool33_part_0167
    gPool3p33_pool33_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0172 : BasePool := (.node gPool3p33_pool33_part_0164
    gPool3p33_pool33_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0173 : BasePool := (.leaf ⟨((5423, -986, -4930), (4250,
    -2975, 5270), (-2686, -6698, -1615)), 3, 1, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0174 : BasePool := (.leaf ⟨((6385, -3730, 70), (-3670,
    -6305, -1210), (670, 1010, -7295)), 3, 0, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0175 : BasePool := (.node gPool3p33_pool33_part_0173
    gPool3p33_pool33_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0176 : BasePool := (.leaf ⟨((-1105, 3290, -6530), (2210,
    -6145, -3470), (-6970, -2470, -65)), 2, 0, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0177 : BasePool := (.leaf ⟨((625, -1126, 7282), (4730,
    5665,
    470), (-5650, 4618, 1199)), 3, 5, 12, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0178 : BasePool := (.node gPool3p33_pool33_part_0176
    gPool3p33_pool33_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0179 : BasePool := (.node gPool3p33_pool33_part_0175
    gPool3p33_pool33_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0180 : BasePool := (.leaf ⟨((-2465, -6554, 2378), (4930,
    145, 5510), (-4930, 3422, 4321)), 2, 5, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0181 : BasePool := (.leaf ⟨((7135, 530, 1870), (230,
    -7295,
    1190), (1930, -1090, -7055)), 3, 0, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0182 : BasePool := (.node gPool3p33_pool33_part_0180
    gPool3p33_pool33_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0183 : BasePool := (.leaf ⟨((-5983, -4306, -590), (3694,
    -5567, 3170), (-2290, 2270, 6655)), 2, 4, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0184 : BasePool := (.leaf ⟨((3409, -70, 6562), (3338,
    6385,
    -1666), (-5650, 3730, 2975)), 3, 2, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0185 : BasePool := (.node gPool3p33_pool33_part_0183
    gPool3p33_pool33_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0186 : BasePool := (.node gPool3p33_pool33_part_0182
    gPool3p33_pool33_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0187 : BasePool := (.node gPool3p33_pool33_part_0179
    gPool3p33_pool33_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0188 : BasePool := (.node gPool3p33_pool33_part_0172
    gPool3p33_pool33_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0189 : BasePool := (.node gPool3p33_pool33_part_0157
    gPool3p33_pool33_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0190 : BasePool := (.leaf ⟨((7313, -134, -1090), (1034,
    3313, 6530), (370, -6610,
    3295)), 3, 4, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0191 : BasePool := (.leaf ⟨((3295, -3046, 5878), (3670,
    6305, 1210), (-5510, 2378, 4321)),
    3, 6, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0192 : BasePool := (.node gPool3p33_pool33_part_0190
    gPool3p33_pool33_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0193 : BasePool := (.leaf ⟨((-3247, -4046, -5270),
    (-4930,
    -2465, 4930), (-4454, 5678,
    -1615)), 4, 1, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0194 : BasePool := (.leaf ⟨((-65, 3470, 6530), (2470,
    -6145,
    3290), (6970, 2210, -1105)),
    4, 0, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0195 : BasePool := (.node gPool3p33_pool33_part_0193
    gPool3p33_pool33_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0196 : BasePool := (.node gPool3p33_pool33_part_0192
    gPool3p33_pool33_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0197 : BasePool := (.leaf ⟨((3285, -5220, 4080), (-4356,
    -5133, -3060), (4992,
    -1044, -5355)), 0, 1, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0198 : BasePool := (.leaf ⟨((1485, 6180, 3780), (7044,
    -2133, 720), (1692, 3456,
    -6315)), 0, 1, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0199 : BasePool := (.node gPool3p33_pool33_part_0197
    gPool3p33_pool33_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0200 : BasePool := (.leaf ⟨((-5643, 3480, -3276), (4776,
    3915, -4068), (-180,
    -5220, -5235)), 0, 3, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0201 : BasePool := (.leaf ⟨((5643, -4620, 1224), (2676,
    1485, -6732), (3960, 5580,
    2805)), 0, 2, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0202 : BasePool := (.node gPool3p33_pool33_part_0200
    gPool3p33_pool33_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0203 : BasePool := (.node gPool3p33_pool33_part_0199
    gPool3p33_pool33_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0204 : BasePool := (.node gPool3p33_pool33_part_0196
    gPool3p33_pool33_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0205 : BasePool := (.leaf ⟨((1395, -1860, 7020), (-5916,
    -4437, 0),
    (4212, -5616, -2325)), 0, 4, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0206 : BasePool := (.leaf ⟨((-1073, -5714, -4570),
    (-4814,
    -2927, 4790),
    (-5510, 3670, -3295)), 2, 1, 12, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0207 : BasePool := (.node gPool3p33_pool33_part_0205
    gPool3p33_pool33_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0208 : BasePool := (.leaf ⟨((2591, 6110, 3262), (6238,
    -545,
    -3934), (-3010, 4130, -5345)), 2, 3, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0209 : BasePool := (.leaf ⟨((4913, 5510, -434), (5270,
    -4495,
    2590), (1666, -2030, -6913)), 2, 3, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0210 : BasePool := (.node gPool3p33_pool33_part_0208
    gPool3p33_pool33_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0211 : BasePool := (.node gPool3p33_pool33_part_0207
    gPool3p33_pool33_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0212 : BasePool := (.leaf ⟨((4367, -1430, -5794),
    (-3670, -6305, -1210), (-4706, 3590, -4433)), 3, 2, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0213 : BasePool := (.leaf ⟨((-5615, -1822, -4454),
    (4030, -5521, -2822), (-2630, -4570, 5185)), 3, 6, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0214 : BasePool := (.node gPool3p33_pool33_part_0212
    gPool3p33_pool33_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0215 : BasePool := (.leaf ⟨((-1247, 7250,
    -754), (-2210, -1105, -6970), (-6946, -950, 2353)), 4, 3, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0216 : BasePool := (.leaf ⟨((-7105, -1450,
    1450), (1450, 145, 7250), (-1450, 7250, 145)), 2, 0, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0217 : BasePool := (.node gPool3p33_pool33_part_0215
    gPool3p33_pool33_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0218 : BasePool := (.node gPool3p33_pool33_part_0214
    gPool3p33_pool33_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0219 : BasePool := (.node gPool3p33_pool33_part_0211
    gPool3p33_pool33_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0220 : BasePool := (.node gPool3p33_pool33_part_0204
    gPool3p33_pool33_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0221 : BasePool := (.leaf ⟨((-5235, 5220, -180), (-4068,
    -3915, 4776), (3276, 3480, 5643)), 0, 2, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0222 : BasePool := (.leaf ⟨((1105, 7198, 1286), (-2210,
    -911, 6998), (6970, -1430, 2015)), 2, 6, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0223 : BasePool := (.node gPool3p33_pool33_part_0221
    gPool3p33_pool33_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0224 : BasePool := (.leaf ⟨((5133, 1044, -5220), (-3060,
    -5355, -4080), (-4356, 4992, -3285)), 0, 1, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0225 : BasePool := (.leaf ⟨((-6645, 1080, -3060), (2088,
    -3915, -5916), (-2484, -6180, 3213)), 0, 2, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0226 : BasePool := (.node gPool3p33_pool33_part_0224
    gPool3p33_pool33_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0227 : BasePool := (.node gPool3p33_pool33_part_0223
    gPool3p33_pool33_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0228 : BasePool := (.leaf ⟨((-3745, 290, 6370), (5902,
    -2639, 3590), (2414, 6902, 1105)), 2, 1, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0229 : BasePool := (.leaf ⟨((2975, 1666, 6562), (5950,
    -4063, -1666), (3230, 5950, -2975)), 4, 6, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0230 : BasePool := (.node gPool3p33_pool33_part_0228
    gPool3p33_pool33_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0231 : BasePool := (.leaf ⟨((-4369, 2210, 5542), (-5950,
    -1105, -4250), (-442, -6970, 2431)), 2, 3, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0232 : BasePool := (.leaf ⟨((4495, -3190, 4930), (-2590,
    4495, 5270), (-5270, -4930, 1615)), 3, 0, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0233 : BasePool := (.node gPool3p33_pool33_part_0231
    gPool3p33_pool33_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0234 : BasePool := (.node gPool3p33_pool33_part_0230
    gPool3p33_pool33_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0235 : BasePool := (.node gPool3p33_pool33_part_0227
    gPool3p33_pool33_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0236 : BasePool := (.leaf ⟨((-6545, 290, 3430), (1190,
    7105,
    1670), (-3230, 2030, -6335)),
    3, 0, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0237 : BasePool := (.leaf ⟨((-5185, -1094, -5158), (-170,
    7265, -1370), (5270, -842, -5119)), 3, 6,
    18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0238 : BasePool := (.node gPool3p33_pool33_part_0236
    gPool3p33_pool33_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0239 : BasePool := (.leaf ⟨((-1745, -6770, 2410), (-4730,
    -785, -5630), (5410, -2870, -4145)),
    1, 0, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0240 : BasePool := (.leaf ⟨((5185, -5066, 1462), (-5270,
    -4913, 1666), (-170, -2210, -7055)), 1, 5,
    0, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0241 : BasePool := (.node gPool3p33_pool33_part_0239
    gPool3p33_pool33_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0242 : BasePool := (.node gPool3p33_pool33_part_0238
    gPool3p33_pool33_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0243 : BasePool := (.leaf ⟨((145, -5510, 4930), (2290,
    -4655, -5270), (7030, 1630,
    1615)), 1, 0, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0244 : BasePool := (.leaf ⟨((2095, -5570, 4390), (5930,
    -1135, -4270), (3890, 4730, 4145)),
    1, 0, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0245 : BasePool := (.node gPool3p33_pool33_part_0243
    gPool3p33_pool33_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0246 : BasePool := (.leaf ⟨((-7105, 290, 2030), (-1610,
    3745, -6170), (-1270, -6370,
    -3535)), 1, 0, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0247 : BasePool := (.leaf ⟨((4945, 4690, -2870), (5110,
    -5345, 70), (-2030, -2030,
    -6815)), 1, 0, 12, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0248 : BasePool := (.node gPool3p33_pool33_part_0246
    gPool3p33_pool33_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0249 : BasePool := (.node gPool3p33_pool33_part_0245
    gPool3p33_pool33_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0250 : BasePool := (.node gPool3p33_pool33_part_0242
    gPool3p33_pool33_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0251 : BasePool := (.node gPool3p33_pool33_part_0235
    gPool3p33_pool33_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0252 : BasePool := (.node gPool3p33_pool33_part_0220
    gPool3p33_pool33_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0253 : BasePool := (.node gPool3p33_pool33_part_0189
    gPool3p33_pool33_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0254 : BasePool := (.node gPool3p33_pool33_part_0126
    gPool3p33_pool33_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0255 : BasePool := (.leaf ⟨((2095, 6670, 2410), (170,
    2465,
    -6970), (-7090, 2030, 545)), 1, 0, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0256 : BasePool := (.leaf ⟨((1855,
    -6110, -3730), (4010, -2305, 5770), (-5930, -3470, 2735)), 2, 0, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0257 : BasePool := (.node gPool3p33_pool33_part_0255
    gPool3p33_pool33_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0258 : BasePool := (.leaf ⟨((-867, -6480, 3456), (-7344,
    765, -408), (0, -3480, -6525)), 0, 3, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0259 : BasePool := (.leaf ⟨((1899,
    -6732, -2400), (-5868, -51, -4500), (4080, 3060, -5355)), 0, 4, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0260 : BasePool := (.node gPool3p33_pool33_part_0258
    gPool3p33_pool33_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0261 : BasePool := (.node gPool3p33_pool33_part_0257
    gPool3p33_pool33_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0262 : BasePool := (.leaf ⟨((4275, 516, -6012), (-5700,
    2763, -3816), (1980, 6840, 1995)), 0, 5, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0263 : BasePool := (.leaf ⟨((2305,
    -4010, -5770), (6110, -1855, 3730), (-3470, -5930, 2735)), 2, 0, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0264 : BasePool := (.node gPool3p33_pool33_part_0262
    gPool3p33_pool33_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0265 : BasePool := (.leaf ⟨((6525, 3480, 0), (408, -765,
    7344), (3456, -6480, -867)), 0, 2, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0266 : BasePool := (.leaf ⟨((-693,
    7260, -1224), (-2724, -1395, -6732), (-6840, -180, 2805)), 0, 2, 1, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0267 : BasePool := (.node gPool3p33_pool33_part_0265
    gPool3p33_pool33_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0268 : BasePool := (.node gPool3p33_pool33_part_0264
    gPool3p33_pool33_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0269 : BasePool := (.node gPool3p33_pool33_part_0261
    gPool3p33_pool33_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0270 : BasePool := (.leaf ⟨((-3915, -2088, 5916), (-1080,
    -6645, -3060), (6180, -2484, 3213)), 0, 5, 1,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0271 : BasePool := (.leaf ⟨((4705, 3190, -4730), (1738,
    -6641, -2750), (-5434, 638, -4975)), 1, 1, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0272 : BasePool := (.node gPool3p33_pool33_part_0270
    gPool3p33_pool33_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0273 : BasePool := (.leaf ⟨((5263, 1150, -5066), (-3470,
    6145, -2210), (3866, 3950, 4913)), 1, 2, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0274 : BasePool := (.leaf ⟨((-7057, -2050, -826), (2030,
    -7105, 290), (-874, 50, 7343)), 1, 2, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0275 : BasePool := (.node gPool3p33_pool33_part_0273
    gPool3p33_pool33_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0276 : BasePool := (.node gPool3p33_pool33_part_0272
    gPool3p33_pool33_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0277 : BasePool := (.leaf ⟨((5311, 670, -5102), (3298,
    5185,
    4114), (3950, -5230, 3425)), 1, 2, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0278 : BasePool := (.leaf ⟨((2641, 4930, -4838), (6862,
    -2465, 1234), (-790, -4930, -5455)), 1, 3, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0279 : BasePool := (.node gPool3p33_pool33_part_0277
    gPool3p33_pool33_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0280 : BasePool := (.leaf ⟨((-7135, -1870, 530), (974,
    -5185, -5182), (1682, -4930, 5249)), 1, 3, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0281 : BasePool := (.leaf ⟨((-5185, -4930, -1870),
    (-2386,
    -145, 6998), (-4702, 5510, -1489)), 1, 3, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0282 : BasePool := (.node gPool3p33_pool33_part_0280
    gPool3p33_pool33_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0283 : BasePool := (.node gPool3p33_pool33_part_0279
    gPool3p33_pool33_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0284 : BasePool := (.node gPool3p33_pool33_part_0276
    gPool3p33_pool33_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0285 : BasePool := (.node gPool3p33_pool33_part_0269
    gPool3p33_pool33_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0286 : BasePool := (.leaf ⟨((1105, 5230, 5110), (5746,
    2575,
    -3878), (-4522, 4550, -3679)),
    1, 3, 18, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0287 : BasePool := (.leaf ⟨((-6815, -2030, -2030), (2338,
    -6959, -890), (-1666, -1462, 7055)), 1,
    4, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0288 : BasePool := (.node gPool3p33_pool33_part_0286
    gPool3p33_pool33_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0289 : BasePool := (.leaf ⟨((-3425, -3950, 5230), (-5102,
    5311, 670), (-4114, -3298, -5185)),
    1, 4, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0290 : BasePool := (.leaf ⟨((-3745, 4922, -4054), (-1610,
    -5279, -4922), (-6170, -1610, 3745)), 1,
    5, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0291 : BasePool := (.node gPool3p33_pool33_part_0289
    gPool3p33_pool33_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0292 : BasePool := (.node gPool3p33_pool33_part_0288
    gPool3p33_pool33_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0293 : BasePool := (.leaf ⟨((-5665, -1126, -4618), (4730,
    -625, -5650), (470, -7282,
    1199)), 1, 5, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0294 : BasePool := (.leaf ⟨((4145, -5410, 2870), (5950,
    2737, -3434), (1450, 4234, 5887)),
    1, 5, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0295 : BasePool := (.node gPool3p33_pool33_part_0293
    gPool3p33_pool33_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0296 : BasePool := (.leaf ⟨((-6463, 2666, 2410), (3466,
    3313, 5630), (950, 6050, -4145)),
    2, 1, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0297 : BasePool := (.leaf ⟨((799, 6082, 4130), (-5950,
    2975,
    -3230), (-4318, -2974, 5215)), 2, 1,
    17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0298 : BasePool := (.node gPool3p33_pool33_part_0296
    gPool3p33_pool33_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0299 : BasePool := (.node gPool3p33_pool33_part_0295
    gPool3p33_pool33_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0300 : BasePool := (.node gPool3p33_pool33_part_0292
    gPool3p33_pool33_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0301 : BasePool := (.leaf ⟨((6545, 3230, -1190), (-1406,
    175, -7258), (-3142,
    6650, 769)), 2, 2, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0302 : BasePool := (.leaf ⟨((-3695, -6230, 1490), (6154,
    -2975, 2822), (-1778, 2650,
    6671)), 2, 2, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0303 : BasePool := (.node gPool3p33_pool33_part_0301
    gPool3p33_pool33_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0304 : BasePool := (.leaf ⟨((1841, 2870, 6562), (-7162,
    785,
    1666), (-50, -6770,
    2975)), 2, 3, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0305 : BasePool := (.leaf ⟨((2465, -4930, 4930), (6914,
    1055, -2402), (898, 5410, 4961)),
    2, 3, 9, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0306 : BasePool := (.node gPool3p33_pool33_part_0304
    gPool3p33_pool33_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0307 : BasePool := (.node gPool3p33_pool33_part_0303
    gPool3p33_pool33_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0308 : BasePool := (.leaf ⟨((-4607, -3950, 4226), (4930,
    145, 5510), (-3026, 6250,
    2543)), 2, 3, 18, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0309 : BasePool := (.leaf ⟨((7343, 874, 50), (-826, 7057,
    -2050), (-290, 2030, 7105)), 3,
    1, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0310 : BasePool := (.node gPool3p33_pool33_part_0308
    gPool3p33_pool33_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0311 : BasePool := (.leaf ⟨((-5425, -3230, -3850),
    (-1826,
    6545, -2918), (4682, -1190,
    -5599)), 3, 2, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0312 : BasePool := (.leaf ⟨((-1297, -3890, -6154),
    (-7090,
    2095, 170), (1654, 5930,
    -4097)), 3, 3, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0313 : BasePool := (.node gPool3p33_pool33_part_0311
    gPool3p33_pool33_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0314 : BasePool := (.node gPool3p33_pool33_part_0310
    gPool3p33_pool33_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0315 : BasePool := (.node gPool3p33_pool33_part_0307
    gPool3p33_pool33_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0316 : BasePool := (.node gPool3p33_pool33_part_0300
    gPool3p33_pool33_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0317 : BasePool := (.node gPool3p33_pool33_part_0285
    gPool3p33_pool33_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0318 : BasePool := (.leaf ⟨((7105, 1670, -1190),
    (-986, 6545, 3298), (1798, -3010, 6511)), 3, 3, 1, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0319 : BasePool := (.leaf ⟨((-5423, -4930, -986), (-370,
    -1055, 7310), (-5014, 5410, 527)), 3, 3, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0320 : BasePool := (.node gPool3p33_pool33_part_0318
    gPool3p33_pool33_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0321 : BasePool := (.leaf ⟨((5809, 1538, -4310), (-590,
    -6655, -3170), (-4538, 2834, -5105)), 3, 4, 5, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0322 : BasePool := (.leaf ⟨((1105, 6970, 2210), (-4522,
    -1105, 5746), (5746, -2210, 4097)), 2, 3, 0, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0323 : BasePool := (.node gPool3p33_pool33_part_0321
    gPool3p33_pool33_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0324 : BasePool := (.node gPool3p33_pool33_part_0320
    gPool3p33_pool33_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0325 : BasePool := (.leaf ⟨((2975, -6230,
    -2650), (5950, 1025, 4270), (-3230, -3850, 5425)), 3, 0, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0326 : BasePool := (.leaf ⟨((2205, -6720,
    -2160), (-5760, -405, -4620), (4080, 3060, -5355)), 0, 0, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0327 : BasePool := (.node gPool3p33_pool33_part_0325
    gPool3p33_pool33_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0328 : BasePool := (.leaf ⟨((7265,
    -1370, 170), (370, 1055, -7310), (1330, 7190, 1105)), 3, 0, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0329 : BasePool := (.leaf ⟨((5619, 1692,
    4500), (3708, -5931, -2400), (3060, 4080, -5355)), 0, 1, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0330 : BasePool := (.node gPool3p33_pool33_part_0328
    gPool3p33_pool33_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0331 : BasePool := (.node gPool3p33_pool33_part_0327
    gPool3p33_pool33_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0332 : BasePool := (.node gPool3p33_pool33_part_0324
    gPool3p33_pool33_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0333 : BasePool := (.leaf ⟨((-5455, 3890, 3130), (3470,
    6287, -1766), (-3590, 166, -6463)), 2, 6, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0334 : BasePool := (.leaf ⟨((-6145, -3470, 2210), (4114,
    -5185, 3298), (2, 3970, 6239)), 3, 3, 1, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0335 : BasePool := (.node gPool3p33_pool33_part_0333
    gPool3p33_pool33_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0336 : BasePool := (.leaf ⟨((-6161, 4030, 698), (-2,
    -1265,
    7286), (4090, 6070, 1055)), 2, 3, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0337 : BasePool := (.leaf ⟨((-5105,
    -1450, -5150), (-4250, 5423, 2686), (3250, 4814, -4577)), 3, 6, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0338 : BasePool := (.node gPool3p33_pool33_part_0336
    gPool3p33_pool33_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0339 : BasePool := (.node gPool3p33_pool33_part_0335
    gPool3p33_pool33_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0340 : BasePool := (.leaf ⟨((1615, -7106, -1258), (1870,
    -833, 7106), (-6970, -1870, 1615)), 2, 5, 0, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0341 : BasePool := (.leaf ⟨((6165, 4020, -720), (3156,
    -5517, -3780), (-2592, 2844, -6315)), 0, 1, 9, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0342 : BasePool := (.node gPool3p33_pool33_part_0340
    gPool3p33_pool33_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0343 : BasePool := (.leaf ⟨((2547, 6804, -1380), (2700,
    -2325, -6480), (-6396, 1728, -3285)), 0, 4, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0344 : BasePool := (.leaf ⟨((385, -7370, 470), (-1466,
    385,
    7238), (-7238, -470, -1441)), 2, 3, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0345 : BasePool := (.node gPool3p33_pool33_part_0343
    gPool3p33_pool33_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0346 : BasePool := (.node gPool3p33_pool33_part_0342
    gPool3p33_pool33_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0347 : BasePool := (.node gPool3p33_pool33_part_0339
    gPool3p33_pool33_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0348 : BasePool := (.node gPool3p33_pool33_part_0332
    gPool3p33_pool33_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0349 : BasePool := (.leaf ⟨((4879, -3230, -4522), (-3230,
    -6545, 1190), (-4522, 1190, -5729)), 2,
    3, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0350 : BasePool := (.leaf ⟨((2465, 2030, -6670), (-4930,
    -4495, -3190), (-4930, 5510, -145)), 1, 0, 18,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0351 : BasePool := (.node gPool3p33_pool33_part_0349
    gPool3p33_pool33_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0352 : BasePool := (.leaf ⟨((-2805, 3060, -6120), (-5364,
    3123, 4020), (4248, 5964, 1035)), 0, 1, 9,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0353 : BasePool := (.leaf ⟨((6767, 1406, 2630), (-2606,
    -383, 6910), (1450, -7250, 145)), 1, 1, 5, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0354 : BasePool := (.node gPool3p33_pool33_part_0352
    gPool3p33_pool33_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0355 : BasePool := (.node gPool3p33_pool33_part_0351
    gPool3p33_pool33_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0356 : BasePool := (.leaf ⟨((-5375, 2674, 4318), (-4270,
    1025, -5950), (-2750, -6818, 799)), 1, 6,
    4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0357 : BasePool := (.leaf ⟨((1825, 6770, 2350), (7166,
    -1745, -538), (62, 2410, -6991)), 3, 3, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0358 : BasePool := (.node gPool3p33_pool33_part_0356
    gPool3p33_pool33_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0359 : BasePool := (.leaf ⟨((4945, 2870, 4690), (5306,
    -4145, -3058), (1442, 5410, -4831)), 3, 3, 9, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0360 : BasePool := (.leaf ⟨((-5567, 2270, 4306), (3170,
    6655, 590), (-3694, 2290, -5983)), 3, 3, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0361 : BasePool := (.node gPool3p33_pool33_part_0359
    gPool3p33_pool33_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0362 : BasePool := (.node gPool3p33_pool33_part_0358
    gPool3p33_pool33_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0363 : BasePool := (.node gPool3p33_pool33_part_0355
    gPool3p33_pool33_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0364 : BasePool := (.leaf ⟨((-1615, 6862, 2234), (1870,
    2609, -6662), (-6970, -890, -2305)),
    3, 6, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0365 : BasePool := (.leaf ⟨((-3103, 6554, -1450), (-754,
    1247, 7250), (6670, 3190, 145)), 1, 4,
    13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0366 : BasePool := (.node gPool3p33_pool33_part_0364
    gPool3p33_pool33_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0367 : BasePool := (.leaf ⟨((5423, 4930, 986), (-1450,
    145,
    7250), (4814, -5510, 1073)), 3, 3, 7,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0368 : BasePool := (.leaf ⟨((3247, 4930, -4454), (-4046,
    -2465, -5678), (-5270, 4930, 1615)), 1, 2, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0369 : BasePool := (.node gPool3p33_pool33_part_0367
    gPool3p33_pool33_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0370 : BasePool := (.node gPool3p33_pool33_part_0366
    gPool3p33_pool33_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0371 : BasePool := (.leaf ⟨((6239, 1870, -3502), (-2210,
    7055, -170), (3298, 1190, 6511)), 3, 3, 0,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0372 : BasePool := (.leaf ⟨((-2465, 170, 6970), (-6902,
    -1105, -2414), (986, -7310, 527)), 3, 3, 0, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0373 : BasePool := (.node gPool3p33_pool33_part_0371
    gPool3p33_pool33_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0374 : BasePool := (.leaf ⟨((2325, -7020, 0), (7020,
    2325,
    0), (0, 0, 7395)), 0, 0, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0375 : BasePool := (.leaf ⟨((4369,
    5950, -442), (2210, -1105, 6970), (5542, -4250, -2431)), 2, 3, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0376 : BasePool := (.node gPool3p33_pool33_part_0374
    gPool3p33_pool33_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0377 : BasePool := (.node gPool3p33_pool33_part_0373
    gPool3p33_pool33_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0378 : BasePool := (.node gPool3p33_pool33_part_0370
    gPool3p33_pool33_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0379 : BasePool := (.node gPool3p33_pool33_part_0363
    gPool3p33_pool33_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0380 : BasePool := (.node gPool3p33_pool33_part_0348
    gPool3p33_pool33_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0381 : BasePool := (.node gPool3p33_pool33_part_0317
    gPool3p33_pool33_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0382 : BasePool := (.leaf ⟨((-7055, -1930, 1090), (-1870,
    7135, 530), (-1190, 230,
    -7295)), 3, 0, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0383 : BasePool := (.leaf ⟨((3745, 3590, -5270), (-4990,
    5455, 170), (3970, 3470, 5185)),
    3, 0, 4, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0384 : BasePool := (.node gPool3p33_pool33_part_0382
    gPool3p33_pool33_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0385 : BasePool := (.leaf ⟨((4495, 4930, -3190), (-2330,
    5185, 4730), (5390, -1870, 4705)),
    2, 0, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0386 : BasePool := (.leaf ⟨((-1745, -6770, -2410),
    (-4730,
    -785, 5630), (-5410, 2870, -4145)), 2,
    0, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0387 : BasePool := (.node gPool3p33_pool33_part_0385
    gPool3p33_pool33_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0388 : BasePool := (.node gPool3p33_pool33_part_0384
    gPool3p33_pool33_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0389 : BasePool := (.leaf ⟨((-145, 7370, -590), (-6670,
    -385, -3170), (-3190, 470,
    6655)), 2, 0, 14, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0390 : BasePool := (.leaf ⟨((-2975, 5650, -3730), (5270,
    -625, -5150), (-4250, -4730,
    -3775)), 2, 0, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0391 : BasePool := (.node gPool3p33_pool33_part_0389
    gPool3p33_pool33_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0392 : BasePool := (.leaf ⟨((-3695, -3430, 5410), (-4930,
    -2465, -4930), (4090,
    -6070, -1055)), 3, 0, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0393 : BasePool := (.leaf ⟨((-1105, 6970, 2210), (6530,
    -65,
    3470), (3290, 2470,
    -6145)), 3, 0, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0394 : BasePool := (.node gPool3p33_pool33_part_0392
    gPool3p33_pool33_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0395 : BasePool := (.node gPool3p33_pool33_part_0391
    gPool3p33_pool33_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0396 : BasePool := (.node gPool3p33_pool33_part_0388
    gPool3p33_pool33_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0397 : BasePool := (.leaf ⟨((-7295, -1190, -230), (1090,
    -7055,
    1930), (-530, 1870, 7135)), 1, 0, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0398 : BasePool := (.leaf ⟨((-145, 7250, -1450), (-4250,
    1105, 5950),
    (6050, 950, 4145)), 1, 0, 11, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0399 : BasePool := (.node gPool3p33_pool33_part_0397
    gPool3p33_pool33_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0400 : BasePool := (.leaf ⟨((-435, 5220, -5220), (4284,
    4437, 4080),
    (6012, -2784, -3285)), 0, 1, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0401 : BasePool := (.leaf ⟨((3213, -5916, 3060), (6180,
    3915, 1080), (-2484,
    2088, 6645)), 0, 1, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0402 : BasePool := (.node gPool3p33_pool33_part_0400
    gPool3p33_pool33_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0403 : BasePool := (.node gPool3p33_pool33_part_0399
    gPool3p33_pool33_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0404 : BasePool := (.leaf ⟨((-5835, -2520, -3780),
    (-4536,
    3573,
    4620), (252, 5964, -4365)), 0, 4, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0405 : BasePool := (.leaf ⟨((-3915, 5916, -2088), (6180,
    3213, -2484),
    (-1080, -3060, -6645)), 0, 6, 2, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0406 : BasePool := (.node gPool3p33_pool33_part_0404
    gPool3p33_pool33_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0407 : BasePool := (.leaf ⟨((335, 2270, -7030), (6230,
    3695,
    1490),
    (3970, -5990, -1745)), 1, 0, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0408 : BasePool := (.leaf ⟨((6305, 1010, -3730), (1210,
    -7295, 70), (-3670,
    -670, -6385)), 1, 0, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0409 : BasePool := (.node gPool3p33_pool33_part_0407
    gPool3p33_pool33_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0410 : BasePool := (.node gPool3p33_pool33_part_0406
    gPool3p33_pool33_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0411 : BasePool := (.node gPool3p33_pool33_part_0403
    gPool3p33_pool33_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0412 : BasePool := (.node gPool3p33_pool33_part_0396
    gPool3p33_pool33_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0413 : BasePool := (.leaf ⟨((2465, -6970, 170),
    (2030, 545, -7090), (6670, 2410, 2095)), 1, 0, 7, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0414 : BasePool := (.leaf ⟨((-2015, 6370, -3170), (-6970,
    -1105, 2210), (1430, 3590, 6305)), 1, 0, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0415 : BasePool := (.node gPool3p33_pool33_part_0413
    gPool3p33_pool33_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0416 : BasePool := (.leaf ⟨((-2465, 3130, -6230),
    (4930, 5455, 790), (4930, -3890, -3905)), 1, 0, 17, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0417 : BasePool := (.leaf ⟨((2781, 408, -6840), (5592,
    4131, 2520), (3960, -6120, 1245)), 0, 1, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0418 : BasePool := (.node gPool3p33_pool33_part_0416
    gPool3p33_pool33_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0419 : BasePool := (.node gPool3p33_pool33_part_0415
    gPool3p33_pool33_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0420 : BasePool := (.leaf ⟨((-7317, -1056, 180),
    (240, -405, 7380), (-1044, 7308, 435)), 0, 1, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0421 : BasePool := (.leaf ⟨((-4275, -4500, -4020),
    (-1836,
    -3723, 6120), (-5748, 4536, 1035)), 0, 1, 9, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0422 : BasePool := (.node gPool3p33_pool33_part_0420
    gPool3p33_pool33_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0423 : BasePool := (.leaf ⟨((405, 3540, -6480), (-4236,
    5427, 2700), (6048, 3564, 2325)), 0, 1, 9, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0424 : BasePool := (.leaf ⟨((2547, -6804, -1380), (-2700,
    -2325,
    6480), (-6396, -1728, -3285)), 0, 1, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0425 : BasePool := (.node gPool3p33_pool33_part_0423
    gPool3p33_pool33_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0426 : BasePool := (.node gPool3p33_pool33_part_0422
    gPool3p33_pool33_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0427 : BasePool := (.node gPool3p33_pool33_part_0419
    gPool3p33_pool33_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0428 : BasePool := (.leaf ⟨((-6477, -1836,
    3060), (3060, 405, 6720), (-1836, 7152, 405)), 0, 1, 18, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0429 : BasePool := (.leaf ⟨((-6315, -720, 3780),
    (-2592, 6165, -3156), (-2844, -4020, -5517)), 0, 2, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0430 : BasePool := (.node gPool3p33_pool33_part_0428
    gPool3p33_pool33_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0431 : BasePool := (.leaf ⟨((5133, 5220,
    1044), (-4356, 3285, 4992), (3060, -4080, 5355)), 0, 2, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0432 : BasePool := (.leaf ⟨((7293, 0, -1224),
    (576, -6525, 3432), (-1080, -3480, -6435)), 0, 3, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0433 : BasePool := (.node gPool3p33_pool33_part_0431
    gPool3p33_pool33_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0434 : BasePool := (.node gPool3p33_pool33_part_0430
    gPool3p33_pool33_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0435 : BasePool := (.leaf ⟨((765, 6480,
    3480), (-2448, -3075, 6264), (6936, -1800, 1827)), 0, 3, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0436 : BasePool := (.leaf ⟨((-6147, -504, 4080),
    (-3960, -1245, -6120), (1104, -7272, 765)), 0, 4, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0437 : BasePool := (.node gPool3p33_pool33_part_0435
    gPool3p33_pool33_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0438 : BasePool := (.leaf ⟨((387, 6984, -2400),
    (6840, -1245, -2520), (-2784, -2088, -6525)), 0, 4, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0439 : BasePool := (.leaf ⟨((1941, 4212, -5760),
    (-2988, -4941, -4620), (-6480, 3540, 405)), 0, 4, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0440 : BasePool := (.node gPool3p33_pool33_part_0438
    gPool3p33_pool33_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0441 : BasePool := (.node gPool3p33_pool33_part_0437
    gPool3p33_pool33_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0442 : BasePool := (.node gPool3p33_pool33_part_0434
    gPool3p33_pool33_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0443 : BasePool := (.node gPool3p33_pool33_part_0427
    gPool3p33_pool33_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0444 : BasePool := (.node gPool3p33_pool33_part_0412
    gPool3p33_pool33_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0445 : BasePool := (.leaf ⟨((5643, 4776, -180), (3480,
    -3915, 5220), (3276, -4068, -5235)), 0, 4, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0446 : BasePool := (.leaf ⟨((-1077, 7236, 1080), (3780,
    1485, -6180), (-6264, -348, -3915)), 0, 4, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0447 : BasePool := (.node gPool3p33_pool33_part_0445
    gPool3p33_pool33_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0448 : BasePool := (.leaf ⟨((-2205, 6672, -2304), (4080,
    -765, -6120), (-5760, -3096, -3453)), 0, 5, 8,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0449 : BasePool := (.leaf ⟨((2205, 6720, 2160), (6720,
    -2691, 1512), (2160, 1512, -6909)), 0, 5, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0450 : BasePool := (.node gPool3p33_pool33_part_0448
    gPool3p33_pool33_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0451 : BasePool := (.node gPool3p33_pool33_part_0447
    gPool3p33_pool33_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0452 : BasePool := (.leaf ⟨((-1485, -348, 7236), (6180,
    -3915, 1080), (3780, 6264, 1077)), 0, 5,
    15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0453 : BasePool := (.leaf ⟨((3285, 4992, 4356), (4080,
    -5355, 3060), (5220, 1044, -5133)), 0, 5, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0454 : BasePool := (.node gPool3p33_pool33_part_0452
    gPool3p33_pool33_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0455 : BasePool := (.leaf ⟨((-4725, -5592, -1044),
    (-3480,
    3915, -5220), (4500, -2844, -5133)), 0, 6, 11,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0456 : BasePool := (.leaf ⟨((3285, -6396, 1728), (-1380,
    -2547, -6804), (6480, 2700, -2325)), 0, 6, 14,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0457 : BasePool := (.node gPool3p33_pool33_part_0455
    gPool3p33_pool33_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0458 : BasePool := (.node gPool3p33_pool33_part_0454
    gPool3p33_pool33_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0459 : BasePool := (.node gPool3p33_pool33_part_0451
    gPool3p33_pool33_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0460 : BasePool := (.leaf ⟨((-2595, 6264, -2952), (6840,
    1827, -2136), (-1080,
    -3480, -6435)), 0, 6, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0461 : BasePool := (.leaf ⟨((145, 6910, -2630), (-5510,
    1855, 4570), (4930, 1870,
    5185)), 1, 0, 13, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0462 : BasePool := (.node gPool3p33_pool33_part_0460
    gPool3p33_pool33_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0463 : BasePool := (.leaf ⟨((5451, 4968, -540), (4968,
    -5301, 1380), (540, -1380,
    -7245)), 0, 1, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0464 : BasePool := (.leaf ⟨((3723, 4500, -4536), (-1836,
    -4275, -5748), (-6120, 4020,
    -1035)), 0, 2, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0465 : BasePool := (.node gPool3p33_pool33_part_0463
    gPool3p33_pool33_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0466 : BasePool := (.node gPool3p33_pool33_part_0462
    gPool3p33_pool33_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0467 : BasePool := (.leaf ⟨((-3915, -6180, -1080), (348,
    -1485, 7236),
    (-6264, 3780, 1077)), 0, 3, 5, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0468 : BasePool := (.leaf ⟨((3285, 1380, -6480), (132,
    -7245, -1476), (-6624,
    540, -3243)), 0, 3, 7, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0469 : BasePool := (.node gPool3p33_pool33_part_0467
    gPool3p33_pool33_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0470 : BasePool := (.leaf ⟨((-2205, -2160, 6720), (-7056,
    483, -2160), (192,
    -7056, -2205)), 0, 4, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0471 : BasePool := (.leaf ⟨((1485, -3780, 6180), (-7236,
    -1077, 1080), (348, -6264,
    -3915)), 0, 4, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0472 : BasePool := (.node gPool3p33_pool33_part_0470
    gPool3p33_pool33_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0473 : BasePool := (.node gPool3p33_pool33_part_0469
    gPool3p33_pool33_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0474 : BasePool := (.node gPool3p33_pool33_part_0466
    gPool3p33_pool33_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0475 : BasePool := (.node gPool3p33_pool33_part_0459
    gPool3p33_pool33_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0476 : BasePool := (.leaf ⟨((3213, 6516, 1380), (3060,
    -2805, 6120), (5916, -2088, -3915)), 0, 4, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0477 : BasePool := (.leaf ⟨((-5355, -4080, 3060), (2400,
    1899, 6732), (-4500, 5868, -51)), 0, 5, 4, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0478 : BasePool := (.node gPool3p33_pool33_part_0476
    gPool3p33_pool33_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0479 : BasePool := (.leaf ⟨((3285, 132, -6624), (-1380,
    7245, -540), (6480, 1476, 3243)), 0, 5, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0480 : BasePool := (.leaf ⟨((-2205, -2304, 6672), (5760,
    3453,
    3096), (-4080, 6120, 765)), 0, 6, 8, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0481 : BasePool := (.node gPool3p33_pool33_part_0479
    gPool3p33_pool33_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0482 : BasePool := (.node gPool3p33_pool33_part_0478
    gPool3p33_pool33_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0483 : BasePool := (.leaf ⟨((2205, -7056, -192),
    (-2160, -483, -7056), (6720, 2160, -2205)), 0, 6, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0484 : BasePool := (.leaf ⟨((5249, 1682, -4930), (530,
    -7135, -1870), (-5182, 974, -5185)), 1, 1, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0485 : BasePool := (.node gPool3p33_pool33_part_0483
    gPool3p33_pool33_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0486 : BasePool := (.leaf ⟨((-4847, -4046, 3850),
    (2254, 3247, 6250), (-5110, 5270, -895)), 1, 1, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0487 : BasePool := (.leaf ⟨((3887, 5066, -3730), (5434,
    -4913, -1010), (-3170, -2210, -6305)), 1, 1, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0488 : BasePool := (.node gPool3p33_pool33_part_0486
    gPool3p33_pool33_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0489 : BasePool := (.node gPool3p33_pool33_part_0485
    gPool3p33_pool33_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0490 : BasePool := (.node gPool3p33_pool33_part_0482
    gPool3p33_pool33_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0491 : BasePool := (.leaf ⟨((5665,
    1870, -4370), (3502, -6239, 1870), (-3214, -3502, -5665)), 1, 1, 3, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0492 : BasePool := (.leaf ⟨((3409,
    -3338, 5650), (-70, -6385, -3730), (6562, 1666, -2975)), 1, 1, 7, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0493 : BasePool := (.node gPool3p33_pool33_part_0491
    gPool3p33_pool33_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0494 : BasePool := (.leaf ⟨((6511,
    3298, -1190), (-3170, 4465, -4970), (-1498, 4886, 5345)), 1, 1, 8, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0495 : BasePool := (.leaf ⟨((-6001, 782,
    4250), (3730, -2735, 5770), (2182, 6826, 1825)), 1, 1, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0496 : BasePool := (.node gPool3p33_pool33_part_0494
    gPool3p33_pool33_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0497 : BasePool := (.node gPool3p33_pool33_part_0493
    gPool3p33_pool33_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0498 : BasePool := (.leaf ⟨((-2273,
    -6914, -1310), (-2414, -527, 6970), (-6610, 2570, -2095)), 1, 1, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0499 : BasePool := (.leaf ⟨((2017,
    -1094, 7030), (-6694, -2767, 1490), (2410, -6770, -1745)), 1, 1, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0500 : BasePool := (.node gPool3p33_pool33_part_0498
    gPool3p33_pool33_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0501 : BasePool := (.leaf ⟨((1615, 6970, 1870), (5962,
    -209,
    -4370), (-4066, 2462, -5665)), 1, 1, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0502 : BasePool := (.leaf ⟨((-3775, 5150, -3730), (-562,
    -4591, -5770), (-6334, -2662, 2735)), 1, 1, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0503 : BasePool := (.node gPool3p33_pool33_part_0501
    gPool3p33_pool33_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0504 : BasePool := (.node gPool3p33_pool33_part_0500
    gPool3p33_pool33_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0505 : BasePool := (.node gPool3p33_pool33_part_0497
    gPool3p33_pool33_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0506 : BasePool := (.node gPool3p33_pool33_part_0490
    gPool3p33_pool33_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0507 : BasePool := (.node gPool3p33_pool33_part_0475
    gPool3p33_pool33_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0508 : BasePool := (.node gPool3p33_pool33_part_0444
    gPool3p33_pool33_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0509 : BasePool := (.node gPool3p33_pool33_part_0381
    gPool3p33_pool33_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p33_pool33_part_0510 : BasePool := (.node gPool3p33_pool33_part_0254
    gPool3p33_pool33_part_0509)

/-- Generated certificate root. -/
noncomputable def pool33 : BasePool := gPool3p33_pool33_part_0510

theorem pool33_ok : poolValid 17 29 dirs17 dirs29 pool33 = true := by
  decide +kernel

end Sun273568.Quad.Geo3
