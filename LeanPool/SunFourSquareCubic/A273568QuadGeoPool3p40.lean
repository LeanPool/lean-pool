/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable3

/-! # Quad Geo Pool3p40 -/

@[expose] public section

namespace Sun273568.Quad.Geo3
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool40` for the quad geo pool3p40 case. -/
noncomputable abbrev gPool3p40_pool40Part0000 : BasePool := (.leaf ⟨((5133, 1044, -5220), (-4500,
    4725, -3480), (2844, 5592, 3915)), 0, 1, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0001 : BasePool := (.leaf ⟨((4275, -4500, -4020), (-5004,
    -5397,
    720), (-3372, 2304, -6165)), 0, 1, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0002 : BasePool := (.node gPool3p40_pool40Part0000
    gPool3p40_pool40Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0003 : BasePool := (.leaf ⟨((-4149, 1860, -5832), (-5700,
    1395, 4500), (2232, 7020, 651)), 0, 2, 9, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0004 : BasePool := (.leaf ⟨((1269, -6840, -2508), (-6840,
    -1995,
    1980), (-2508, 1980, -6669)), 0, 2, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0005 : BasePool := (.node gPool3p40_pool40Part0003
    gPool3p40_pool40Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0006 : BasePool := (.node gPool3p40_pool40Part0002
    gPool3p40_pool40Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0007 : BasePool := (.leaf ⟨((981, 5700, 4608),
    (-7260, 1395, -180), (-1008, -4500, 5781)), 0, 2, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0008 : BasePool := (.leaf ⟨((5355, -780, 5040),
    (-1428, -7245, 396), (4896, -1260, -5397)), 0, 2, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0009 : BasePool := (.node gPool3p40_pool40Part0007
    gPool3p40_pool40Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0010 : BasePool := (.leaf ⟨((2421, 3372,
    6120), (1428, -6579, 3060), (6840, 180, -2805)), 0, 4, 1, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0011 : BasePool := (.leaf ⟨((4149, -2232, 5700),
    (5832, -651, -4500), (1860, 7020, 1395)), 0, 4, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0012 : BasePool := (.node gPool3p40_pool40Part0010
    gPool3p40_pool40Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0013 : BasePool := (.node gPool3p40_pool40Part0009
    gPool3p40_pool40Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0014 : BasePool := (.node gPool3p40_pool40Part0006
    gPool3p40_pool40Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0015 : BasePool := (.leaf ⟨((4275,
    4500, 4020), (5004, -5397, 720), (3372, 2304, -6165)), 0, 4, 9, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0016 : BasePool := (.leaf ⟨((-4275, -1836,
    -5748), (4500, 3723, -4536), (4020, -6120, -1035)), 0, 5, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0017 : BasePool := (.node gPool3p40_pool40Part0015
    gPool3p40_pool40Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0018 : BasePool := (.leaf ⟨((1485, -684,
    -7212), (-5580, 4587, -1584), (4620, 5760, 405)), 0, 5, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0019 : BasePool := (.leaf ⟨((1245, -6840, 2520),
    (-3960, -2781, -5592), (6120, -408, -4131)), 0, 6, 15, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0020 : BasePool := (.node gPool3p40_pool40Part0018
    gPool3p40_pool40Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0021 : BasePool := (.node gPool3p40_pool40Part0017
    gPool3p40_pool40Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0022 : BasePool := (.leaf ⟨((5249,
    1682, -4930), (-5150, 625, -5270), (-782, 7174, 1615)), 1, 1, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0023 : BasePool := (.leaf ⟨((7295, 1010,
    -670), (-782, 799, -7310), (-926, 7282, 895)), 1, 1, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0024 : BasePool := (.node gPool3p40_pool40Part0022
    gPool3p40_pool40Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0025 : BasePool := (.leaf ⟨((-4913, 1666,
    -5270), (4334, 5537, -2290), (3430, -4610, -4655)), 1, 1, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0026 : BasePool := (.leaf ⟨((6433, 1294,
    -3410), (1694, -7183, 470), (-3230, -1190, -6545)), 1, 1, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0027 : BasePool := (.node gPool3p40_pool40Part0025
    gPool3p40_pool40Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0028 : BasePool := (.node gPool3p40_pool40Part0024
    gPool3p40_pool40Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0029 : BasePool := (.node gPool3p40_pool40Part0021
    gPool3p40_pool40Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0030 : BasePool := (.node gPool3p40_pool40Part0014
    gPool3p40_pool40Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0031 : BasePool := (.leaf ⟨((2735, 5930, 3470), (-2378,
    4321, -5510), (-6446, 922, 3505)), 1, 1, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0032 : BasePool := (.leaf ⟨((-6991, 62, -2410), (2350,
    1825,
    -6770), (538, -7166, -1745)), 1, 1, 10, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0033 : BasePool := (.node gPool3p40_pool40Part0031
    gPool3p40_pool40Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0034 : BasePool := (.leaf ⟨((-5713, -4234, 2030), (-2234,
    5263, 4690), (-4130, 3010, -5345)), 1, 1, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0035 : BasePool := (.leaf ⟨((4607, 926, -5710), (3026,
    -6607, 1370), (-4930, -3190, -4495)), 1, 1, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0036 : BasePool := (.node gPool3p40_pool40Part0034
    gPool3p40_pool40Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0037 : BasePool := (.node gPool3p40_pool40Part0033
    gPool3p40_pool40Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0038 : BasePool := (.leaf ⟨((-4207, -2650, 5474), (1910,
    -6895, -1870), (5774, 350, 4607)), 1, 2,
    4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0039 : BasePool := (.leaf ⟨((1729, 5590, 4522), (22,
    -4655,
    5746), (7190, -1330, -1105)), 1, 2, 4, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0040 : BasePool := (.node gPool3p40_pool40Part0038
    gPool3p40_pool40Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0041 : BasePool := (.leaf ⟨((-6767, 670, -2906), (-1010,
    -7295, 670), (-2806, 1010, 6767)), 1, 2, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0042 : BasePool := (.leaf ⟨((-4079, 2410, -5678), (5878,
    -545, -4454), (-1870, -6970, -1615)), 1, 3, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0043 : BasePool := (.node gPool3p40_pool40Part0041
    gPool3p40_pool40Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0044 : BasePool := (.node gPool3p40_pool40Part0040
    gPool3p40_pool40Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0045 : BasePool := (.node gPool3p40_pool40Part0037
    gPool3p40_pool40Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0046 : BasePool := (.leaf ⟨((625, -5270, -5150), (7174,
    1615, -782), (1682, -4930, 5249)),
    1, 3, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0047 : BasePool := (.leaf ⟨((3023, -5350, -4114), (4730,
    4895, -2890), (4814, -1450, 5423)), 1, 3,
    4, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0048 : BasePool := (.node gPool3p40_pool40Part0046
    gPool3p40_pool40Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0049 : BasePool := (.leaf ⟨((-1871, 2290, 6778), (2878,
    6655, -1454), (-6550, 2270, -2575)), 1,
    3, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0050 : BasePool := (.leaf ⟨((4321, -2378, -5510), (1210,
    -6305, 3670), (-5878, -3046, -3295)), 1, 4,
    6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0051 : BasePool := (.node gPool3p40_pool40Part0049
    gPool3p40_pool40Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0052 : BasePool := (.node gPool3p40_pool40Part0048
    gPool3p40_pool40Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0053 : BasePool := (.leaf ⟨((-1247, -6554, 3190), (-4454,
    3247, 4930), (-5770, -1090,
    -4495)), 1, 4, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0054 : BasePool := (.leaf ⟨((383, 2606, -6910), (-1406,
    -6767, -2630), (-7250, 1450, 145)),
    1, 4, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0055 : BasePool := (.node gPool3p40_pool40Part0053
    gPool3p40_pool40Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0056 : BasePool := (.leaf ⟨((4753, 2446, 5110), (3746,
    3647,
    -5230), (-4250, 5950, 1105)),
    1, 4, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0057 : BasePool := (.leaf ⟨((5185, -2330, -4730), (-1462,
    -7009, 1850), (-5066, -362, -5375)), 1,
    4, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0058 : BasePool := (.node gPool3p40_pool40Part0056
    gPool3p40_pool40Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0059 : BasePool := (.node gPool3p40_pool40Part0055
    gPool3p40_pool40Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0060 : BasePool := (.node gPool3p40_pool40Part0052
    gPool3p40_pool40Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0061 : BasePool := (.node gPool3p40_pool40Part0045
    gPool3p40_pool40Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0062 : BasePool := (.node gPool3p40_pool40Part0030
    gPool3p40_pool40Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0063 : BasePool := (.leaf ⟨((-2815, -6442, 2294), (-5770,
    3569, 2942), (-3670, -670, -6385)), 1, 5, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0064 : BasePool := (.leaf ⟨((2815, -6818, 526), (6530,
    2849,
    1982), (-2030, -290, 7105)), 1, 5, 8, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0065 : BasePool := (.node gPool3p40_pool40Part0063
    gPool3p40_pool40Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0066 : BasePool := (.leaf ⟨((6895, 2446, 1078), (-1870,
    6545,
    -2890), (-1910, 2422, 6721)), 1, 5, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0067 : BasePool := (.leaf ⟨((145, 7390, -230), (-7250,
    97,
    -1454),
    (-1450, 254, 7247)), 1, 5, 16, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0068 : BasePool := (.node gPool3p40_pool40Part0066
    gPool3p40_pool40Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0069 : BasePool := (.node gPool3p40_pool40Part0065
    gPool3p40_pool40Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0070 : BasePool := (.leaf ⟨((-1055, 4930, 5410), (-370,
    5423,
    -5014), (-7310, -986, -527)), 1, 6, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0071 : BasePool := (.leaf ⟨((4255, -1190, -5930), (5830,
    2737, 3634),
    (1610, -6766, 2513)), 1, 6, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0072 : BasePool := (.node gPool3p40_pool40Part0070
    gPool3p40_pool40Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0073 : BasePool := (.leaf ⟨((5665, -2462, 4066), (-4370,
    -209, 5962),
    (-1870, -6970, -1615)), 1, 6, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0074 : BasePool := (.leaf ⟨((-175, 1406, -7258), (-3230,
    -6545, -1190),
    (-6650, 3142, 769)), 1, 6, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0075 : BasePool := (.node gPool3p40_pool40Part0073
    gPool3p40_pool40Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0076 : BasePool := (.node gPool3p40_pool40Part0072
    gPool3p40_pool40Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0077 : BasePool := (.node gPool3p40_pool40Part0069
    gPool3p40_pool40Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0078 : BasePool := (.leaf ⟨((145, -3422, -6554),
    (7390, 271, 22), (230, -6550, 3425)), 1, 6, 16, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0079 : BasePool := (.leaf ⟨((3887, 5066, 3730), (5434,
    -4913, 1010), (3170, 2210, -6305)), 2, 1, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0080 : BasePool := (.node gPool3p40_pool40Part0078
    gPool3p40_pool40Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0081 : BasePool := (.leaf ⟨((-2737, 3434, 5950),
    (-4234, -5887, 1450), (5410, -2870, 4145)), 2, 1, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0082 : BasePool := (.leaf ⟨((2095, -3890, 5930),
    (-1822, -6271, -3470), (6854, -478, -2735)), 2, 1, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0083 : BasePool := (.node gPool3p40_pool40Part0081
    gPool3p40_pool40Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0084 : BasePool := (.node gPool3p40_pool40Part0080
    gPool3p40_pool40Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0085 : BasePool := (.leaf ⟨((-1615,
    6830, -2330), (5678, -271, -4730), (-4454, -2822, -5185)), 2, 1, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0086 : BasePool := (.leaf ⟨((4927,
    -3470, 4286), (2690, -3505, -5930), (4814, 5510, -1073)), 2, 2, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0087 : BasePool := (.node gPool3p40_pool40Part0085
    gPool3p40_pool40Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0088 : BasePool := (.leaf ⟨((-97,
    -3010, 6754), (-1870, 6545, 2890), (-7154, -1670, -847)), 2, 2, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0089 : BasePool := (.leaf ⟨((-3841,
    -5830, -2438), (2438, 1265, -6866), (5830, -4370, 1265)), 2, 2, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0090 : BasePool := (.node gPool3p40_pool40Part0088
    gPool3p40_pool40Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0091 : BasePool := (.node gPool3p40_pool40Part0087
    gPool3p40_pool40Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0092 : BasePool := (.node gPool3p40_pool40Part0084
    gPool3p40_pool40Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0093 : BasePool := (.node gPool3p40_pool40Part0077
    gPool3p40_pool40Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0094 : BasePool := (.leaf ⟨((-5903, 4390, -754), (-2410,
    -2095, 6670), (3746, 5570, 3103)), 2, 2,
    13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0095 : BasePool := (.leaf ⟨((2975, 3230, 5950), (3394,
    -6335, 1742), (5858, 2030, -4031)), 2, 2, 13,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0096 : BasePool := (.node gPool3p40_pool40Part0094
    gPool3p40_pool40Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0097 : BasePool := (.leaf ⟨((-3247, 4046, -5270), (-6446,
    -497, 3590), (1610, 6170, 3745)), 2, 4,
    16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0098 : BasePool := (.leaf ⟨((1745, 6770, 2410), (1490,
    -2767, 6694), (7030, -1094, -2017)), 2, 5, 7,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0099 : BasePool := (.node gPool3p40_pool40Part0097
    gPool3p40_pool40Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0100 : BasePool := (.node gPool3p40_pool40Part0096
    gPool3p40_pool40Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0101 : BasePool := (.leaf ⟨((2095, -446, -7078), (-5570,
    4465, -1930), (4390, 5878, 929)),
    2, 5, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0102 : BasePool := (.leaf ⟨((1105, -3590, -6370), (-4250,
    4927, -3514), (5950, 4186, -1327)), 2, 5,
    18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0103 : BasePool := (.node gPool3p40_pool40Part0101
    gPool3p40_pool40Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0104 : BasePool := (.leaf ⟨((2465, 2798, -6386), (-4930,
    5489, 502), (4930, 4090, 3695)), 2, 5,
    18, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0105 : BasePool := (.leaf ⟨((-5375, 4318, -2674), (-2750,
    799, 6818), (4270, 5950, 1025)), 2, 6, 2,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0106 : BasePool := (.node gPool3p40_pool40Part0104
    gPool3p40_pool40Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0107 : BasePool := (.node gPool3p40_pool40Part0103
    gPool3p40_pool40Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0108 : BasePool := (.node gPool3p40_pool40Part0100
    gPool3p40_pool40Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0109 : BasePool := (.leaf ⟨((2575, 502, 6914), (-6550,
    -2239, 2602), (2270, -7030,
    -335)), 2, 6, 13, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0110 : BasePool := (.leaf ⟨((4705, 1738, -5434), (-3190,
    6641, -638), (4730, 2750, 4975)),
    2, 6, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0111 : BasePool := (.node gPool3p40_pool40Part0109
    gPool3p40_pool40Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0112 : BasePool := (.leaf ⟨((5215, 2570, 4570), (2842,
    4031,
    -5510), (-4406, 5642, 1855)),
    3, 1, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0113 : BasePool := (.leaf ⟨((-1871, -6778, 2290), (6550,
    -2575, -2270), (2878, 1454, 6655)), 3, 1,
    6, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0114 : BasePool := (.node gPool3p40_pool40Part0112
    gPool3p40_pool40Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0115 : BasePool := (.node gPool3p40_pool40Part0111
    gPool3p40_pool40Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0116 : BasePool := (.leaf ⟨((-1135, 4270, 5930), (1618,
    5999, -4010), (-7126, 682,
    -1855)), 3, 1, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0117 : BasePool := (.leaf ⟨((1745, -1490, -7030), (418,
    -7201, 1630), (-7174, -782,
    -1615)), 3, 1, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0118 : BasePool := (.node gPool3p40_pool40Part0116
    gPool3p40_pool40Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0119 : BasePool := (.leaf ⟨((719, -5258, 5150), (-170,
    -5185, -5270), (7358, 394,
    -625)), 3, 1, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0120 : BasePool := (.leaf ⟨((1297, -1654, 7090), (6154,
    4097, -170), (-3890, 5930, 2095)),
    3, 1, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0121 : BasePool := (.node gPool3p40_pool40Part0119
    gPool3p40_pool40Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0122 : BasePool := (.node gPool3p40_pool40Part0118
    gPool3p40_pool40Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0123 : BasePool := (.node gPool3p40_pool40Part0115
    gPool3p40_pool40Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0124 : BasePool := (.node gPool3p40_pool40Part0108
    gPool3p40_pool40Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0125 : BasePool := (.node gPool3p40_pool40Part0093
    gPool3p40_pool40Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0126 : BasePool := (.node gPool3p40_pool40Part0062
    gPool3p40_pool40Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0127 : BasePool := (.leaf ⟨((-5105, -1930, 4990),
    (-1546, 7135, 1178), (-5122, -230, -5329)), 3, 3, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0128 : BasePool := (.leaf ⟨((145, -6670, 3190), (4894,
    -2305, -5042), (5542, 2210, 4369)), 3, 3, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0129 : BasePool := (.node gPool3p40_pool40Part0127
    gPool3p40_pool40Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0130 : BasePool := (.leaf ⟨((1343, 6970, -2074),
    (-5770, 2305, 4010), (4426, 890, 5857)), 3, 3, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0131 : BasePool := (.leaf ⟨((-5777, 2486, -3890), (986,
    -5423, -4930), (-4510, -4370, 3905)), 3, 4, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0132 : BasePool := (.node gPool3p40_pool40Part0130
    gPool3p40_pool40Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0133 : BasePool := (.node gPool3p40_pool40Part0129
    gPool3p40_pool40Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0134 : BasePool := (.leaf ⟨((1105, -5950,
    -4250), (-6530, -2737, 2134), (-3290, 3434, -5663)), 3, 5, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0135 : BasePool := (.leaf ⟨((-4895, 3410,
    -4370), (-2050, 4303, 5654), (5150, 4954, -1903)), 3, 5, 10, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0136 : BasePool := (.node gPool3p40_pool40Part0134
    gPool3p40_pool40Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0137 : BasePool := (.leaf ⟨((3295,
    5510, 3670), (-4570, -1073, 5714), (4790, -4814, 2927)), 3, 6, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0138 : BasePool := (.leaf ⟨((-1855, 3730,
    6110), (-350, 6257, -3926), (-7150, -1274, -1393)), 3, 6, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0139 : BasePool := (.node gPool3p40_pool40Part0137
    gPool3p40_pool40Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0140 : BasePool := (.node gPool3p40_pool40Part0136
    gPool3p40_pool40Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0141 : BasePool := (.node gPool3p40_pool40Part0133
    gPool3p40_pool40Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0142 : BasePool := (.leaf ⟨((4655, 1330, -5590), (1630,
    6593, 2926), (5510, -3074, 3857)), 3, 6, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0143 : BasePool := (.leaf ⟨((4705, -1738, 5434), (3190,
    6641, -638), (-4730, 2750, 4975)), 3, 6, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0144 : BasePool := (.node gPool3p40_pool40Part0142
    gPool3p40_pool40Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0145 : BasePool := (.leaf ⟨((5537, 1666, -4610), (4334,
    -4913, 3430), (-2290, -5270, -4655)), 4, 1, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0146 : BasePool := (.leaf ⟨((-559, 238, -7370), (3410,
    -6545, -470), (-6538, -3434, 385)), 4, 1, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0147 : BasePool := (.node gPool3p40_pool40Part0145
    gPool3p40_pool40Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0148 : BasePool := (.node gPool3p40_pool40Part0144
    gPool3p40_pool40Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0149 : BasePool := (.leaf ⟨((2479, 2822, -6370), (6650,
    -2975, 1270), (-2078, -6154, -3535)), 4, 1, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0150 : BasePool := (.leaf ⟨((-3983, -94, 6230), (-1406,
    7217, -790), (-6070, -1610, -3905)), 4, 1, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0151 : BasePool := (.node gPool3p40_pool40Part0149
    gPool3p40_pool40Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0152 : BasePool := (.leaf ⟨((-1135, 4270, -5930), (1618,
    5999, 4010), (7126, -682, -1855)), 4, 1, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0153 : BasePool := (.leaf ⟨((1903, 5654, 4370), (4954,
    -4303, 3410), (5150, 2050, -4895)), 4, 1, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0154 : BasePool := (.node gPool3p40_pool40Part0152
    gPool3p40_pool40Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0155 : BasePool := (.node gPool3p40_pool40Part0151
    gPool3p40_pool40Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0156 : BasePool := (.node gPool3p40_pool40Part0148
    gPool3p40_pool40Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0157 : BasePool := (.node gPool3p40_pool40Part0141
    gPool3p40_pool40Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0158 : BasePool := (.leaf ⟨((5423, -2486, -4370), (986,
    -5777, 4510), (-4930, -3890,
    -3905)), 4, 1, 17, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0159 : BasePool := (.leaf ⟨((-2015, 1430, -6970), (-3194,
    -6655, -442), (-6358, 2890,
    2431)), 4, 2, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0160 : BasePool := (.node gPool3p40_pool40Part0158
    gPool3p40_pool40Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0161 : BasePool := (.leaf ⟨((3023, 5350, 4114), (-4730,
    4895, -2890), (-4814,
    -1450, 5423)), 4, 2, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0162 : BasePool := (.leaf ⟨((-1055, -370, 7310), (-6574,
    3295, -782), (-3218, -6610,
    -799)), 4, 2, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0163 : BasePool := (.node gPool3p40_pool40Part0161
    gPool3p40_pool40Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0164 : BasePool := (.node gPool3p40_pool40Part0160
    gPool3p40_pool40Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0165 : BasePool := (.leaf ⟨((2017, 350, 7106), (-6910,
    1855,
    1870), (-1694,
    -7150, 833)), 4, 2, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0166 : BasePool := (.leaf ⟨((4321, 5510, 2378), (-5878,
    3295, 3046), (1210, -3670,
    6305)), 4, 2, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0167 : BasePool := (.node gPool3p40_pool40Part0165
    gPool3p40_pool40Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0168 : BasePool := (.leaf ⟨((2609, -6890, -638), (-362,
    545,
    -7366), (6910, 2630,
    -145)), 4, 2, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0169 : BasePool := (.leaf ⟨((-2785, 3430, -5930), (3674,
    -4655, -4418), (-5782, -4610, 49)),
    4, 2, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0170 : BasePool := (.node gPool3p40_pool40Part0168
    gPool3p40_pool40Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0171 : BasePool := (.node gPool3p40_pool40Part0167
    gPool3p40_pool40Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0172 : BasePool := (.node gPool3p40_pool40Part0164
    gPool3p40_pool40Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0173 : BasePool := (.leaf ⟨((209, -4370, 5962), (-2462,
    -5665, -4066),
    (6970, -1870, -1615)), 4, 2, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0174 : BasePool := (.leaf ⟨((383, 6910, -2606), (7250,
    145,
    1450), (1406,
    -2630, -6767)), 4, 2, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0175 : BasePool := (.node gPool3p40_pool40Part0173
    gPool3p40_pool40Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0176 : BasePool := (.leaf ⟨((5903, 2410, -3746), (4390,
    -2095, 5570),
    (754, -6670, -3103)), 4, 2, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0177 : BasePool := (.leaf ⟨((-1073, 7310, 314), (-7250,
    -1105, 950), (986,
    -170, 7327)), 4, 3, 2, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0178 : BasePool := (.node gPool3p40_pool40Part0176
    gPool3p40_pool40Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0179 : BasePool := (.node gPool3p40_pool40Part0175
    gPool3p40_pool40Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0180 : BasePool := (.leaf ⟨((7217, 1270, 994), (-1450,
    7105,
    1450),
    (-706, -1610, 7183)), 4, 3, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0181 : BasePool := (.leaf ⟨((1615, -1258, 7106), (-7030,
    -1919, 1258),
    (1630, -7030, -1615)), 4, 5, 1, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0182 : BasePool := (.node gPool3p40_pool40Part0180
    gPool3p40_pool40Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0183 : BasePool := (.leaf ⟨((-335, 4262, -6034), (6230,
    3409, 2062),
    (3970, -4990, -3745)), 4, 5, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0184 : BasePool := (.leaf ⟨((1105, 950, 7250), (6970,
    -2353,
    -754), (2210,
    6946, -1247)), 4, 5, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0185 : BasePool := (.node gPool3p40_pool40Part0183
    gPool3p40_pool40Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0186 : BasePool := (.node gPool3p40_pool40Part0182
    gPool3p40_pool40Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0187 : BasePool := (.node gPool3p40_pool40Part0179
    gPool3p40_pool40Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0188 : BasePool := (.node gPool3p40_pool40Part0172
    gPool3p40_pool40Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0189 : BasePool := (.node gPool3p40_pool40Part0157
    gPool3p40_pool40Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0190 : BasePool := (.leaf ⟨((-3905, -5458,
    -3106), (3890, 769, -6242), (4930, -4930, 2465)), 4, 6, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0191 : BasePool := (.leaf ⟨((7295, 814, 898),
    (-530, -2785, 6830), (1090, -6802, -2689)), 4, 6, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0192 : BasePool := (.node gPool3p40_pool40Part0190
    gPool3p40_pool40Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0193 : BasePool := (.leaf ⟨((-435, -7308,
    1044), (5220, 435, 5220), (-5220, 1044, 5133)), 0, 6, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0194 : BasePool := (.leaf ⟨((5713, -4234, -2030),
    (4466, 5887, 290), (1450, -1450, 7105)), 3, 4, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0195 : BasePool := (.node gPool3p40_pool40Part0193
    gPool3p40_pool40Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0196 : BasePool := (.node gPool3p40_pool40Part0192
    gPool3p40_pool40Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0197 : BasePool := (.leaf ⟨((2465, -4930,
    4930), (6670, 145, -3190), (2030, 5510, 4495)), 2, 0, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0198 : BasePool := (.leaf ⟨((-1105, 2210, 6970),
    (5950, 4369, -442), (-4250, 5542, -2431)), 2, 6, 0, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0199 : BasePool := (.node gPool3p40_pool40Part0197
    gPool3p40_pool40Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0200 : BasePool := (.leaf ⟨((-4097, -6154,
    -170), (-4250, 2975, -5270), (4454, -2822, -5185)), 3, 4, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0201 : BasePool := (.leaf ⟨((765, -6120, 4080),
    (-7320, -1035, -180), (720, -4020, -6165)), 0, 0, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0202 : BasePool := (.node gPool3p40_pool40Part0200
    gPool3p40_pool40Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0203 : BasePool := (.node gPool3p40_pool40Part0199
    gPool3p40_pool40Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0204 : BasePool := (.node gPool3p40_pool40Part0196
    gPool3p40_pool40Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0205 : BasePool := (.leaf ⟨((-1105, -2210, -6970),
    (-3590,
    6305, -1430), (6370, 3170, -2015)), 3, 0, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0206 : BasePool := (.leaf ⟨((-7295, -1090, -530), (-1190,
    7055, 1870), (230, 1930, -7135)), 3, 0, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0207 : BasePool := (.node gPool3p40_pool40Part0205
    gPool3p40_pool40Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0208 : BasePool := (.leaf ⟨((1485, -5580, 4620), (-684,
    4587, 5760), (-7212, -1584, 405)), 0, 4, 8, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0209 : BasePool := (.leaf ⟨((3285, 1728, 6396), (-6480,
    2325, 2700), (-1380, -6804, 2547)), 0, 6, 15, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0210 : BasePool := (.node gPool3p40_pool40Part0208
    gPool3p40_pool40Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0211 : BasePool := (.node gPool3p40_pool40Part0207
    gPool3p40_pool40Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0212 : BasePool := (.leaf ⟨((-6287, -3890, 166), (-3470,
    5455, -3590), (1766, -3130, -6463)), 1, 3, 11,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0213 : BasePool := (.leaf ⟨((6385, -3338, -1666), (70,
    3409,
    -6562), (3730, 5650, 2975)), 2, 6, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0214 : BasePool := (.node gPool3p40_pool40Part0212
    gPool3p40_pool40Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0215 : BasePool := (.leaf ⟨((5521, -4570, 1822), (2822,
    5185, 4454), (-4030, -2630, 5615)), 3, 3, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0216 : BasePool := (.leaf ⟨((4591, -5770, 562), (2662,
    2735,
    6334), (-5150, -3730, 3775)), 3, 3, 9, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0217 : BasePool := (.node gPool3p40_pool40Part0215
    gPool3p40_pool40Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0218 : BasePool := (.node gPool3p40_pool40Part0214
    gPool3p40_pool40Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0219 : BasePool := (.node gPool3p40_pool40Part0211
    gPool3p40_pool40Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0220 : BasePool := (.node gPool3p40_pool40Part0204
    gPool3p40_pool40Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0221 : BasePool := (.leaf ⟨((6463, -1534, 3250), (-2834,
    1937, 6550), (-2210, -6970,
    1105)), 3, 4, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0222 : BasePool := (.leaf ⟨((-4145, -4390, 4270), (6118,
    -3199, 2650), (274, 5018, 5425)),
    3, 4, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0223 : BasePool := (.node gPool3p40_pool40Part0221
    gPool3p40_pool40Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0224 : BasePool := (.leaf ⟨((-1969, -6158, 3590), (6530,
    -65, 3470), (-2858, 4094, 5455)),
    3, 4, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0225 : BasePool := (.leaf ⟨((-7327, 170, -986), (986,
    2465,
    -6902), (170, -6970, -2465)), 2, 2, 0,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0226 : BasePool := (.node gPool3p40_pool40Part0224
    gPool3p40_pool40Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0227 : BasePool := (.node gPool3p40_pool40Part0223
    gPool3p40_pool40Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0228 : BasePool := (.leaf ⟨((4365, -3780, 4620), (-4620,
    1485, 5580), (-3780, -6180, -1485)),
    0, 0, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0229 : BasePool := (.leaf ⟨((1745, -7030, 1490), (3970,
    -335, -6230), (5990, 2270, 3695)), 1, 0, 9,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0230 : BasePool := (.node gPool3p40_pool40Part0228
    gPool3p40_pool40Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0231 : BasePool := (.leaf ⟨((2975, -5950, 3230), (6230,
    1025, -3850), (2650, 4270, 5425)), 1, 0, 16,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0232 : BasePool := (.leaf ⟨((4971, 5472, 180), (-5328,
    4779,
    1860), (1260, -1380, 7155)), 0, 4, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0233 : BasePool := (.node gPool3p40_pool40Part0231
    gPool3p40_pool40Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0234 : BasePool := (.node gPool3p40_pool40Part0230
    gPool3p40_pool40Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0235 : BasePool := (.node gPool3p40_pool40Part0227
    gPool3p40_pool40Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0236 : BasePool := (.leaf ⟨((405, 3540, 6480), (-4236,
    5427,
    -2700), (-6048, -3564, 2325)),
    0, 1, 10, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0237 : BasePool := (.leaf ⟨((1343, -6970, -2074), (-7174,
    -1615, 782), (-1190, 1870, -7055)), 1,
    3, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0238 : BasePool := (.node gPool3p40_pool40Part0236
    gPool3p40_pool40Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0239 : BasePool := (.leaf ⟨((-7055, -1190, -1870),
    (-2074,
    1343, 6970), (-782, 7174, -1615)),
    2, 1, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0240 : BasePool := (.leaf ⟨((-1055, 4930, 5410), (6070,
    -2465, 3430), (4090, 4930, -3695)), 1, 0,
    2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0241 : BasePool := (.node gPool3p40_pool40Part0239
    gPool3p40_pool40Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0242 : BasePool := (.node gPool3p40_pool40Part0238
    gPool3p40_pool40Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0243 : BasePool := (.leaf ⟨((4465, 1930, -5570), (3170,
    5105, 4310), (4970, -4990, 2255)),
    1, 0, 16, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0244 : BasePool := (.leaf ⟨((145, -7390, -230), (-3190,
    145,
    -6670), (6670, 230, -3185)), 3, 0,
    10, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0245 : BasePool := (.node gPool3p40_pool40Part0243
    gPool3p40_pool40Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0246 : BasePool := (.leaf ⟨((-3075, 6480, 1800), (5328,
    3555, -3696), (-4104, -240, -6147)), 0,
    2, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0247 : BasePool := (.leaf ⟨((-435, 7380, -180), (1044,
    -117,
    -7320), (-7308, -456, -1035)), 0, 4, 9,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0248 : BasePool := (.node gPool3p40_pool40Part0246
    gPool3p40_pool40Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0249 : BasePool := (.node gPool3p40_pool40Part0245
    gPool3p40_pool40Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0250 : BasePool := (.node gPool3p40_pool40Part0242
    gPool3p40_pool40Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0251 : BasePool := (.node gPool3p40_pool40Part0235
    gPool3p40_pool40Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0252 : BasePool := (.node gPool3p40_pool40Part0220
    gPool3p40_pool40Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0253 : BasePool := (.node gPool3p40_pool40Part0189
    gPool3p40_pool40Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0254 : BasePool := (.node gPool3p40_pool40Part0126
    gPool3p40_pool40Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0255 : BasePool := (.leaf ⟨((-5215, 3230, 4130),
    (4978, 4879, 2470), (-1646, 4522, -5615)), 1, 1, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0256 : BasePool := (.leaf ⟨((4655, 5270, -2290), (5386,
    -2975, 4102), (2002, -4250, -5711)), 1, 3, 3, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0257 : BasePool := (.node gPool3p40_pool40Part0255
    gPool3p40_pool40Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0258 : BasePool := (.leaf ⟨((7009, -2330, -362),
    (-1462, -5185, 5066), (-1850, -4730, -5375)), 1, 3, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0259 : BasePool := (.leaf ⟨((5423, 614, 4990), (986,
    -7327, -170), (4930, 790, -5455)), 2, 1, 17, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0260 : BasePool := (.node gPool3p40_pool40Part0258
    gPool3p40_pool40Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0261 : BasePool := (.node gPool3p40_pool40Part0257
    gPool3p40_pool40Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0262 : BasePool := (.leaf ⟨((-5423, 4930, 986),
    (-2270, -3695, 5990), (4486, 4090, 4223)), 2, 2, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0263 : BasePool := (.leaf ⟨((-3551, -3782, 5270), (5270,
    -5185, -170), (3782, 3674, 5185)), 2, 4, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0264 : BasePool := (.node gPool3p40_pool40Part0262
    gPool3p40_pool40Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0265 : BasePool := (.leaf ⟨((-1919, 7058, 1090), (-3470,
    65, -6530), (-6242, -2206, 3295)), 3, 1, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0266 : BasePool := (.leaf ⟨((2975, -4250, 5270), (-4102,
    -5711,
    -2290), (5386, -2002, -4655)), 3, 1, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0267 : BasePool := (.node gPool3p40_pool40Part0265
    gPool3p40_pool40Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0268 : BasePool := (.node gPool3p40_pool40Part0264
    gPool3p40_pool40Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0269 : BasePool := (.node gPool3p40_pool40Part0261
    gPool3p40_pool40Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0270 : BasePool := (.leaf ⟨((2015, 6370,
    3170), (3038, 2209, -6370), (-6434, 3038, -2015)), 3, 1, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0271 : BasePool := (.leaf ⟨((-145, 5510, 4930),
    (-3190, -4495, 4930), (6670, -2030, 2465)), 2, 0, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0272 : BasePool := (.node gPool3p40_pool40Part0270
    gPool3p40_pool40Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0273 : BasePool := (.leaf ⟨((-1105, -2210,
    -6970), (-5950, 4369, -442), (4250, 5542, -2431)), 3, 6, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0274 : BasePool := (.leaf ⟨((-1073, -986,
    -7250), (-4814, -5423, 1450), (-5510, 4930, 145)), 1, 4, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0275 : BasePool := (.node gPool3p40_pool40Part0273
    gPool3p40_pool40Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0276 : BasePool := (.node gPool3p40_pool40Part0272
    gPool3p40_pool40Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0277 : BasePool := (.leaf ⟨((6315, 720, -3780), (720,
    6915,
    2520), (3780, -2520, 5835)), 0, 0, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0278 : BasePool := (.leaf ⟨((4437,
    0, -5916), (-5616, -2325, -4212), (-1860, 7020, -1395)), 0, 3, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0279 : BasePool := (.node gPool3p40_pool40Part0277
    gPool3p40_pool40Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0280 : BasePool := (.leaf ⟨((2805,
    6732, -1224), (180, -1395, -7260), (-6840, 2724, -693)), 0, 5, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0281 : BasePool := (.leaf ⟨((435, 4572,
    5796), (5220, 3915, -3480), (-5220, 4296, -2997)), 0, 5, 8, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0282 : BasePool := (.node gPool3p40_pool40Part0280
    gPool3p40_pool40Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0283 : BasePool := (.node gPool3p40_pool40Part0279
    gPool3p40_pool40Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0284 : BasePool := (.node gPool3p40_pool40Part0276
    gPool3p40_pool40Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0285 : BasePool := (.node gPool3p40_pool40Part0269
    gPool3p40_pool40Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0286 : BasePool := (.leaf ⟨((-895, -3850, -6250), (1150,
    6145, -3950), (7250, -1450, -145)), 1, 0, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0287 : BasePool := (.leaf ⟨((3505, -530, -6490), (5930,
    -2785, 3430), (-2690, -6830, -895)), 2, 0, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0288 : BasePool := (.node gPool3p40_pool40Part0286
    gPool3p40_pool40Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0289 : BasePool := (.leaf ⟨((-3295, 370, 6610), (4570,
    -5215, 2570), (4790, 5230, 2095)), 4, 0, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0290 : BasePool := (.leaf ⟨((-2975, 5650, 3730), (5270,
    -625, 5150), (4250, 4730, -3775)), 1, 0, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0291 : BasePool := (.node gPool3p40_pool40Part0289
    gPool3p40_pool40Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0292 : BasePool := (.node gPool3p40_pool40Part0288
    gPool3p40_pool40Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0293 : BasePool := (.leaf ⟨((2465, -170, -6970), (-6670,
    2095, -2410), (2030, 7090, 545)), 3, 0, 8,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0294 : BasePool := (.leaf ⟨((-1245, -6120, 3960), (-7272,
    765, -1104), (504, -4080, -6147)), 0, 3, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0295 : BasePool := (.node gPool3p40_pool40Part0293
    gPool3p40_pool40Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0296 : BasePool := (.leaf ⟨((769, -1190, 7258), (3142,
    -6545, -1406), (6650, 3230, -175)), 1, 3, 3, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0297 : BasePool := (.leaf ⟨((4321, -5510, -2378), (5878,
    3295, 3046), (-1210, -3670, 6305)), 1, 3, 7, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0298 : BasePool := (.node gPool3p40_pool40Part0296
    gPool3p40_pool40Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0299 : BasePool := (.node gPool3p40_pool40Part0295
    gPool3p40_pool40Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0300 : BasePool := (.node gPool3p40_pool40Part0292
    gPool3p40_pool40Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0301 : BasePool := (.leaf ⟨((-3103, -5146, 4310), (-6554,
    1297, -3170), (1450, -5150,
    -5105)), 1, 4, 16, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0302 : BasePool := (.leaf ⟨((-145, 590, 7370), (-7250,
    -1457, -26), (1450, -7226, 607)),
    1, 5, 10, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0303 : BasePool := (.node gPool3p40_pool40Part0301
    gPool3p40_pool40Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0304 : BasePool := (.leaf ⟨((-2255, 1870, 6790), (-4990,
    4607, -2926), (-4970, -5474,
    -143)), 1, 6, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0305 : BasePool := (.leaf ⟨((-1327, 4886, -5390), (-6986,
    673, 2330), (2030, 5510, 4495)),
    2, 4, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0306 : BasePool := (.node gPool3p40_pool40Part0304
    gPool3p40_pool40Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0307 : BasePool := (.node gPool3p40_pool40Part0303
    gPool3p40_pool40Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0308 : BasePool := (.leaf ⟨((1055, 6110, 4030), (-2158,
    -3631, 6070), (6994, -2042,
    1265)), 2, 4, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0309 : BasePool := (.leaf ⟨((6145, -2210, 3470), (3950,
    4913, -3866), (-1150, 5066, 5263)),
    2, 5, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0310 : BasePool := (.node gPool3p40_pool40Part0308
    gPool3p40_pool40Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0311 : BasePool := (.leaf ⟨((1025, 6818, 2674), (-5950,
    -799, 4318), (4270, -2750, 5375)),
    2, 5, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0312 : BasePool := (.leaf ⟨((-4415, -4642, 3694), (-1870,
    -3281, -6358), (5630, -4730, 785)), 3,
    5, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0313 : BasePool := (.node gPool3p40_pool40Part0311
    gPool3p40_pool40Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0314 : BasePool := (.node gPool3p40_pool40Part0310
    gPool3p40_pool40Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0315 : BasePool := (.node gPool3p40_pool40Part0307
    gPool3p40_pool40Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0316 : BasePool := (.node gPool3p40_pool40Part0300
    gPool3p40_pool40Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0317 : BasePool := (.node gPool3p40_pool40Part0285
    gPool3p40_pool40Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0318 : BasePool := (.leaf ⟨((-4895, -5542, 106), (2890,
    -2431,
    6358), (-4730, 4250, 3775)), 3, 6, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0319 : BasePool := (.leaf ⟨((-5455, -4418, -2326),
    (-3890,
    1601, 6082),
    (-3130, 5710, -3505)), 3, 6, 11, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0320 : BasePool := (.node gPool3p40_pool40Part0318
    gPool3p40_pool40Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0321 : BasePool := (.leaf ⟨((-1265, 2042, -6994), (6070,
    -3631,
    -2158), (-4030, -6110, -1055)), 4, 5, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0322 : BasePool := (.leaf ⟨((-2255, -1870, -6790), (4990,
    4607,
    -2926), (4970, -5474, -143)), 4, 6, 2, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0323 : BasePool := (.node gPool3p40_pool40Part0321
    gPool3p40_pool40Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0324 : BasePool := (.node gPool3p40_pool40Part0320
    gPool3p40_pool40Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0325 : BasePool := (.leaf ⟨((-5345, -4438, 2534),
    (5110, -4591, 2738), (-70, 3730, 6385)), 4, 6, 7, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0326 : BasePool := (.leaf ⟨((-2737, 5950, -3434), (6766,
    2975, -238), (1190, -3230, -6545)), 4, 3, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0327 : BasePool := (.node gPool3p40_pool40Part0325
    gPool3p40_pool40Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0328 : BasePool := (.leaf ⟨((-6645, 3240, -180), (1080,
    2595, 6840), (3060, 6120, -2805)), 0, 0, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0329 : BasePool := (.leaf ⟨((-4097, 2210, -5746), (-5746,
    1105,
    4522), (2210, 6970, 1105)), 4, 2, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0330 : BasePool := (.node gPool3p40_pool40Part0328
    gPool3p40_pool40Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0331 : BasePool := (.node gPool3p40_pool40Part0327
    gPool3p40_pool40Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0332 : BasePool := (.node gPool3p40_pool40Part0324
    gPool3p40_pool40Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0333 : BasePool := (.leaf ⟨((5455, 170, -4990),
    (3470, 5185, 3970), (3590, -5270, 3745)), 4, 0, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0334 : BasePool := (.leaf ⟨((-3295, -6530, 1090), (-3670,
    2815, 5770), (-5510, 2030, -4495)), 4, 0, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0335 : BasePool := (.node gPool3p40_pool40Part0333
    gPool3p40_pool40Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0336 : BasePool := (.leaf ⟨((4495, -1090, -5770),
    (5510, 3295, 3670), (2030, -6530, 2815)), 4, 0, 16, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0337 : BasePool := (.leaf ⟨((-1995, 1980, -6840), (6012,
    4275, -516), (3816, -5700, -2763)), 0, 3, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0338 : BasePool := (.node gPool3p40_pool40Part0336
    gPool3p40_pool40Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0339 : BasePool := (.node gPool3p40_pool40Part0335
    gPool3p40_pool40Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0340 : BasePool := (.leaf ⟨((-5185, 170, 5270),
    (-4454, -4097, -4250), (2822, -6154, 2975)), 1, 1, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0341 : BasePool := (.leaf ⟨((-1105, 2210, -6970),
    (3590, 6305, 1430), (6370, -3170, -2015)), 1, 0, 7, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0342 : BasePool := (.node gPool3p40_pool40Part0340
    gPool3p40_pool40Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0343 : BasePool := (.leaf ⟨((-4655, -5510,
    1630), (-2290, -145, -7030), (5270, -4930, -1615)), 1, 0, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0344 : BasePool := (.leaf ⟨((1105, -1330,
    -7190), (-170, 7265, -1370), (7310, 370, 1055)), 3, 0, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0345 : BasePool := (.node gPool3p40_pool40Part0343
    gPool3p40_pool40Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0346 : BasePool := (.node gPool3p40_pool40Part0342
    gPool3p40_pool40Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0347 : BasePool := (.node gPool3p40_pool40Part0339
    gPool3p40_pool40Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0348 : BasePool := (.node gPool3p40_pool40Part0332
    gPool3p40_pool40Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0349 : BasePool := (.leaf ⟨((5185, 2630, 4570), (-4930,
    145,
    5510), (1870, -6910, 1855)), 3, 0, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0350 : BasePool := (.leaf ⟨((-3695, -3430, -5410),
    (-4930,
    -2465, 4930), (-4090, 6070, -1055)), 4, 0, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0351 : BasePool := (.node gPool3p40_pool40Part0349
    gPool3p40_pool40Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0352 : BasePool := (.leaf ⟨((-6305, 3590, 1430), (2210,
    1105, 6970), (3170, 6370, -2015)), 4, 0, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0353 : BasePool := (.leaf ⟨((2975, 5950, -3230), (-6230,
    1025, -3850), (-2650, 4270, 5425)), 4, 0, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0354 : BasePool := (.node gPool3p40_pool40Part0352
    gPool3p40_pool40Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0355 : BasePool := (.node gPool3p40_pool40Part0351
    gPool3p40_pool40Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0356 : BasePool := (.leaf ⟨((2691, 6888, 0), (6888,
    -2691,
    0), (0, 0, -7395)), 0, 1, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0357 : BasePool := (.leaf ⟨((-4275, 5700, -1980), (516,
    2763, 6840), (6012, 3816, -1995)), 0, 1, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0358 : BasePool := (.node gPool3p40_pool40Part0356
    gPool3p40_pool40Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0359 : BasePool := (.leaf ⟨((6435, -3480, 1080), (-3432,
    -6525, -576), (1224, 0, -7293)), 0, 2, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0360 : BasePool := (.leaf ⟨((-1995,
    -1980, 6840), (-6012, 4275, -516), (-3816, -5700, -2763)), 0, 2, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0361 : BasePool := (.node gPool3p40_pool40Part0359
    gPool3p40_pool40Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0362 : BasePool := (.node gPool3p40_pool40Part0358
    gPool3p40_pool40Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0363 : BasePool := (.node gPool3p40_pool40Part0355
    gPool3p40_pool40Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0364 : BasePool := (.leaf ⟨((6813, 720, -2784), (1584,
    -6915, 2088), (-2400, -2520, -6525)), 0, 3, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0365 : BasePool := (.leaf ⟨((-3425, 6550, -230), (-22,
    -271,
    -7390), (-6554, -3422, 145)), 1, 1, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0366 : BasePool := (.node gPool3p40_pool40Part0364
    gPool3p40_pool40Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0367 : BasePool := (.leaf ⟨((2465, -6970, 170), (5626,
    2095,
    4318), (-4118, -1310, 6001)), 1, 2, 1, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0368 : BasePool := (.leaf ⟨((527, 7310, 986), (5410,
    -1055,
    4930), (5014, 370, -5423)), 1, 2, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0369 : BasePool := (.node gPool3p40_pool40Part0367
    gPool3p40_pool40Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0370 : BasePool := (.node gPool3p40_pool40Part0366
    gPool3p40_pool40Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0371 : BasePool := (.leaf ⟨((-2465, 6070, 3430), (986,
    3905,
    -6202), (-6902, -1610, -2111)), 1, 2, 17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0372 : BasePool := (.leaf ⟨((-5489, 4090, -2798), (502,
    -3695, -6386), (-4930, -4930, 2465)), 1, 3, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0373 : BasePool := (.node gPool3p40_pool40Part0371
    gPool3p40_pool40Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0374 : BasePool := (.leaf ⟨((5903, -2410, 3746), (-4390,
    -2095, 5570), (-754, -6670, -3103)), 1, 3, 11,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0375 : BasePool := (.leaf ⟨((2609, 6890, 638), (362, 545,
    -7366), (-6910, 2630, -145)), 1, 3, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0376 : BasePool := (.node gPool3p40_pool40Part0374
    gPool3p40_pool40Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0377 : BasePool := (.node gPool3p40_pool40Part0373
    gPool3p40_pool40Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0378 : BasePool := (.node gPool3p40_pool40Part0370
    gPool3p40_pool40Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0379 : BasePool := (.node gPool3p40_pool40Part0363
    gPool3p40_pool40Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0380 : BasePool := (.node gPool3p40_pool40Part0348
    gPool3p40_pool40Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0381 : BasePool := (.node gPool3p40_pool40Part0317
    gPool3p40_pool40Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0382 : BasePool := (.leaf ⟨((-5551, -1270, 4718), (-3718,
    -3535,
    -5326), (3170, -6370, 2015)), 1, 3, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0383 : BasePool := (.leaf ⟨((5423, -2890, -4114), (1450,
    -4895,
    5350), (-4814, -4730, -3023)), 1, 3, 16, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0384 : BasePool := (.node gPool3p40_pool40Part0382
    gPool3p40_pool40Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0385 : BasePool := (.leaf ⟨((2609, -6862, 890), (1870,
    1615, 6970), (-6662, -2234, 2305)), 1, 4, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0386 : BasePool := (.leaf ⟨((3311, 6602, -370), (4550,
    -2575,
    -5230), (-4798, 2114, -5215)), 1, 4, 16, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0387 : BasePool := (.node gPool3p40_pool40Part0385
    gPool3p40_pool40Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0388 : BasePool := (.node gPool3p40_pool40Part0384
    gPool3p40_pool40Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0389 : BasePool := (.leaf ⟨((6385, -3470, 1370),
    (3502, 6511, 170), (-1286, 502, 7265)), 2, 1, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0390 : BasePool := (.leaf ⟨((1105, -2414, 6902), (6530,
    -2815, -2030), (3290, 6398, 1711)), 2, 6, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0391 : BasePool := (.node gPool3p40_pool40Part0389
    gPool3p40_pool40Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0392 : BasePool := (.leaf ⟨((-6655, -590, 3170), (1538,
    5809, 4310), (-2834, 4538, -5105)), 3, 1, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0393 : BasePool := (.leaf ⟨((-5825, 4550, -230), (1798,
    2639,
    6670), (4186, 5198, -3185)), 3, 1, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0394 : BasePool := (.node gPool3p40_pool40Part0392
    gPool3p40_pool40Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0395 : BasePool := (.node gPool3p40_pool40Part0391
    gPool3p40_pool40Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0396 : BasePool := (.node gPool3p40_pool40Part0388
    gPool3p40_pool40Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0397 : BasePool := (.leaf ⟨((4063, -5950,
    1666), (4270, 4145, 4390), (-4466, -1450, 5713)), 3, 3, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0398 : BasePool := (.leaf ⟨((3311, 3802, -5410),
    (1670, -6335, -3430), (-6398, 314, -3695)), 3, 4, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0399 : BasePool := (.node gPool3p40_pool40Part0397
    gPool3p40_pool40Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0400 : BasePool := (.leaf ⟨((2609, 6862, -890),
    (-1870, 1615, 6970), (6662, -2234, 2305)), 4, 1, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0401 : BasePool := (.leaf ⟨((3311, -6602, 370), (-4550,
    -2575, -5230), (4798, 2114, -5215)), 4, 1, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0402 : BasePool := (.node gPool3p40_pool40Part0400
    gPool3p40_pool40Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0403 : BasePool := (.node gPool3p40_pool40Part0399
    gPool3p40_pool40Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0404 : BasePool := (.leaf ⟨((527, -7310,
    -986), (-5410, -1055, 4930), (-5014, 370, -5423)), 4, 3, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0405 : BasePool := (.leaf ⟨((2465, 6970, -170),
    (-5626, 2095, 4318), (4118, -1310, 6001)), 4, 3, 4, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0406 : BasePool := (.node gPool3p40_pool40Part0404
    gPool3p40_pool40Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0407 : BasePool := (.leaf ⟨((4971, -5472, -180),
    (5328, 4779, 1860), (-1260, -1380, 7155)), 0, 1, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0408 : BasePool := (.leaf ⟨((2305, -2210, 6670), (890,
    7055, 2030), (-6970, 170, 2465)), 1, 0, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0409 : BasePool := (.node gPool3p40_pool40Part0407
    gPool3p40_pool40Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0410 : BasePool := (.node gPool3p40_pool40Part0406
    gPool3p40_pool40Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0411 : BasePool := (.node gPool3p40_pool40Part0403
    gPool3p40_pool40Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0412 : BasePool := (.node gPool3p40_pool40Part0396
    gPool3p40_pool40Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0413 : BasePool := (.leaf ⟨((-1825, -2350, 6770), (5770,
    -4625, -50), (4250, 5270, 2975)), 1, 0, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0414 : BasePool := (.leaf ⟨((-1105, -2210, 6970), (-3590,
    6305, 1430), (-6370, -3170, -2015)), 4, 0, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0415 : BasePool := (.node gPool3p40_pool40Part0413
    gPool3p40_pool40Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0416 : BasePool := (.leaf ⟨((-435, -7380, 180), (-1044,
    -117, -7320), (7308, -456, -1035)), 0, 1, 16, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0417 : BasePool := (.leaf ⟨((-3339, 5748, 3240), (6348,
    3789, -180), (-1800, 2700, -6645)), 0, 1, 15, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0418 : BasePool := (.node gPool3p40_pool40Part0416
    gPool3p40_pool40Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0419 : BasePool := (.node gPool3p40_pool40Part0415
    gPool3p40_pool40Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0420 : BasePool := (.leaf ⟨((-1827, -1800, 6936), (-6264,
    -3075, -2448), (3480, -6480, -765)), 0, 3, 4,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0421 : BasePool := (.leaf ⟨((-4437, 5616, -1860), (0,
    -2325,
    -7020), (-5916, -4212, 1395)), 0, 4, 17, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0422 : BasePool := (.node gPool3p40_pool40Part0420
    gPool3p40_pool40Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0423 : BasePool := (.leaf ⟨((-3075, 2448, -6264), (-6480,
    765, 3480), (1800, 6936, 1827)), 0, 6, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0424 : BasePool := (.leaf ⟨((4495, 1090, 5770), (-5510,
    3295, 3670), (-2030, -6530, 2815)), 1, 0, 9, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0425 : BasePool := (.node gPool3p40_pool40Part0423
    gPool3p40_pool40Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0426 : BasePool := (.node gPool3p40_pool40Part0422
    gPool3p40_pool40Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0427 : BasePool := (.node gPool3p40_pool40Part0419
    gPool3p40_pool40Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0428 : BasePool := (.leaf ⟨((2133, -720, 7044), (3456,
    -6315, -1692), (6180, 3780, -1485)),
    0, 2, 6, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0429 : BasePool := (.leaf ⟨((-1899, -4080, -5868),
    (-2400,
    -5355, 4500), (-6732, 3060, 51)), 0, 3,
    2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0430 : BasePool := (.node gPool3p40_pool40Part0428
    gPool3p40_pool40Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0431 : BasePool := (.leaf ⟨((3213, 3060, 5916), (6516,
    -2805, -2088), (1380, 6120, -3915)), 0, 3,
    3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0432 : BasePool := (.leaf ⟨((3453, 3096, -5760), (6120,
    765,
    4080), (2304, -6672, -2205)), 0, 4, 11,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0433 : BasePool := (.node gPool3p40_pool40Part0431
    gPool3p40_pool40Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0434 : BasePool := (.node gPool3p40_pool40Part0430
    gPool3p40_pool40Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0435 : BasePool := (.leaf ⟨((-4321, 3422, -4930), (2350,
    -4625, -5270), (-5522, -4646,
    1615)), 1, 1, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0436 : BasePool := (.leaf ⟨((-1073, -5714, 4570), (-4814,
    -2927, -4790), (5510, -3670,
    -3295)), 1, 1, 11, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0437 : BasePool := (.node gPool3p40_pool40Part0435
    gPool3p40_pool40Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0438 : BasePool := (.leaf ⟨((-7135, 230, -1930), (1814,
    3425, -6298), (698,
    -6550, -3361)), 1, 2, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0439 : BasePool := (.leaf ⟨((-4625, 5770, -50), (-5626,
    -4495, 1682), (1282, 1090,
    7201)), 1, 2, 10, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0440 : BasePool := (.node gPool3p40_pool40Part0438
    gPool3p40_pool40Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0441 : BasePool := (.node gPool3p40_pool40Part0437
    gPool3p40_pool40Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0442 : BasePool := (.node gPool3p40_pool40Part0434
    gPool3p40_pool40Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0443 : BasePool := (.node gPool3p40_pool40Part0427
    gPool3p40_pool40Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0444 : BasePool := (.node gPool3p40_pool40Part0412
    gPool3p40_pool40Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0445 : BasePool := (.leaf ⟨((6239, -3970, 2),
    (3298, 5185, 4114), (-2210, -3470, 6145)), 1, 2, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0446 : BasePool := (.leaf ⟨((-401, -7190, -1682), (4682,
    1055, -5626), (5710, -1370, 4495)), 1, 3, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0447 : BasePool := (.node gPool3p40_pool40Part0445
    gPool3p40_pool40Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0448 : BasePool := (.leaf ⟨((5615, -4030, 2630), (-4786,
    -4255, 3698), (-502, -4510, -5839)), 1, 3, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0449 : BasePool := (.leaf ⟨((2785, -530, -6830), (814,
    -7295,
    898), (-6802, -1090, -2689)), 1, 3, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0450 : BasePool := (.node gPool3p40_pool40Part0448
    gPool3p40_pool40Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0451 : BasePool := (.node gPool3p40_pool40Part0447
    gPool3p40_pool40Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0452 : BasePool := (.leaf ⟨((1777, -6890, 2014),
    (6890, 1055, -2470), (2014, 2470, 6673)), 1, 3, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0453 : BasePool := (.leaf ⟨((5089, 1198, 5230), (1330,
    -7265, 370), (5198, 686, -5215)), 1, 4, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0454 : BasePool := (.node gPool3p40_pool40Part0452
    gPool3p40_pool40Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0455 : BasePool := (.leaf ⟨((-7055, 1090, 1930), (-782,
    4801, -5570), (-2074, -5518, -4465)), 1, 4, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0456 : BasePool := (.leaf ⟨((2465, 6242, -3106), (-4930,
    -769, -5458), (-4930, 3890, 3905)), 1, 6, 17, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0457 : BasePool := (.node gPool3p40_pool40Part0455
    gPool3p40_pool40Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0458 : BasePool := (.node gPool3p40_pool40Part0454
    gPool3p40_pool40Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0459 : BasePool := (.node gPool3p40_pool40Part0451
    gPool3p40_pool40Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0460 : BasePool := (.leaf ⟨((3311,
    -3802, 5410), (-1670, -6335, -3430), (6398, 314, -3695)), 2, 1, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0461 : BasePool := (.leaf ⟨((-3487,
    -2434, -6050), (-5234, 5137, 950), (3890, 4730, -4145)), 2, 4, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0462 : BasePool := (.node gPool3p40_pool40Part0460
    gPool3p40_pool40Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0463 : BasePool := (.leaf ⟨((4753,
    2446, -5110), (3746, 3647, 5230), (4250, -5950, 1105)), 2, 4, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0464 : BasePool := (.leaf ⟨((-5185, -670,
    5230), (3298, 5311, 3950), (-4114, 5102, -3425)), 2, 4, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0465 : BasePool := (.node gPool3p40_pool40Part0463
    gPool3p40_pool40Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0466 : BasePool := (.node gPool3p40_pool40Part0462
    gPool3p40_pool40Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0467 : BasePool := (.leaf ⟨((-4577, 2114, 5410), (5614,
    3377, 3430), (-1490, 6230, -3695)), 3, 1, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0468 : BasePool := (.leaf ⟨((-1393, 7150, 1274), (-6110,
    -1855, 3730), (3926, -350, 6257)), 3, 3, 10, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0469 : BasePool := (.node gPool3p40_pool40Part0467
    gPool3p40_pool40Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0470 : BasePool := (.leaf ⟨((-6049, -3590, 2282), (182,
    3745, 6374), (-4250, 5270, -2975)), 3, 3, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0471 : BasePool := (.leaf ⟨((-4607, 3026, 4930), (-926,
    -6607, 3190), (5710, 1370, 4495)), 3, 4, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0472 : BasePool := (.node gPool3p40_pool40Part0470
    gPool3p40_pool40Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0473 : BasePool := (.node gPool3p40_pool40Part0469
    gPool3p40_pool40Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0474 : BasePool := (.node gPool3p40_pool40Part0466
    gPool3p40_pool40Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0475 : BasePool := (.node gPool3p40_pool40Part0459
    gPool3p40_pool40Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0476 : BasePool := (.leaf ⟨((5551, -3718, -3170), (1270,
    -3535, 6370), (-4718, -5326,
    -2015)), 3, 4, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0477 : BasePool := (.leaf ⟨((-2239, 2602, -6550), (-7030,
    -335, 2270), (502, 6914, 2575)),
    3, 4, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0478 : BasePool := (.node gPool3p40_pool40Part0476
    gPool3p40_pool40Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0479 : BasePool := (.leaf ⟨((-6641, -1738, 2750), (-3190,
    4705, -4730), (-638, -5434,
    -4975)), 4, 1, 8, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0480 : BasePool := (.leaf ⟨((-3425, -6550, 230), (6298,
    -3361, -1930), (1814, -698,
    7135)), 4, 1, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0481 : BasePool := (.node gPool3p40_pool40Part0479
    gPool3p40_pool40Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0482 : BasePool := (.node gPool3p40_pool40Part0478
    gPool3p40_pool40Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0483 : BasePool := (.leaf ⟨((2513, 3634, -5930), (-6766,
    2737, -1190),
    (1610, 5830, 4255)), 4, 1, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0484 : BasePool := (.leaf ⟨((4913, 5434, -1010), (5066,
    -3887, 3730), (2210,
    -3170, -6305)), 4, 1, 18, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0485 : BasePool := (.node gPool3p40_pool40Part0483
    gPool3p40_pool40Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0486 : BasePool := (.leaf ⟨((-4159, -6110, 238), (2338,
    -1855, -6766),
    (5650, -3730, 2975)), 4, 2, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0487 : BasePool := (.leaf ⟨((-4961, -4930, 2402), (-898,
    -2465, -6914),
    (5410, -4930, 1055)), 4, 2, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0488 : BasePool := (.node gPool3p40_pool40Part0486
    gPool3p40_pool40Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0489 : BasePool := (.node gPool3p40_pool40Part0485
    gPool3p40_pool40Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0490 : BasePool := (.node gPool3p40_pool40Part0482
    gPool3p40_pool40Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0491 : BasePool := (.leaf ⟨((-6049, -4250, -182),
    (2282, -2975, -6374), (3590, -5270, 3745)), 4, 2, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0492 : BasePool := (.leaf ⟨((-5249, 530, -5182), (1682,
    7135, -974), (4930, -1870, -5185)), 4, 2, 8, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0493 : BasePool := (.node gPool3p40_pool40Part0491
    gPool3p40_pool40Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0494 : BasePool := (.leaf ⟨((1777, 6890, -2014),
    (-6890, 1055, -2470), (-2014, 2470, 6673)), 4, 2, 9, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0495 : BasePool := (.leaf ⟨((-1247, -3190, 6554),
    (-5770, 4495, 1090), (-4454, -4930, -3247)), 4, 2, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0496 : BasePool := (.node gPool3p40_pool40Part0494
    gPool3p40_pool40Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0497 : BasePool := (.node gPool3p40_pool40Part0493
    gPool3p40_pool40Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0498 : BasePool := (.leaf ⟨((1745,
    7030, -1490), (7174, -1615, 782), (418, -1630, -7201)), 4, 2, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0499 : BasePool := (.leaf ⟨((-5711, 4250,
    -2002), (4102, 2975, -5386), (-2290, -5270, -4655)), 4, 3, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0500 : BasePool := (.node gPool3p40_pool40Part0498
    gPool3p40_pool40Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0501 : BasePool := (.leaf ⟨((5423,
    4990, -614), (-4930, 5455, 790), (986, -170, 7327)), 4, 3, 17, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0502 : BasePool := (.leaf ⟨((335, -6230,
    3970), (4262, 3409, 4990), (-6034, 2062, 3745)), 4, 4, 8, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0503 : BasePool := (.node gPool3p40_pool40Part0501
    gPool3p40_pool40Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0504 : BasePool := (.node gPool3p40_pool40Part0500
    gPool3p40_pool40Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0505 : BasePool := (.node gPool3p40_pool40Part0497
    gPool3p40_pool40Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0506 : BasePool := (.node gPool3p40_pool40Part0490
    gPool3p40_pool40Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0507 : BasePool := (.node gPool3p40_pool40Part0475
    gPool3p40_pool40Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0508 : BasePool := (.node gPool3p40_pool40Part0444
    gPool3p40_pool40Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0509 : BasePool := (.node gPool3p40_pool40Part0381
    gPool3p40_pool40Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40Part0510 : BasePool := (.node gPool3p40_pool40Part0254
    gPool3p40_pool40Part0509)

/-- Generated certificate root. -/
noncomputable def pool40 : BasePool := gPool3p40_pool40Part0510

theorem pool40_ok : poolValid 17 29 dirs17 dirs29 pool40 = true := by
  decide +kernel

end Sun273568.Quad.Geo3
