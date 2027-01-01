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
noncomputable abbrev gPool3p40_pool40_part_0000 : BasePool := (.leaf ⟨((5133, 1044, -5220), (-4500,
    4725, -3480), (2844, 5592, 3915)), 0, 1, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0001 : BasePool := (.leaf ⟨((4275, -4500, -4020), (-5004,
    -5397,
    720), (-3372, 2304, -6165)), 0, 1, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0002 : BasePool := (.node gPool3p40_pool40_part_0000
    gPool3p40_pool40_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0003 : BasePool := (.leaf ⟨((-4149, 1860, -5832), (-5700,
    1395, 4500), (2232, 7020, 651)), 0, 2, 9, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0004 : BasePool := (.leaf ⟨((1269, -6840, -2508), (-6840,
    -1995,
    1980), (-2508, 1980, -6669)), 0, 2, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0005 : BasePool := (.node gPool3p40_pool40_part_0003
    gPool3p40_pool40_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0006 : BasePool := (.node gPool3p40_pool40_part_0002
    gPool3p40_pool40_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0007 : BasePool := (.leaf ⟨((981, 5700, 4608),
    (-7260, 1395, -180), (-1008, -4500, 5781)), 0, 2, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0008 : BasePool := (.leaf ⟨((5355, -780, 5040),
    (-1428, -7245, 396), (4896, -1260, -5397)), 0, 2, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0009 : BasePool := (.node gPool3p40_pool40_part_0007
    gPool3p40_pool40_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0010 : BasePool := (.leaf ⟨((2421, 3372,
    6120), (1428, -6579, 3060), (6840, 180, -2805)), 0, 4, 1, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0011 : BasePool := (.leaf ⟨((4149, -2232, 5700),
    (5832, -651, -4500), (1860, 7020, 1395)), 0, 4, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0012 : BasePool := (.node gPool3p40_pool40_part_0010
    gPool3p40_pool40_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0013 : BasePool := (.node gPool3p40_pool40_part_0009
    gPool3p40_pool40_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0014 : BasePool := (.node gPool3p40_pool40_part_0006
    gPool3p40_pool40_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0015 : BasePool := (.leaf ⟨((4275,
    4500, 4020), (5004, -5397, 720), (3372, 2304, -6165)), 0, 4, 9, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0016 : BasePool := (.leaf ⟨((-4275, -1836,
    -5748), (4500, 3723, -4536), (4020, -6120, -1035)), 0, 5, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0017 : BasePool := (.node gPool3p40_pool40_part_0015
    gPool3p40_pool40_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0018 : BasePool := (.leaf ⟨((1485, -684,
    -7212), (-5580, 4587, -1584), (4620, 5760, 405)), 0, 5, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0019 : BasePool := (.leaf ⟨((1245, -6840, 2520),
    (-3960, -2781, -5592), (6120, -408, -4131)), 0, 6, 15, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0020 : BasePool := (.node gPool3p40_pool40_part_0018
    gPool3p40_pool40_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0021 : BasePool := (.node gPool3p40_pool40_part_0017
    gPool3p40_pool40_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0022 : BasePool := (.leaf ⟨((5249,
    1682, -4930), (-5150, 625, -5270), (-782, 7174, 1615)), 1, 1, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0023 : BasePool := (.leaf ⟨((7295, 1010,
    -670), (-782, 799, -7310), (-926, 7282, 895)), 1, 1, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0024 : BasePool := (.node gPool3p40_pool40_part_0022
    gPool3p40_pool40_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0025 : BasePool := (.leaf ⟨((-4913, 1666,
    -5270), (4334, 5537, -2290), (3430, -4610, -4655)), 1, 1, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0026 : BasePool := (.leaf ⟨((6433, 1294,
    -3410), (1694, -7183, 470), (-3230, -1190, -6545)), 1, 1, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0027 : BasePool := (.node gPool3p40_pool40_part_0025
    gPool3p40_pool40_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0028 : BasePool := (.node gPool3p40_pool40_part_0024
    gPool3p40_pool40_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0029 : BasePool := (.node gPool3p40_pool40_part_0021
    gPool3p40_pool40_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0030 : BasePool := (.node gPool3p40_pool40_part_0014
    gPool3p40_pool40_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0031 : BasePool := (.leaf ⟨((2735, 5930, 3470), (-2378,
    4321, -5510), (-6446, 922, 3505)), 1, 1, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0032 : BasePool := (.leaf ⟨((-6991, 62, -2410), (2350,
    1825,
    -6770), (538, -7166, -1745)), 1, 1, 10, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0033 : BasePool := (.node gPool3p40_pool40_part_0031
    gPool3p40_pool40_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0034 : BasePool := (.leaf ⟨((-5713, -4234, 2030), (-2234,
    5263, 4690), (-4130, 3010, -5345)), 1, 1, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0035 : BasePool := (.leaf ⟨((4607, 926, -5710), (3026,
    -6607, 1370), (-4930, -3190, -4495)), 1, 1, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0036 : BasePool := (.node gPool3p40_pool40_part_0034
    gPool3p40_pool40_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0037 : BasePool := (.node gPool3p40_pool40_part_0033
    gPool3p40_pool40_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0038 : BasePool := (.leaf ⟨((-4207, -2650, 5474), (1910,
    -6895, -1870), (5774, 350, 4607)), 1, 2,
    4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0039 : BasePool := (.leaf ⟨((1729, 5590, 4522), (22,
    -4655,
    5746), (7190, -1330, -1105)), 1, 2, 4, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0040 : BasePool := (.node gPool3p40_pool40_part_0038
    gPool3p40_pool40_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0041 : BasePool := (.leaf ⟨((-6767, 670, -2906), (-1010,
    -7295, 670), (-2806, 1010, 6767)), 1, 2, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0042 : BasePool := (.leaf ⟨((-4079, 2410, -5678), (5878,
    -545, -4454), (-1870, -6970, -1615)), 1, 3, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0043 : BasePool := (.node gPool3p40_pool40_part_0041
    gPool3p40_pool40_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0044 : BasePool := (.node gPool3p40_pool40_part_0040
    gPool3p40_pool40_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0045 : BasePool := (.node gPool3p40_pool40_part_0037
    gPool3p40_pool40_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0046 : BasePool := (.leaf ⟨((625, -5270, -5150), (7174,
    1615, -782), (1682, -4930, 5249)),
    1, 3, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0047 : BasePool := (.leaf ⟨((3023, -5350, -4114), (4730,
    4895, -2890), (4814, -1450, 5423)), 1, 3,
    4, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0048 : BasePool := (.node gPool3p40_pool40_part_0046
    gPool3p40_pool40_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0049 : BasePool := (.leaf ⟨((-1871, 2290, 6778), (2878,
    6655, -1454), (-6550, 2270, -2575)), 1,
    3, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0050 : BasePool := (.leaf ⟨((4321, -2378, -5510), (1210,
    -6305, 3670), (-5878, -3046, -3295)), 1, 4,
    6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0051 : BasePool := (.node gPool3p40_pool40_part_0049
    gPool3p40_pool40_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0052 : BasePool := (.node gPool3p40_pool40_part_0048
    gPool3p40_pool40_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0053 : BasePool := (.leaf ⟨((-1247, -6554, 3190), (-4454,
    3247, 4930), (-5770, -1090,
    -4495)), 1, 4, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0054 : BasePool := (.leaf ⟨((383, 2606, -6910), (-1406,
    -6767, -2630), (-7250, 1450, 145)),
    1, 4, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0055 : BasePool := (.node gPool3p40_pool40_part_0053
    gPool3p40_pool40_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0056 : BasePool := (.leaf ⟨((4753, 2446, 5110), (3746,
    3647,
    -5230), (-4250, 5950, 1105)),
    1, 4, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0057 : BasePool := (.leaf ⟨((5185, -2330, -4730), (-1462,
    -7009, 1850), (-5066, -362, -5375)), 1,
    4, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0058 : BasePool := (.node gPool3p40_pool40_part_0056
    gPool3p40_pool40_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0059 : BasePool := (.node gPool3p40_pool40_part_0055
    gPool3p40_pool40_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0060 : BasePool := (.node gPool3p40_pool40_part_0052
    gPool3p40_pool40_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0061 : BasePool := (.node gPool3p40_pool40_part_0045
    gPool3p40_pool40_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0062 : BasePool := (.node gPool3p40_pool40_part_0030
    gPool3p40_pool40_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0063 : BasePool := (.leaf ⟨((-2815, -6442, 2294), (-5770,
    3569, 2942), (-3670, -670, -6385)), 1, 5, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0064 : BasePool := (.leaf ⟨((2815, -6818, 526), (6530,
    2849,
    1982), (-2030, -290, 7105)), 1, 5, 8, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0065 : BasePool := (.node gPool3p40_pool40_part_0063
    gPool3p40_pool40_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0066 : BasePool := (.leaf ⟨((6895, 2446, 1078), (-1870,
    6545,
    -2890), (-1910, 2422, 6721)), 1, 5, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0067 : BasePool := (.leaf ⟨((145, 7390, -230), (-7250,
    97,
    -1454),
    (-1450, 254, 7247)), 1, 5, 16, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0068 : BasePool := (.node gPool3p40_pool40_part_0066
    gPool3p40_pool40_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0069 : BasePool := (.node gPool3p40_pool40_part_0065
    gPool3p40_pool40_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0070 : BasePool := (.leaf ⟨((-1055, 4930, 5410), (-370,
    5423,
    -5014), (-7310, -986, -527)), 1, 6, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0071 : BasePool := (.leaf ⟨((4255, -1190, -5930), (5830,
    2737, 3634),
    (1610, -6766, 2513)), 1, 6, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0072 : BasePool := (.node gPool3p40_pool40_part_0070
    gPool3p40_pool40_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0073 : BasePool := (.leaf ⟨((5665, -2462, 4066), (-4370,
    -209, 5962),
    (-1870, -6970, -1615)), 1, 6, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0074 : BasePool := (.leaf ⟨((-175, 1406, -7258), (-3230,
    -6545, -1190),
    (-6650, 3142, 769)), 1, 6, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0075 : BasePool := (.node gPool3p40_pool40_part_0073
    gPool3p40_pool40_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0076 : BasePool := (.node gPool3p40_pool40_part_0072
    gPool3p40_pool40_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0077 : BasePool := (.node gPool3p40_pool40_part_0069
    gPool3p40_pool40_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0078 : BasePool := (.leaf ⟨((145, -3422, -6554),
    (7390, 271, 22), (230, -6550, 3425)), 1, 6, 16, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0079 : BasePool := (.leaf ⟨((3887, 5066, 3730), (5434,
    -4913, 1010), (3170, 2210, -6305)), 2, 1, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0080 : BasePool := (.node gPool3p40_pool40_part_0078
    gPool3p40_pool40_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0081 : BasePool := (.leaf ⟨((-2737, 3434, 5950),
    (-4234, -5887, 1450), (5410, -2870, 4145)), 2, 1, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0082 : BasePool := (.leaf ⟨((2095, -3890, 5930),
    (-1822, -6271, -3470), (6854, -478, -2735)), 2, 1, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0083 : BasePool := (.node gPool3p40_pool40_part_0081
    gPool3p40_pool40_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0084 : BasePool := (.node gPool3p40_pool40_part_0080
    gPool3p40_pool40_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0085 : BasePool := (.leaf ⟨((-1615,
    6830, -2330), (5678, -271, -4730), (-4454, -2822, -5185)), 2, 1, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0086 : BasePool := (.leaf ⟨((4927,
    -3470, 4286), (2690, -3505, -5930), (4814, 5510, -1073)), 2, 2, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0087 : BasePool := (.node gPool3p40_pool40_part_0085
    gPool3p40_pool40_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0088 : BasePool := (.leaf ⟨((-97,
    -3010, 6754), (-1870, 6545, 2890), (-7154, -1670, -847)), 2, 2, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0089 : BasePool := (.leaf ⟨((-3841,
    -5830, -2438), (2438, 1265, -6866), (5830, -4370, 1265)), 2, 2, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0090 : BasePool := (.node gPool3p40_pool40_part_0088
    gPool3p40_pool40_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0091 : BasePool := (.node gPool3p40_pool40_part_0087
    gPool3p40_pool40_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0092 : BasePool := (.node gPool3p40_pool40_part_0084
    gPool3p40_pool40_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0093 : BasePool := (.node gPool3p40_pool40_part_0077
    gPool3p40_pool40_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0094 : BasePool := (.leaf ⟨((-5903, 4390, -754), (-2410,
    -2095, 6670), (3746, 5570, 3103)), 2, 2,
    13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0095 : BasePool := (.leaf ⟨((2975, 3230, 5950), (3394,
    -6335, 1742), (5858, 2030, -4031)), 2, 2, 13,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0096 : BasePool := (.node gPool3p40_pool40_part_0094
    gPool3p40_pool40_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0097 : BasePool := (.leaf ⟨((-3247, 4046, -5270), (-6446,
    -497, 3590), (1610, 6170, 3745)), 2, 4,
    16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0098 : BasePool := (.leaf ⟨((1745, 6770, 2410), (1490,
    -2767, 6694), (7030, -1094, -2017)), 2, 5, 7,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0099 : BasePool := (.node gPool3p40_pool40_part_0097
    gPool3p40_pool40_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0100 : BasePool := (.node gPool3p40_pool40_part_0096
    gPool3p40_pool40_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0101 : BasePool := (.leaf ⟨((2095, -446, -7078), (-5570,
    4465, -1930), (4390, 5878, 929)),
    2, 5, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0102 : BasePool := (.leaf ⟨((1105, -3590, -6370), (-4250,
    4927, -3514), (5950, 4186, -1327)), 2, 5,
    18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0103 : BasePool := (.node gPool3p40_pool40_part_0101
    gPool3p40_pool40_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0104 : BasePool := (.leaf ⟨((2465, 2798, -6386), (-4930,
    5489, 502), (4930, 4090, 3695)), 2, 5,
    18, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0105 : BasePool := (.leaf ⟨((-5375, 4318, -2674), (-2750,
    799, 6818), (4270, 5950, 1025)), 2, 6, 2,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0106 : BasePool := (.node gPool3p40_pool40_part_0104
    gPool3p40_pool40_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0107 : BasePool := (.node gPool3p40_pool40_part_0103
    gPool3p40_pool40_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0108 : BasePool := (.node gPool3p40_pool40_part_0100
    gPool3p40_pool40_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0109 : BasePool := (.leaf ⟨((2575, 502, 6914), (-6550,
    -2239, 2602), (2270, -7030,
    -335)), 2, 6, 13, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0110 : BasePool := (.leaf ⟨((4705, 1738, -5434), (-3190,
    6641, -638), (4730, 2750, 4975)),
    2, 6, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0111 : BasePool := (.node gPool3p40_pool40_part_0109
    gPool3p40_pool40_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0112 : BasePool := (.leaf ⟨((5215, 2570, 4570), (2842,
    4031,
    -5510), (-4406, 5642, 1855)),
    3, 1, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0113 : BasePool := (.leaf ⟨((-1871, -6778, 2290), (6550,
    -2575, -2270), (2878, 1454, 6655)), 3, 1,
    6, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0114 : BasePool := (.node gPool3p40_pool40_part_0112
    gPool3p40_pool40_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0115 : BasePool := (.node gPool3p40_pool40_part_0111
    gPool3p40_pool40_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0116 : BasePool := (.leaf ⟨((-1135, 4270, 5930), (1618,
    5999, -4010), (-7126, 682,
    -1855)), 3, 1, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0117 : BasePool := (.leaf ⟨((1745, -1490, -7030), (418,
    -7201, 1630), (-7174, -782,
    -1615)), 3, 1, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0118 : BasePool := (.node gPool3p40_pool40_part_0116
    gPool3p40_pool40_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0119 : BasePool := (.leaf ⟨((719, -5258, 5150), (-170,
    -5185, -5270), (7358, 394,
    -625)), 3, 1, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0120 : BasePool := (.leaf ⟨((1297, -1654, 7090), (6154,
    4097, -170), (-3890, 5930, 2095)),
    3, 1, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0121 : BasePool := (.node gPool3p40_pool40_part_0119
    gPool3p40_pool40_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0122 : BasePool := (.node gPool3p40_pool40_part_0118
    gPool3p40_pool40_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0123 : BasePool := (.node gPool3p40_pool40_part_0115
    gPool3p40_pool40_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0124 : BasePool := (.node gPool3p40_pool40_part_0108
    gPool3p40_pool40_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0125 : BasePool := (.node gPool3p40_pool40_part_0093
    gPool3p40_pool40_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0126 : BasePool := (.node gPool3p40_pool40_part_0062
    gPool3p40_pool40_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0127 : BasePool := (.leaf ⟨((-5105, -1930, 4990),
    (-1546, 7135, 1178), (-5122, -230, -5329)), 3, 3, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0128 : BasePool := (.leaf ⟨((145, -6670, 3190), (4894,
    -2305, -5042), (5542, 2210, 4369)), 3, 3, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0129 : BasePool := (.node gPool3p40_pool40_part_0127
    gPool3p40_pool40_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0130 : BasePool := (.leaf ⟨((1343, 6970, -2074),
    (-5770, 2305, 4010), (4426, 890, 5857)), 3, 3, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0131 : BasePool := (.leaf ⟨((-5777, 2486, -3890), (986,
    -5423, -4930), (-4510, -4370, 3905)), 3, 4, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0132 : BasePool := (.node gPool3p40_pool40_part_0130
    gPool3p40_pool40_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0133 : BasePool := (.node gPool3p40_pool40_part_0129
    gPool3p40_pool40_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0134 : BasePool := (.leaf ⟨((1105, -5950,
    -4250), (-6530, -2737, 2134), (-3290, 3434, -5663)), 3, 5, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0135 : BasePool := (.leaf ⟨((-4895, 3410,
    -4370), (-2050, 4303, 5654), (5150, 4954, -1903)), 3, 5, 10, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0136 : BasePool := (.node gPool3p40_pool40_part_0134
    gPool3p40_pool40_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0137 : BasePool := (.leaf ⟨((3295,
    5510, 3670), (-4570, -1073, 5714), (4790, -4814, 2927)), 3, 6, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0138 : BasePool := (.leaf ⟨((-1855, 3730,
    6110), (-350, 6257, -3926), (-7150, -1274, -1393)), 3, 6, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0139 : BasePool := (.node gPool3p40_pool40_part_0137
    gPool3p40_pool40_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0140 : BasePool := (.node gPool3p40_pool40_part_0136
    gPool3p40_pool40_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0141 : BasePool := (.node gPool3p40_pool40_part_0133
    gPool3p40_pool40_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0142 : BasePool := (.leaf ⟨((4655, 1330, -5590), (1630,
    6593, 2926), (5510, -3074, 3857)), 3, 6, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0143 : BasePool := (.leaf ⟨((4705, -1738, 5434), (3190,
    6641, -638), (-4730, 2750, 4975)), 3, 6, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0144 : BasePool := (.node gPool3p40_pool40_part_0142
    gPool3p40_pool40_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0145 : BasePool := (.leaf ⟨((5537, 1666, -4610), (4334,
    -4913, 3430), (-2290, -5270, -4655)), 4, 1, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0146 : BasePool := (.leaf ⟨((-559, 238, -7370), (3410,
    -6545, -470), (-6538, -3434, 385)), 4, 1, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0147 : BasePool := (.node gPool3p40_pool40_part_0145
    gPool3p40_pool40_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0148 : BasePool := (.node gPool3p40_pool40_part_0144
    gPool3p40_pool40_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0149 : BasePool := (.leaf ⟨((2479, 2822, -6370), (6650,
    -2975, 1270), (-2078, -6154, -3535)), 4, 1, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0150 : BasePool := (.leaf ⟨((-3983, -94, 6230), (-1406,
    7217, -790), (-6070, -1610, -3905)), 4, 1, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0151 : BasePool := (.node gPool3p40_pool40_part_0149
    gPool3p40_pool40_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0152 : BasePool := (.leaf ⟨((-1135, 4270, -5930), (1618,
    5999, 4010), (7126, -682, -1855)), 4, 1, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0153 : BasePool := (.leaf ⟨((1903, 5654, 4370), (4954,
    -4303, 3410), (5150, 2050, -4895)), 4, 1, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0154 : BasePool := (.node gPool3p40_pool40_part_0152
    gPool3p40_pool40_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0155 : BasePool := (.node gPool3p40_pool40_part_0151
    gPool3p40_pool40_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0156 : BasePool := (.node gPool3p40_pool40_part_0148
    gPool3p40_pool40_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0157 : BasePool := (.node gPool3p40_pool40_part_0141
    gPool3p40_pool40_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0158 : BasePool := (.leaf ⟨((5423, -2486, -4370), (986,
    -5777, 4510), (-4930, -3890,
    -3905)), 4, 1, 17, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0159 : BasePool := (.leaf ⟨((-2015, 1430, -6970), (-3194,
    -6655, -442), (-6358, 2890,
    2431)), 4, 2, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0160 : BasePool := (.node gPool3p40_pool40_part_0158
    gPool3p40_pool40_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0161 : BasePool := (.leaf ⟨((3023, 5350, 4114), (-4730,
    4895, -2890), (-4814,
    -1450, 5423)), 4, 2, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0162 : BasePool := (.leaf ⟨((-1055, -370, 7310), (-6574,
    3295, -782), (-3218, -6610,
    -799)), 4, 2, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0163 : BasePool := (.node gPool3p40_pool40_part_0161
    gPool3p40_pool40_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0164 : BasePool := (.node gPool3p40_pool40_part_0160
    gPool3p40_pool40_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0165 : BasePool := (.leaf ⟨((2017, 350, 7106), (-6910,
    1855,
    1870), (-1694,
    -7150, 833)), 4, 2, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0166 : BasePool := (.leaf ⟨((4321, 5510, 2378), (-5878,
    3295, 3046), (1210, -3670,
    6305)), 4, 2, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0167 : BasePool := (.node gPool3p40_pool40_part_0165
    gPool3p40_pool40_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0168 : BasePool := (.leaf ⟨((2609, -6890, -638), (-362,
    545,
    -7366), (6910, 2630,
    -145)), 4, 2, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0169 : BasePool := (.leaf ⟨((-2785, 3430, -5930), (3674,
    -4655, -4418), (-5782, -4610, 49)),
    4, 2, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0170 : BasePool := (.node gPool3p40_pool40_part_0168
    gPool3p40_pool40_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0171 : BasePool := (.node gPool3p40_pool40_part_0167
    gPool3p40_pool40_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0172 : BasePool := (.node gPool3p40_pool40_part_0164
    gPool3p40_pool40_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0173 : BasePool := (.leaf ⟨((209, -4370, 5962), (-2462,
    -5665, -4066),
    (6970, -1870, -1615)), 4, 2, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0174 : BasePool := (.leaf ⟨((383, 6910, -2606), (7250,
    145,
    1450), (1406,
    -2630, -6767)), 4, 2, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0175 : BasePool := (.node gPool3p40_pool40_part_0173
    gPool3p40_pool40_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0176 : BasePool := (.leaf ⟨((5903, 2410, -3746), (4390,
    -2095, 5570),
    (754, -6670, -3103)), 4, 2, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0177 : BasePool := (.leaf ⟨((-1073, 7310, 314), (-7250,
    -1105, 950), (986,
    -170, 7327)), 4, 3, 2, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0178 : BasePool := (.node gPool3p40_pool40_part_0176
    gPool3p40_pool40_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0179 : BasePool := (.node gPool3p40_pool40_part_0175
    gPool3p40_pool40_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0180 : BasePool := (.leaf ⟨((7217, 1270, 994), (-1450,
    7105,
    1450),
    (-706, -1610, 7183)), 4, 3, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0181 : BasePool := (.leaf ⟨((1615, -1258, 7106), (-7030,
    -1919, 1258),
    (1630, -7030, -1615)), 4, 5, 1, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0182 : BasePool := (.node gPool3p40_pool40_part_0180
    gPool3p40_pool40_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0183 : BasePool := (.leaf ⟨((-335, 4262, -6034), (6230,
    3409, 2062),
    (3970, -4990, -3745)), 4, 5, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0184 : BasePool := (.leaf ⟨((1105, 950, 7250), (6970,
    -2353,
    -754), (2210,
    6946, -1247)), 4, 5, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0185 : BasePool := (.node gPool3p40_pool40_part_0183
    gPool3p40_pool40_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0186 : BasePool := (.node gPool3p40_pool40_part_0182
    gPool3p40_pool40_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0187 : BasePool := (.node gPool3p40_pool40_part_0179
    gPool3p40_pool40_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0188 : BasePool := (.node gPool3p40_pool40_part_0172
    gPool3p40_pool40_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0189 : BasePool := (.node gPool3p40_pool40_part_0157
    gPool3p40_pool40_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0190 : BasePool := (.leaf ⟨((-3905, -5458,
    -3106), (3890, 769, -6242), (4930, -4930, 2465)), 4, 6, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0191 : BasePool := (.leaf ⟨((7295, 814, 898),
    (-530, -2785, 6830), (1090, -6802, -2689)), 4, 6, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0192 : BasePool := (.node gPool3p40_pool40_part_0190
    gPool3p40_pool40_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0193 : BasePool := (.leaf ⟨((-435, -7308,
    1044), (5220, 435, 5220), (-5220, 1044, 5133)), 0, 6, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0194 : BasePool := (.leaf ⟨((5713, -4234, -2030),
    (4466, 5887, 290), (1450, -1450, 7105)), 3, 4, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0195 : BasePool := (.node gPool3p40_pool40_part_0193
    gPool3p40_pool40_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0196 : BasePool := (.node gPool3p40_pool40_part_0192
    gPool3p40_pool40_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0197 : BasePool := (.leaf ⟨((2465, -4930,
    4930), (6670, 145, -3190), (2030, 5510, 4495)), 2, 0, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0198 : BasePool := (.leaf ⟨((-1105, 2210, 6970),
    (5950, 4369, -442), (-4250, 5542, -2431)), 2, 6, 0, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0199 : BasePool := (.node gPool3p40_pool40_part_0197
    gPool3p40_pool40_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0200 : BasePool := (.leaf ⟨((-4097, -6154,
    -170), (-4250, 2975, -5270), (4454, -2822, -5185)), 3, 4, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0201 : BasePool := (.leaf ⟨((765, -6120, 4080),
    (-7320, -1035, -180), (720, -4020, -6165)), 0, 0, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0202 : BasePool := (.node gPool3p40_pool40_part_0200
    gPool3p40_pool40_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0203 : BasePool := (.node gPool3p40_pool40_part_0199
    gPool3p40_pool40_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0204 : BasePool := (.node gPool3p40_pool40_part_0196
    gPool3p40_pool40_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0205 : BasePool := (.leaf ⟨((-1105, -2210, -6970),
    (-3590,
    6305, -1430), (6370, 3170, -2015)), 3, 0, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0206 : BasePool := (.leaf ⟨((-7295, -1090, -530), (-1190,
    7055, 1870), (230, 1930, -7135)), 3, 0, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0207 : BasePool := (.node gPool3p40_pool40_part_0205
    gPool3p40_pool40_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0208 : BasePool := (.leaf ⟨((1485, -5580, 4620), (-684,
    4587, 5760), (-7212, -1584, 405)), 0, 4, 8, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0209 : BasePool := (.leaf ⟨((3285, 1728, 6396), (-6480,
    2325, 2700), (-1380, -6804, 2547)), 0, 6, 15, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0210 : BasePool := (.node gPool3p40_pool40_part_0208
    gPool3p40_pool40_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0211 : BasePool := (.node gPool3p40_pool40_part_0207
    gPool3p40_pool40_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0212 : BasePool := (.leaf ⟨((-6287, -3890, 166), (-3470,
    5455, -3590), (1766, -3130, -6463)), 1, 3, 11,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0213 : BasePool := (.leaf ⟨((6385, -3338, -1666), (70,
    3409,
    -6562), (3730, 5650, 2975)), 2, 6, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0214 : BasePool := (.node gPool3p40_pool40_part_0212
    gPool3p40_pool40_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0215 : BasePool := (.leaf ⟨((5521, -4570, 1822), (2822,
    5185, 4454), (-4030, -2630, 5615)), 3, 3, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0216 : BasePool := (.leaf ⟨((4591, -5770, 562), (2662,
    2735,
    6334), (-5150, -3730, 3775)), 3, 3, 9, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0217 : BasePool := (.node gPool3p40_pool40_part_0215
    gPool3p40_pool40_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0218 : BasePool := (.node gPool3p40_pool40_part_0214
    gPool3p40_pool40_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0219 : BasePool := (.node gPool3p40_pool40_part_0211
    gPool3p40_pool40_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0220 : BasePool := (.node gPool3p40_pool40_part_0204
    gPool3p40_pool40_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0221 : BasePool := (.leaf ⟨((6463, -1534, 3250), (-2834,
    1937, 6550), (-2210, -6970,
    1105)), 3, 4, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0222 : BasePool := (.leaf ⟨((-4145, -4390, 4270), (6118,
    -3199, 2650), (274, 5018, 5425)),
    3, 4, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0223 : BasePool := (.node gPool3p40_pool40_part_0221
    gPool3p40_pool40_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0224 : BasePool := (.leaf ⟨((-1969, -6158, 3590), (6530,
    -65, 3470), (-2858, 4094, 5455)),
    3, 4, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0225 : BasePool := (.leaf ⟨((-7327, 170, -986), (986,
    2465,
    -6902), (170, -6970, -2465)), 2, 2, 0,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0226 : BasePool := (.node gPool3p40_pool40_part_0224
    gPool3p40_pool40_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0227 : BasePool := (.node gPool3p40_pool40_part_0223
    gPool3p40_pool40_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0228 : BasePool := (.leaf ⟨((4365, -3780, 4620), (-4620,
    1485, 5580), (-3780, -6180, -1485)),
    0, 0, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0229 : BasePool := (.leaf ⟨((1745, -7030, 1490), (3970,
    -335, -6230), (5990, 2270, 3695)), 1, 0, 9,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0230 : BasePool := (.node gPool3p40_pool40_part_0228
    gPool3p40_pool40_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0231 : BasePool := (.leaf ⟨((2975, -5950, 3230), (6230,
    1025, -3850), (2650, 4270, 5425)), 1, 0, 16,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0232 : BasePool := (.leaf ⟨((4971, 5472, 180), (-5328,
    4779,
    1860), (1260, -1380, 7155)), 0, 4, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0233 : BasePool := (.node gPool3p40_pool40_part_0231
    gPool3p40_pool40_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0234 : BasePool := (.node gPool3p40_pool40_part_0230
    gPool3p40_pool40_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0235 : BasePool := (.node gPool3p40_pool40_part_0227
    gPool3p40_pool40_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0236 : BasePool := (.leaf ⟨((405, 3540, 6480), (-4236,
    5427,
    -2700), (-6048, -3564, 2325)),
    0, 1, 10, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0237 : BasePool := (.leaf ⟨((1343, -6970, -2074), (-7174,
    -1615, 782), (-1190, 1870, -7055)), 1,
    3, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0238 : BasePool := (.node gPool3p40_pool40_part_0236
    gPool3p40_pool40_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0239 : BasePool := (.leaf ⟨((-7055, -1190, -1870),
    (-2074,
    1343, 6970), (-782, 7174, -1615)),
    2, 1, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0240 : BasePool := (.leaf ⟨((-1055, 4930, 5410), (6070,
    -2465, 3430), (4090, 4930, -3695)), 1, 0,
    2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0241 : BasePool := (.node gPool3p40_pool40_part_0239
    gPool3p40_pool40_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0242 : BasePool := (.node gPool3p40_pool40_part_0238
    gPool3p40_pool40_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0243 : BasePool := (.leaf ⟨((4465, 1930, -5570), (3170,
    5105, 4310), (4970, -4990, 2255)),
    1, 0, 16, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0244 : BasePool := (.leaf ⟨((145, -7390, -230), (-3190,
    145,
    -6670), (6670, 230, -3185)), 3, 0,
    10, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0245 : BasePool := (.node gPool3p40_pool40_part_0243
    gPool3p40_pool40_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0246 : BasePool := (.leaf ⟨((-3075, 6480, 1800), (5328,
    3555, -3696), (-4104, -240, -6147)), 0,
    2, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0247 : BasePool := (.leaf ⟨((-435, 7380, -180), (1044,
    -117,
    -7320), (-7308, -456, -1035)), 0, 4, 9,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0248 : BasePool := (.node gPool3p40_pool40_part_0246
    gPool3p40_pool40_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0249 : BasePool := (.node gPool3p40_pool40_part_0245
    gPool3p40_pool40_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0250 : BasePool := (.node gPool3p40_pool40_part_0242
    gPool3p40_pool40_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0251 : BasePool := (.node gPool3p40_pool40_part_0235
    gPool3p40_pool40_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0252 : BasePool := (.node gPool3p40_pool40_part_0220
    gPool3p40_pool40_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0253 : BasePool := (.node gPool3p40_pool40_part_0189
    gPool3p40_pool40_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0254 : BasePool := (.node gPool3p40_pool40_part_0126
    gPool3p40_pool40_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0255 : BasePool := (.leaf ⟨((-5215, 3230, 4130),
    (4978, 4879, 2470), (-1646, 4522, -5615)), 1, 1, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0256 : BasePool := (.leaf ⟨((4655, 5270, -2290), (5386,
    -2975, 4102), (2002, -4250, -5711)), 1, 3, 3, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0257 : BasePool := (.node gPool3p40_pool40_part_0255
    gPool3p40_pool40_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0258 : BasePool := (.leaf ⟨((7009, -2330, -362),
    (-1462, -5185, 5066), (-1850, -4730, -5375)), 1, 3, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0259 : BasePool := (.leaf ⟨((5423, 614, 4990), (986,
    -7327, -170), (4930, 790, -5455)), 2, 1, 17, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0260 : BasePool := (.node gPool3p40_pool40_part_0258
    gPool3p40_pool40_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0261 : BasePool := (.node gPool3p40_pool40_part_0257
    gPool3p40_pool40_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0262 : BasePool := (.leaf ⟨((-5423, 4930, 986),
    (-2270, -3695, 5990), (4486, 4090, 4223)), 2, 2, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0263 : BasePool := (.leaf ⟨((-3551, -3782, 5270), (5270,
    -5185, -170), (3782, 3674, 5185)), 2, 4, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0264 : BasePool := (.node gPool3p40_pool40_part_0262
    gPool3p40_pool40_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0265 : BasePool := (.leaf ⟨((-1919, 7058, 1090), (-3470,
    65, -6530), (-6242, -2206, 3295)), 3, 1, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0266 : BasePool := (.leaf ⟨((2975, -4250, 5270), (-4102,
    -5711,
    -2290), (5386, -2002, -4655)), 3, 1, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0267 : BasePool := (.node gPool3p40_pool40_part_0265
    gPool3p40_pool40_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0268 : BasePool := (.node gPool3p40_pool40_part_0264
    gPool3p40_pool40_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0269 : BasePool := (.node gPool3p40_pool40_part_0261
    gPool3p40_pool40_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0270 : BasePool := (.leaf ⟨((2015, 6370,
    3170), (3038, 2209, -6370), (-6434, 3038, -2015)), 3, 1, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0271 : BasePool := (.leaf ⟨((-145, 5510, 4930),
    (-3190, -4495, 4930), (6670, -2030, 2465)), 2, 0, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0272 : BasePool := (.node gPool3p40_pool40_part_0270
    gPool3p40_pool40_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0273 : BasePool := (.leaf ⟨((-1105, -2210,
    -6970), (-5950, 4369, -442), (4250, 5542, -2431)), 3, 6, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0274 : BasePool := (.leaf ⟨((-1073, -986,
    -7250), (-4814, -5423, 1450), (-5510, 4930, 145)), 1, 4, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0275 : BasePool := (.node gPool3p40_pool40_part_0273
    gPool3p40_pool40_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0276 : BasePool := (.node gPool3p40_pool40_part_0272
    gPool3p40_pool40_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0277 : BasePool := (.leaf ⟨((6315, 720, -3780), (720,
    6915,
    2520), (3780, -2520, 5835)), 0, 0, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0278 : BasePool := (.leaf ⟨((4437,
    0, -5916), (-5616, -2325, -4212), (-1860, 7020, -1395)), 0, 3, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0279 : BasePool := (.node gPool3p40_pool40_part_0277
    gPool3p40_pool40_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0280 : BasePool := (.leaf ⟨((2805,
    6732, -1224), (180, -1395, -7260), (-6840, 2724, -693)), 0, 5, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0281 : BasePool := (.leaf ⟨((435, 4572,
    5796), (5220, 3915, -3480), (-5220, 4296, -2997)), 0, 5, 8, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0282 : BasePool := (.node gPool3p40_pool40_part_0280
    gPool3p40_pool40_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0283 : BasePool := (.node gPool3p40_pool40_part_0279
    gPool3p40_pool40_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0284 : BasePool := (.node gPool3p40_pool40_part_0276
    gPool3p40_pool40_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0285 : BasePool := (.node gPool3p40_pool40_part_0269
    gPool3p40_pool40_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0286 : BasePool := (.leaf ⟨((-895, -3850, -6250), (1150,
    6145, -3950), (7250, -1450, -145)), 1, 0, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0287 : BasePool := (.leaf ⟨((3505, -530, -6490), (5930,
    -2785, 3430), (-2690, -6830, -895)), 2, 0, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0288 : BasePool := (.node gPool3p40_pool40_part_0286
    gPool3p40_pool40_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0289 : BasePool := (.leaf ⟨((-3295, 370, 6610), (4570,
    -5215, 2570), (4790, 5230, 2095)), 4, 0, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0290 : BasePool := (.leaf ⟨((-2975, 5650, 3730), (5270,
    -625, 5150), (4250, 4730, -3775)), 1, 0, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0291 : BasePool := (.node gPool3p40_pool40_part_0289
    gPool3p40_pool40_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0292 : BasePool := (.node gPool3p40_pool40_part_0288
    gPool3p40_pool40_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0293 : BasePool := (.leaf ⟨((2465, -170, -6970), (-6670,
    2095, -2410), (2030, 7090, 545)), 3, 0, 8,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0294 : BasePool := (.leaf ⟨((-1245, -6120, 3960), (-7272,
    765, -1104), (504, -4080, -6147)), 0, 3, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0295 : BasePool := (.node gPool3p40_pool40_part_0293
    gPool3p40_pool40_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0296 : BasePool := (.leaf ⟨((769, -1190, 7258), (3142,
    -6545, -1406), (6650, 3230, -175)), 1, 3, 3, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0297 : BasePool := (.leaf ⟨((4321, -5510, -2378), (5878,
    3295, 3046), (-1210, -3670, 6305)), 1, 3, 7, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0298 : BasePool := (.node gPool3p40_pool40_part_0296
    gPool3p40_pool40_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0299 : BasePool := (.node gPool3p40_pool40_part_0295
    gPool3p40_pool40_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0300 : BasePool := (.node gPool3p40_pool40_part_0292
    gPool3p40_pool40_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0301 : BasePool := (.leaf ⟨((-3103, -5146, 4310), (-6554,
    1297, -3170), (1450, -5150,
    -5105)), 1, 4, 16, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0302 : BasePool := (.leaf ⟨((-145, 590, 7370), (-7250,
    -1457, -26), (1450, -7226, 607)),
    1, 5, 10, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0303 : BasePool := (.node gPool3p40_pool40_part_0301
    gPool3p40_pool40_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0304 : BasePool := (.leaf ⟨((-2255, 1870, 6790), (-4990,
    4607, -2926), (-4970, -5474,
    -143)), 1, 6, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0305 : BasePool := (.leaf ⟨((-1327, 4886, -5390), (-6986,
    673, 2330), (2030, 5510, 4495)),
    2, 4, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0306 : BasePool := (.node gPool3p40_pool40_part_0304
    gPool3p40_pool40_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0307 : BasePool := (.node gPool3p40_pool40_part_0303
    gPool3p40_pool40_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0308 : BasePool := (.leaf ⟨((1055, 6110, 4030), (-2158,
    -3631, 6070), (6994, -2042,
    1265)), 2, 4, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0309 : BasePool := (.leaf ⟨((6145, -2210, 3470), (3950,
    4913, -3866), (-1150, 5066, 5263)),
    2, 5, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0310 : BasePool := (.node gPool3p40_pool40_part_0308
    gPool3p40_pool40_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0311 : BasePool := (.leaf ⟨((1025, 6818, 2674), (-5950,
    -799, 4318), (4270, -2750, 5375)),
    2, 5, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0312 : BasePool := (.leaf ⟨((-4415, -4642, 3694), (-1870,
    -3281, -6358), (5630, -4730, 785)), 3,
    5, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0313 : BasePool := (.node gPool3p40_pool40_part_0311
    gPool3p40_pool40_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0314 : BasePool := (.node gPool3p40_pool40_part_0310
    gPool3p40_pool40_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0315 : BasePool := (.node gPool3p40_pool40_part_0307
    gPool3p40_pool40_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0316 : BasePool := (.node gPool3p40_pool40_part_0300
    gPool3p40_pool40_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0317 : BasePool := (.node gPool3p40_pool40_part_0285
    gPool3p40_pool40_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0318 : BasePool := (.leaf ⟨((-4895, -5542, 106), (2890,
    -2431,
    6358), (-4730, 4250, 3775)), 3, 6, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0319 : BasePool := (.leaf ⟨((-5455, -4418, -2326),
    (-3890,
    1601, 6082),
    (-3130, 5710, -3505)), 3, 6, 11, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0320 : BasePool := (.node gPool3p40_pool40_part_0318
    gPool3p40_pool40_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0321 : BasePool := (.leaf ⟨((-1265, 2042, -6994), (6070,
    -3631,
    -2158), (-4030, -6110, -1055)), 4, 5, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0322 : BasePool := (.leaf ⟨((-2255, -1870, -6790), (4990,
    4607,
    -2926), (4970, -5474, -143)), 4, 6, 2, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0323 : BasePool := (.node gPool3p40_pool40_part_0321
    gPool3p40_pool40_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0324 : BasePool := (.node gPool3p40_pool40_part_0320
    gPool3p40_pool40_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0325 : BasePool := (.leaf ⟨((-5345, -4438, 2534),
    (5110, -4591, 2738), (-70, 3730, 6385)), 4, 6, 7, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0326 : BasePool := (.leaf ⟨((-2737, 5950, -3434), (6766,
    2975, -238), (1190, -3230, -6545)), 4, 3, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0327 : BasePool := (.node gPool3p40_pool40_part_0325
    gPool3p40_pool40_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0328 : BasePool := (.leaf ⟨((-6645, 3240, -180), (1080,
    2595, 6840), (3060, 6120, -2805)), 0, 0, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0329 : BasePool := (.leaf ⟨((-4097, 2210, -5746), (-5746,
    1105,
    4522), (2210, 6970, 1105)), 4, 2, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0330 : BasePool := (.node gPool3p40_pool40_part_0328
    gPool3p40_pool40_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0331 : BasePool := (.node gPool3p40_pool40_part_0327
    gPool3p40_pool40_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0332 : BasePool := (.node gPool3p40_pool40_part_0324
    gPool3p40_pool40_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0333 : BasePool := (.leaf ⟨((5455, 170, -4990),
    (3470, 5185, 3970), (3590, -5270, 3745)), 4, 0, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0334 : BasePool := (.leaf ⟨((-3295, -6530, 1090), (-3670,
    2815, 5770), (-5510, 2030, -4495)), 4, 0, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0335 : BasePool := (.node gPool3p40_pool40_part_0333
    gPool3p40_pool40_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0336 : BasePool := (.leaf ⟨((4495, -1090, -5770),
    (5510, 3295, 3670), (2030, -6530, 2815)), 4, 0, 16, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0337 : BasePool := (.leaf ⟨((-1995, 1980, -6840), (6012,
    4275, -516), (3816, -5700, -2763)), 0, 3, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0338 : BasePool := (.node gPool3p40_pool40_part_0336
    gPool3p40_pool40_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0339 : BasePool := (.node gPool3p40_pool40_part_0335
    gPool3p40_pool40_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0340 : BasePool := (.leaf ⟨((-5185, 170, 5270),
    (-4454, -4097, -4250), (2822, -6154, 2975)), 1, 1, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0341 : BasePool := (.leaf ⟨((-1105, 2210, -6970),
    (3590, 6305, 1430), (6370, -3170, -2015)), 1, 0, 7, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0342 : BasePool := (.node gPool3p40_pool40_part_0340
    gPool3p40_pool40_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0343 : BasePool := (.leaf ⟨((-4655, -5510,
    1630), (-2290, -145, -7030), (5270, -4930, -1615)), 1, 0, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0344 : BasePool := (.leaf ⟨((1105, -1330,
    -7190), (-170, 7265, -1370), (7310, 370, 1055)), 3, 0, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0345 : BasePool := (.node gPool3p40_pool40_part_0343
    gPool3p40_pool40_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0346 : BasePool := (.node gPool3p40_pool40_part_0342
    gPool3p40_pool40_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0347 : BasePool := (.node gPool3p40_pool40_part_0339
    gPool3p40_pool40_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0348 : BasePool := (.node gPool3p40_pool40_part_0332
    gPool3p40_pool40_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0349 : BasePool := (.leaf ⟨((5185, 2630, 4570), (-4930,
    145,
    5510), (1870, -6910, 1855)), 3, 0, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0350 : BasePool := (.leaf ⟨((-3695, -3430, -5410),
    (-4930,
    -2465, 4930), (-4090, 6070, -1055)), 4, 0, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0351 : BasePool := (.node gPool3p40_pool40_part_0349
    gPool3p40_pool40_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0352 : BasePool := (.leaf ⟨((-6305, 3590, 1430), (2210,
    1105, 6970), (3170, 6370, -2015)), 4, 0, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0353 : BasePool := (.leaf ⟨((2975, 5950, -3230), (-6230,
    1025, -3850), (-2650, 4270, 5425)), 4, 0, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0354 : BasePool := (.node gPool3p40_pool40_part_0352
    gPool3p40_pool40_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0355 : BasePool := (.node gPool3p40_pool40_part_0351
    gPool3p40_pool40_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0356 : BasePool := (.leaf ⟨((2691, 6888, 0), (6888,
    -2691,
    0), (0, 0, -7395)), 0, 1, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0357 : BasePool := (.leaf ⟨((-4275, 5700, -1980), (516,
    2763, 6840), (6012, 3816, -1995)), 0, 1, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0358 : BasePool := (.node gPool3p40_pool40_part_0356
    gPool3p40_pool40_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0359 : BasePool := (.leaf ⟨((6435, -3480, 1080), (-3432,
    -6525, -576), (1224, 0, -7293)), 0, 2, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0360 : BasePool := (.leaf ⟨((-1995,
    -1980, 6840), (-6012, 4275, -516), (-3816, -5700, -2763)), 0, 2, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0361 : BasePool := (.node gPool3p40_pool40_part_0359
    gPool3p40_pool40_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0362 : BasePool := (.node gPool3p40_pool40_part_0358
    gPool3p40_pool40_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0363 : BasePool := (.node gPool3p40_pool40_part_0355
    gPool3p40_pool40_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0364 : BasePool := (.leaf ⟨((6813, 720, -2784), (1584,
    -6915, 2088), (-2400, -2520, -6525)), 0, 3, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0365 : BasePool := (.leaf ⟨((-3425, 6550, -230), (-22,
    -271,
    -7390), (-6554, -3422, 145)), 1, 1, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0366 : BasePool := (.node gPool3p40_pool40_part_0364
    gPool3p40_pool40_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0367 : BasePool := (.leaf ⟨((2465, -6970, 170), (5626,
    2095,
    4318), (-4118, -1310, 6001)), 1, 2, 1, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0368 : BasePool := (.leaf ⟨((527, 7310, 986), (5410,
    -1055,
    4930), (5014, 370, -5423)), 1, 2, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0369 : BasePool := (.node gPool3p40_pool40_part_0367
    gPool3p40_pool40_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0370 : BasePool := (.node gPool3p40_pool40_part_0366
    gPool3p40_pool40_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0371 : BasePool := (.leaf ⟨((-2465, 6070, 3430), (986,
    3905,
    -6202), (-6902, -1610, -2111)), 1, 2, 17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0372 : BasePool := (.leaf ⟨((-5489, 4090, -2798), (502,
    -3695, -6386), (-4930, -4930, 2465)), 1, 3, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0373 : BasePool := (.node gPool3p40_pool40_part_0371
    gPool3p40_pool40_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0374 : BasePool := (.leaf ⟨((5903, -2410, 3746), (-4390,
    -2095, 5570), (-754, -6670, -3103)), 1, 3, 11,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0375 : BasePool := (.leaf ⟨((2609, 6890, 638), (362, 545,
    -7366), (-6910, 2630, -145)), 1, 3, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0376 : BasePool := (.node gPool3p40_pool40_part_0374
    gPool3p40_pool40_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0377 : BasePool := (.node gPool3p40_pool40_part_0373
    gPool3p40_pool40_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0378 : BasePool := (.node gPool3p40_pool40_part_0370
    gPool3p40_pool40_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0379 : BasePool := (.node gPool3p40_pool40_part_0363
    gPool3p40_pool40_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0380 : BasePool := (.node gPool3p40_pool40_part_0348
    gPool3p40_pool40_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0381 : BasePool := (.node gPool3p40_pool40_part_0317
    gPool3p40_pool40_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0382 : BasePool := (.leaf ⟨((-5551, -1270, 4718), (-3718,
    -3535,
    -5326), (3170, -6370, 2015)), 1, 3, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0383 : BasePool := (.leaf ⟨((5423, -2890, -4114), (1450,
    -4895,
    5350), (-4814, -4730, -3023)), 1, 3, 16, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0384 : BasePool := (.node gPool3p40_pool40_part_0382
    gPool3p40_pool40_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0385 : BasePool := (.leaf ⟨((2609, -6862, 890), (1870,
    1615, 6970), (-6662, -2234, 2305)), 1, 4, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0386 : BasePool := (.leaf ⟨((3311, 6602, -370), (4550,
    -2575,
    -5230), (-4798, 2114, -5215)), 1, 4, 16, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0387 : BasePool := (.node gPool3p40_pool40_part_0385
    gPool3p40_pool40_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0388 : BasePool := (.node gPool3p40_pool40_part_0384
    gPool3p40_pool40_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0389 : BasePool := (.leaf ⟨((6385, -3470, 1370),
    (3502, 6511, 170), (-1286, 502, 7265)), 2, 1, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0390 : BasePool := (.leaf ⟨((1105, -2414, 6902), (6530,
    -2815, -2030), (3290, 6398, 1711)), 2, 6, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0391 : BasePool := (.node gPool3p40_pool40_part_0389
    gPool3p40_pool40_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0392 : BasePool := (.leaf ⟨((-6655, -590, 3170), (1538,
    5809, 4310), (-2834, 4538, -5105)), 3, 1, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0393 : BasePool := (.leaf ⟨((-5825, 4550, -230), (1798,
    2639,
    6670), (4186, 5198, -3185)), 3, 1, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0394 : BasePool := (.node gPool3p40_pool40_part_0392
    gPool3p40_pool40_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0395 : BasePool := (.node gPool3p40_pool40_part_0391
    gPool3p40_pool40_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0396 : BasePool := (.node gPool3p40_pool40_part_0388
    gPool3p40_pool40_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0397 : BasePool := (.leaf ⟨((4063, -5950,
    1666), (4270, 4145, 4390), (-4466, -1450, 5713)), 3, 3, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0398 : BasePool := (.leaf ⟨((3311, 3802, -5410),
    (1670, -6335, -3430), (-6398, 314, -3695)), 3, 4, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0399 : BasePool := (.node gPool3p40_pool40_part_0397
    gPool3p40_pool40_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0400 : BasePool := (.leaf ⟨((2609, 6862, -890),
    (-1870, 1615, 6970), (6662, -2234, 2305)), 4, 1, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0401 : BasePool := (.leaf ⟨((3311, -6602, 370), (-4550,
    -2575, -5230), (4798, 2114, -5215)), 4, 1, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0402 : BasePool := (.node gPool3p40_pool40_part_0400
    gPool3p40_pool40_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0403 : BasePool := (.node gPool3p40_pool40_part_0399
    gPool3p40_pool40_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0404 : BasePool := (.leaf ⟨((527, -7310,
    -986), (-5410, -1055, 4930), (-5014, 370, -5423)), 4, 3, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0405 : BasePool := (.leaf ⟨((2465, 6970, -170),
    (-5626, 2095, 4318), (4118, -1310, 6001)), 4, 3, 4, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0406 : BasePool := (.node gPool3p40_pool40_part_0404
    gPool3p40_pool40_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0407 : BasePool := (.leaf ⟨((4971, -5472, -180),
    (5328, 4779, 1860), (-1260, -1380, 7155)), 0, 1, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0408 : BasePool := (.leaf ⟨((2305, -2210, 6670), (890,
    7055, 2030), (-6970, 170, 2465)), 1, 0, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0409 : BasePool := (.node gPool3p40_pool40_part_0407
    gPool3p40_pool40_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0410 : BasePool := (.node gPool3p40_pool40_part_0406
    gPool3p40_pool40_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0411 : BasePool := (.node gPool3p40_pool40_part_0403
    gPool3p40_pool40_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0412 : BasePool := (.node gPool3p40_pool40_part_0396
    gPool3p40_pool40_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0413 : BasePool := (.leaf ⟨((-1825, -2350, 6770), (5770,
    -4625, -50), (4250, 5270, 2975)), 1, 0, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0414 : BasePool := (.leaf ⟨((-1105, -2210, 6970), (-3590,
    6305, 1430), (-6370, -3170, -2015)), 4, 0, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0415 : BasePool := (.node gPool3p40_pool40_part_0413
    gPool3p40_pool40_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0416 : BasePool := (.leaf ⟨((-435, -7380, 180), (-1044,
    -117, -7320), (7308, -456, -1035)), 0, 1, 16, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0417 : BasePool := (.leaf ⟨((-3339, 5748, 3240), (6348,
    3789, -180), (-1800, 2700, -6645)), 0, 1, 15, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0418 : BasePool := (.node gPool3p40_pool40_part_0416
    gPool3p40_pool40_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0419 : BasePool := (.node gPool3p40_pool40_part_0415
    gPool3p40_pool40_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0420 : BasePool := (.leaf ⟨((-1827, -1800, 6936), (-6264,
    -3075, -2448), (3480, -6480, -765)), 0, 3, 4,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0421 : BasePool := (.leaf ⟨((-4437, 5616, -1860), (0,
    -2325,
    -7020), (-5916, -4212, 1395)), 0, 4, 17, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0422 : BasePool := (.node gPool3p40_pool40_part_0420
    gPool3p40_pool40_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0423 : BasePool := (.leaf ⟨((-3075, 2448, -6264), (-6480,
    765, 3480), (1800, 6936, 1827)), 0, 6, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0424 : BasePool := (.leaf ⟨((4495, 1090, 5770), (-5510,
    3295, 3670), (-2030, -6530, 2815)), 1, 0, 9, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0425 : BasePool := (.node gPool3p40_pool40_part_0423
    gPool3p40_pool40_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0426 : BasePool := (.node gPool3p40_pool40_part_0422
    gPool3p40_pool40_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0427 : BasePool := (.node gPool3p40_pool40_part_0419
    gPool3p40_pool40_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0428 : BasePool := (.leaf ⟨((2133, -720, 7044), (3456,
    -6315, -1692), (6180, 3780, -1485)),
    0, 2, 6, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0429 : BasePool := (.leaf ⟨((-1899, -4080, -5868),
    (-2400,
    -5355, 4500), (-6732, 3060, 51)), 0, 3,
    2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0430 : BasePool := (.node gPool3p40_pool40_part_0428
    gPool3p40_pool40_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0431 : BasePool := (.leaf ⟨((3213, 3060, 5916), (6516,
    -2805, -2088), (1380, 6120, -3915)), 0, 3,
    3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0432 : BasePool := (.leaf ⟨((3453, 3096, -5760), (6120,
    765,
    4080), (2304, -6672, -2205)), 0, 4, 11,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0433 : BasePool := (.node gPool3p40_pool40_part_0431
    gPool3p40_pool40_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0434 : BasePool := (.node gPool3p40_pool40_part_0430
    gPool3p40_pool40_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0435 : BasePool := (.leaf ⟨((-4321, 3422, -4930), (2350,
    -4625, -5270), (-5522, -4646,
    1615)), 1, 1, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0436 : BasePool := (.leaf ⟨((-1073, -5714, 4570), (-4814,
    -2927, -4790), (5510, -3670,
    -3295)), 1, 1, 11, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0437 : BasePool := (.node gPool3p40_pool40_part_0435
    gPool3p40_pool40_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0438 : BasePool := (.leaf ⟨((-7135, 230, -1930), (1814,
    3425, -6298), (698,
    -6550, -3361)), 1, 2, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0439 : BasePool := (.leaf ⟨((-4625, 5770, -50), (-5626,
    -4495, 1682), (1282, 1090,
    7201)), 1, 2, 10, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0440 : BasePool := (.node gPool3p40_pool40_part_0438
    gPool3p40_pool40_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0441 : BasePool := (.node gPool3p40_pool40_part_0437
    gPool3p40_pool40_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0442 : BasePool := (.node gPool3p40_pool40_part_0434
    gPool3p40_pool40_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0443 : BasePool := (.node gPool3p40_pool40_part_0427
    gPool3p40_pool40_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0444 : BasePool := (.node gPool3p40_pool40_part_0412
    gPool3p40_pool40_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0445 : BasePool := (.leaf ⟨((6239, -3970, 2),
    (3298, 5185, 4114), (-2210, -3470, 6145)), 1, 2, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0446 : BasePool := (.leaf ⟨((-401, -7190, -1682), (4682,
    1055, -5626), (5710, -1370, 4495)), 1, 3, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0447 : BasePool := (.node gPool3p40_pool40_part_0445
    gPool3p40_pool40_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0448 : BasePool := (.leaf ⟨((5615, -4030, 2630), (-4786,
    -4255, 3698), (-502, -4510, -5839)), 1, 3, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0449 : BasePool := (.leaf ⟨((2785, -530, -6830), (814,
    -7295,
    898), (-6802, -1090, -2689)), 1, 3, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0450 : BasePool := (.node gPool3p40_pool40_part_0448
    gPool3p40_pool40_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0451 : BasePool := (.node gPool3p40_pool40_part_0447
    gPool3p40_pool40_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0452 : BasePool := (.leaf ⟨((1777, -6890, 2014),
    (6890, 1055, -2470), (2014, 2470, 6673)), 1, 3, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0453 : BasePool := (.leaf ⟨((5089, 1198, 5230), (1330,
    -7265, 370), (5198, 686, -5215)), 1, 4, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0454 : BasePool := (.node gPool3p40_pool40_part_0452
    gPool3p40_pool40_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0455 : BasePool := (.leaf ⟨((-7055, 1090, 1930), (-782,
    4801, -5570), (-2074, -5518, -4465)), 1, 4, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0456 : BasePool := (.leaf ⟨((2465, 6242, -3106), (-4930,
    -769, -5458), (-4930, 3890, 3905)), 1, 6, 17, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0457 : BasePool := (.node gPool3p40_pool40_part_0455
    gPool3p40_pool40_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0458 : BasePool := (.node gPool3p40_pool40_part_0454
    gPool3p40_pool40_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0459 : BasePool := (.node gPool3p40_pool40_part_0451
    gPool3p40_pool40_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0460 : BasePool := (.leaf ⟨((3311,
    -3802, 5410), (-1670, -6335, -3430), (6398, 314, -3695)), 2, 1, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0461 : BasePool := (.leaf ⟨((-3487,
    -2434, -6050), (-5234, 5137, 950), (3890, 4730, -4145)), 2, 4, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0462 : BasePool := (.node gPool3p40_pool40_part_0460
    gPool3p40_pool40_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0463 : BasePool := (.leaf ⟨((4753,
    2446, -5110), (3746, 3647, 5230), (4250, -5950, 1105)), 2, 4, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0464 : BasePool := (.leaf ⟨((-5185, -670,
    5230), (3298, 5311, 3950), (-4114, 5102, -3425)), 2, 4, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0465 : BasePool := (.node gPool3p40_pool40_part_0463
    gPool3p40_pool40_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0466 : BasePool := (.node gPool3p40_pool40_part_0462
    gPool3p40_pool40_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0467 : BasePool := (.leaf ⟨((-4577, 2114, 5410), (5614,
    3377, 3430), (-1490, 6230, -3695)), 3, 1, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0468 : BasePool := (.leaf ⟨((-1393, 7150, 1274), (-6110,
    -1855, 3730), (3926, -350, 6257)), 3, 3, 10, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0469 : BasePool := (.node gPool3p40_pool40_part_0467
    gPool3p40_pool40_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0470 : BasePool := (.leaf ⟨((-6049, -3590, 2282), (182,
    3745, 6374), (-4250, 5270, -2975)), 3, 3, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0471 : BasePool := (.leaf ⟨((-4607, 3026, 4930), (-926,
    -6607, 3190), (5710, 1370, 4495)), 3, 4, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0472 : BasePool := (.node gPool3p40_pool40_part_0470
    gPool3p40_pool40_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0473 : BasePool := (.node gPool3p40_pool40_part_0469
    gPool3p40_pool40_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0474 : BasePool := (.node gPool3p40_pool40_part_0466
    gPool3p40_pool40_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0475 : BasePool := (.node gPool3p40_pool40_part_0459
    gPool3p40_pool40_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0476 : BasePool := (.leaf ⟨((5551, -3718, -3170), (1270,
    -3535, 6370), (-4718, -5326,
    -2015)), 3, 4, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0477 : BasePool := (.leaf ⟨((-2239, 2602, -6550), (-7030,
    -335, 2270), (502, 6914, 2575)),
    3, 4, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0478 : BasePool := (.node gPool3p40_pool40_part_0476
    gPool3p40_pool40_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0479 : BasePool := (.leaf ⟨((-6641, -1738, 2750), (-3190,
    4705, -4730), (-638, -5434,
    -4975)), 4, 1, 8, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0480 : BasePool := (.leaf ⟨((-3425, -6550, 230), (6298,
    -3361, -1930), (1814, -698,
    7135)), 4, 1, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0481 : BasePool := (.node gPool3p40_pool40_part_0479
    gPool3p40_pool40_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0482 : BasePool := (.node gPool3p40_pool40_part_0478
    gPool3p40_pool40_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0483 : BasePool := (.leaf ⟨((2513, 3634, -5930), (-6766,
    2737, -1190),
    (1610, 5830, 4255)), 4, 1, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0484 : BasePool := (.leaf ⟨((4913, 5434, -1010), (5066,
    -3887, 3730), (2210,
    -3170, -6305)), 4, 1, 18, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0485 : BasePool := (.node gPool3p40_pool40_part_0483
    gPool3p40_pool40_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0486 : BasePool := (.leaf ⟨((-4159, -6110, 238), (2338,
    -1855, -6766),
    (5650, -3730, 2975)), 4, 2, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0487 : BasePool := (.leaf ⟨((-4961, -4930, 2402), (-898,
    -2465, -6914),
    (5410, -4930, 1055)), 4, 2, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0488 : BasePool := (.node gPool3p40_pool40_part_0486
    gPool3p40_pool40_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0489 : BasePool := (.node gPool3p40_pool40_part_0485
    gPool3p40_pool40_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0490 : BasePool := (.node gPool3p40_pool40_part_0482
    gPool3p40_pool40_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0491 : BasePool := (.leaf ⟨((-6049, -4250, -182),
    (2282, -2975, -6374), (3590, -5270, 3745)), 4, 2, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0492 : BasePool := (.leaf ⟨((-5249, 530, -5182), (1682,
    7135, -974), (4930, -1870, -5185)), 4, 2, 8, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0493 : BasePool := (.node gPool3p40_pool40_part_0491
    gPool3p40_pool40_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0494 : BasePool := (.leaf ⟨((1777, 6890, -2014),
    (-6890, 1055, -2470), (-2014, 2470, 6673)), 4, 2, 9, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0495 : BasePool := (.leaf ⟨((-1247, -3190, 6554),
    (-5770, 4495, 1090), (-4454, -4930, -3247)), 4, 2, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0496 : BasePool := (.node gPool3p40_pool40_part_0494
    gPool3p40_pool40_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0497 : BasePool := (.node gPool3p40_pool40_part_0493
    gPool3p40_pool40_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0498 : BasePool := (.leaf ⟨((1745,
    7030, -1490), (7174, -1615, 782), (418, -1630, -7201)), 4, 2, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0499 : BasePool := (.leaf ⟨((-5711, 4250,
    -2002), (4102, 2975, -5386), (-2290, -5270, -4655)), 4, 3, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0500 : BasePool := (.node gPool3p40_pool40_part_0498
    gPool3p40_pool40_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0501 : BasePool := (.leaf ⟨((5423,
    4990, -614), (-4930, 5455, 790), (986, -170, 7327)), 4, 3, 17, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0502 : BasePool := (.leaf ⟨((335, -6230,
    3970), (4262, 3409, 4990), (-6034, 2062, 3745)), 4, 4, 8, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0503 : BasePool := (.node gPool3p40_pool40_part_0501
    gPool3p40_pool40_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0504 : BasePool := (.node gPool3p40_pool40_part_0500
    gPool3p40_pool40_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0505 : BasePool := (.node gPool3p40_pool40_part_0497
    gPool3p40_pool40_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0506 : BasePool := (.node gPool3p40_pool40_part_0490
    gPool3p40_pool40_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0507 : BasePool := (.node gPool3p40_pool40_part_0475
    gPool3p40_pool40_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0508 : BasePool := (.node gPool3p40_pool40_part_0444
    gPool3p40_pool40_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0509 : BasePool := (.node gPool3p40_pool40_part_0381
    gPool3p40_pool40_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p40_pool40_part_0510 : BasePool := (.node gPool3p40_pool40_part_0254
    gPool3p40_pool40_part_0509)

/-- Generated certificate root. -/
noncomputable def pool40 : BasePool := gPool3p40_pool40_part_0510

theorem pool40_ok : poolValid 17 29 dirs17 dirs29 pool40 = true := by
  decide +kernel

end Sun273568.Quad.Geo3
