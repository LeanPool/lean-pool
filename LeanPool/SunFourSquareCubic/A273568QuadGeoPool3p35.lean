/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable3

/-! # Quad Geo Pool3p35 -/

@[expose] public section

namespace Sun273568.Quad.Geo3
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool35` for the quad geo pool3p35 case. -/
noncomputable abbrev gPool3p35_pool35_part_0000 : BasePool := (.leaf ⟨((-1025, -6986, 2198), (-6230,
    -335, -3970), (3850, -2402, -5839)), 2, 6, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0001 : BasePool := (.leaf ⟨((2015, 4718, 5326), (-3170,
    5551,
    -3718), (-6370, -1270, 3535)), 2, 6, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0002 : BasePool := (.node gPool3p35_pool35_part_0000
    gPool3p35_pool35_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0003 : BasePool := (.leaf ⟨((65, 7058, 2206), (-3470,
    -1919, 6242), (6530, -1090, 3295)), 2, 6, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0004 : BasePool := (.leaf ⟨((145, -3190, 6670), (5542,
    -4369,
    -2210), (4894, 5042, 2305)), 3, 1, 5, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0005 : BasePool := (.node gPool3p35_pool35_part_0003
    gPool3p35_pool35_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0006 : BasePool := (.node gPool3p35_pool35_part_0002
    gPool3p35_pool35_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0007 : BasePool := (.leaf ⟨((-1855, -6962, -1666),
    (6910, -2191, 1462), (-1870, -1190, 7055)), 3, 5, 1, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0008 : BasePool := (.leaf ⟨((-5345, -4438, -2534),
    (5110, -4591, -2738), (70, -3730, 6385)), 3, 5, 8, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0009 : BasePool := (.node gPool3p35_pool35_part_0007
    gPool3p35_pool35_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0010 : BasePool := (.leaf ⟨((-1073, 986, -7250),
    (4814, -5423, -1450), (-5510, -4930, 145)), 3, 1, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0011 : BasePool := (.leaf ⟨((-145, -1450, -7250), (4930,
    -5423, 986), (-5510, -4814, 1073)), 2, 5, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0012 : BasePool := (.node gPool3p35_pool35_part_0010
    gPool3p35_pool35_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0013 : BasePool := (.node gPool3p35_pool35_part_0009
    gPool3p35_pool35_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0014 : BasePool := (.node gPool3p35_pool35_part_0006
    gPool3p35_pool35_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0015 : BasePool := (.leaf ⟨((-1995,
    6660, -2520), (-6660, -819, 3108), (2520, 3108, 6219)), 0, 5, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0016 : BasePool := (.leaf ⟨((5355, 0, 5100),
    (2160, 6699, -2268), (-4620, 3132, 4851)), 0, 5, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0017 : BasePool := (.node gPool3p35_pool35_part_0015
    gPool3p35_pool35_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0018 : BasePool := (.leaf ⟨((-3679, 4550, 4522),
    (3878, -2575, 5746), (5110, 5230, -1105)), 2, 3, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0019 : BasePool := (.leaf ⟨((1727, 7190, -86), (4090,
    -1055, -6070), (-5914, 1370, -4223)), 2, 3, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0020 : BasePool := (.node gPool3p35_pool35_part_0018
    gPool3p35_pool35_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0021 : BasePool := (.node gPool3p35_pool35_part_0017
    gPool3p35_pool35_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0022 : BasePool := (.leaf ⟨((-2975, 6154,
    2822), (-6230, -3695, 1490), (2650, -1778, 6671)), 2, 5, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0023 : BasePool := (.leaf ⟨((3775, 6238, -1234),
    (-5150, 3841, 3662), (3730, -1010, 6305)), 2, 6, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0024 : BasePool := (.node gPool3p35_pool35_part_0022
    gPool3p35_pool35_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0025 : BasePool := (.leaf ⟨((-3123, 5964,
    -3060), (4020, -1035, -6120), (-5364, -4248, -2805)), 0, 4, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0026 : BasePool := (.leaf ⟨((1105, -170,
    -7310), (5230, 5185, 670), (5110, -5270, 895)), 1, 0, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0027 : BasePool := (.node gPool3p35_pool35_part_0025
    gPool3p35_pool35_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0028 : BasePool := (.node gPool3p35_pool35_part_0024
    gPool3p35_pool35_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0029 : BasePool := (.node gPool3p35_pool35_part_0021
    gPool3p35_pool35_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0030 : BasePool := (.node gPool3p35_pool35_part_0014
    gPool3p35_pool35_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0031 : BasePool := (.leaf ⟨((-1941, -2988, 6480), (-4212,
    -4941, -3540), (5760, -4620, -405)), 0, 1, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0032 : BasePool := (.leaf ⟨((765, -720, -7320), (2448,
    -6915, 936), (-6936, -2520, -477)), 0, 3, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0033 : BasePool := (.node gPool3p35_pool35_part_0031
    gPool3p35_pool35_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0034 : BasePool := (.leaf ⟨((4941, -2988, -4620), (4212,
    -1941, 5760), (-3540, -6480, 405)), 0, 4, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0035 : BasePool := (.leaf ⟨((7265, 1370, 170), (-842,
    5119,
    -5270), (-1094, 5158, 5185)), 1, 1, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0036 : BasePool := (.node gPool3p35_pool35_part_0034
    gPool3p35_pool35_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0037 : BasePool := (.node gPool3p35_pool35_part_0033
    gPool3p35_pool35_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0038 : BasePool := (.leaf ⟨((-6655, 2270, -2290), (1454,
    -2575, -6778), (-2878, -6550, 1871)), 1, 2, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0039 : BasePool := (.leaf ⟨((-2095, 6362, 3134), (1910,
    -2641, 6638), (6830, 2690, -895)), 1, 6, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0040 : BasePool := (.node gPool3p35_pool35_part_0038
    gPool3p35_pool35_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0041 : BasePool := (.leaf ⟨((3775, -106, 6358), (4730,
    -4895, -2890), (4250, 5542, -2431)), 3, 6, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0042 : BasePool := (.leaf ⟨((-2431, -6970, 442), (-4250,
    1105, -5950), (5542, -2210, -4369)), 2, 2, 0, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0043 : BasePool := (.node gPool3p35_pool35_part_0041
    gPool3p35_pool35_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0044 : BasePool := (.node gPool3p35_pool35_part_0040
    gPool3p35_pool35_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0045 : BasePool := (.node gPool3p35_pool35_part_0037
    gPool3p35_pool35_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0046 : BasePool := (.leaf ⟨((-6165, 720, 4020), (4080,
    765,
    6120), (180, 7320, -1035)), 0, 0, 12,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0047 : BasePool := (.leaf ⟨((-2255, -1010, 6970), (6790,
    -2255, 1870), (1870, 6970, 1615)), 1, 0, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0048 : BasePool := (.node gPool3p35_pool35_part_0046
    gPool3p35_pool35_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0049 : BasePool := (.leaf ⟨((6545, 1190, 3230), (290,
    -7105,
    2030), (3430, -1670, -6335)), 1, 0, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0050 : BasePool := (.leaf ⟨((1615, 6970, -1870), (1870,
    -2255, -6790), (-6970, 1010, -2255)), 2, 0, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0051 : BasePool := (.node gPool3p35_pool35_part_0049
    gPool3p35_pool35_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0052 : BasePool := (.node gPool3p35_pool35_part_0048
    gPool3p35_pool35_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0053 : BasePool := (.leaf ⟨((4275, 4020, -4500), (3372,
    -6165, -2304), (-5004, -720, -5397)), 0, 2,
    12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0054 : BasePool := (.leaf ⟨((-1293, 4500, 5724), (5076,
    4725, -2568), (-5220, 3480, -3915)), 0, 3, 8,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0055 : BasePool := (.node gPool3p35_pool35_part_0053
    gPool3p35_pool35_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0056 : BasePool := (.leaf ⟨((-4149, 1860, 5832), (-5700,
    1395, -4500), (-2232, -7020, 651)), 0, 3,
    10, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0057 : BasePool := (.leaf ⟨((5633, -106, 4790), (-4394,
    2833, 5230), (-1910, -6830, 2095)), 1, 1, 8,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0058 : BasePool := (.node gPool3p35_pool35_part_0056
    gPool3p35_pool35_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0059 : BasePool := (.node gPool3p35_pool35_part_0055
    gPool3p35_pool35_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0060 : BasePool := (.node gPool3p35_pool35_part_0052
    gPool3p35_pool35_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0061 : BasePool := (.node gPool3p35_pool35_part_0045
    gPool3p35_pool35_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0062 : BasePool := (.node gPool3p35_pool35_part_0030
    gPool3p35_pool35_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0063 : BasePool := (.leaf ⟨((6545, -1870, -2890), (3374,
    2255,
    6182), (-682, -6790, 2849)), 1, 2, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0064 : BasePool := (.leaf ⟨((-1919, -3470, -6242), (7058,
    65, -2206),
    (1090, -6530, 3295)), 1, 2, 14, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0065 : BasePool := (.node gPool3p35_pool35_part_0063
    gPool3p35_pool35_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0066 : BasePool := (.leaf ⟨((-5105, 4990, 1930), (-5122,
    -5329,
    230), (1546, -1178, 7135)), 1, 4, 8, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0067 : BasePool := (.leaf ⟨((-5951, 418, -4370), (-4370,
    -1265, 5830),
    (-418, 7274, 1265)), 1, 4, 15, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0068 : BasePool := (.node gPool3p35_pool35_part_0066
    gPool3p35_pool35_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0069 : BasePool := (.node gPool3p35_pool35_part_0065
    gPool3p35_pool35_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0070 : BasePool := (.leaf ⟨((-2815, -4006, -5542),
    (-5770,
    -1825, 4250), (-3670, 5942, -2431)), 1, 6, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0071 : BasePool := (.leaf ⟨((1057, 7126, 1670), (7174,
    -1343,
    1190), (1450, 1450, -7105)), 2, 1, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0072 : BasePool := (.node gPool3p35_pool35_part_0070
    gPool3p35_pool35_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0073 : BasePool := (.leaf ⟨((-5839, -4510, 502), (-3698,
    4255,
    -4786), (2630, -4030, -5615)), 2, 3, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0074 : BasePool := (.leaf ⟨((6545, 2570, 2290), (3434,
    -5215,
    -3962), (238, 4570, -5809)), 2, 3, 18, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0075 : BasePool := (.node gPool3p35_pool35_part_0073
    gPool3p35_pool35_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0076 : BasePool := (.node gPool3p35_pool35_part_0072
    gPool3p35_pool35_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0077 : BasePool := (.node gPool3p35_pool35_part_0069
    gPool3p35_pool35_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0078 : BasePool := (.leaf ⟨((145, -7250,
    -1450), (7390, 97, 254), (-230, -1454, 7247)), 2, 6, 12, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0079 : BasePool := (.leaf ⟨((2975, 2650, 6230),
    (6698, -161, -3130), (-986, 6902, -2465)), 3, 1, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0080 : BasePool := (.node gPool3p35_pool35_part_0078
    gPool3p35_pool35_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0081 : BasePool := (.leaf ⟨((3263, -170,
    -6634), (-6550, 1105, -3250), (1066, 7310, 337)), 3, 3, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0082 : BasePool := (.leaf ⟨((799, -7282, -1010),
    (-7310, -895, 670), (-782, 926, -7295)), 3, 4, 18, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0083 : BasePool := (.node gPool3p35_pool35_part_0081
    gPool3p35_pool35_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0084 : BasePool := (.node gPool3p35_pool35_part_0080
    gPool3p35_pool35_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0085 : BasePool := (.leaf ⟨((5345, -5110,
    -70), (-4690, -4945, 2870), (-2030, -2030, -6815)), 1, 0, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0086 : BasePool := (.leaf ⟨((-4145, -2870,
    5410), (-5630, -785, -4730), (2410, -6770, -1745)), 1, 0, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0087 : BasePool := (.node gPool3p35_pool35_part_0085
    gPool3p35_pool35_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0088 : BasePool := (.leaf ⟨((-545,
    -6110, 4130), (-6890, -1055, -2470), (2630, -4030, -5615)), 2, 0, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0089 : BasePool := (.leaf ⟨((4725,
    2520, -5100), (-1512, -5835, -4284), (-5484, 3780, -3213)), 0, 3, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0090 : BasePool := (.node gPool3p35_pool35_part_0088
    gPool3p35_pool35_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0091 : BasePool := (.node gPool3p35_pool35_part_0087
    gPool3p35_pool35_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0092 : BasePool := (.node gPool3p35_pool35_part_0084
    gPool3p35_pool35_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0093 : BasePool := (.node gPool3p35_pool35_part_0077
    gPool3p35_pool35_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0094 : BasePool := (.leaf ⟨((-1153, 5630, -4654), (-4510,
    -4255, -4030), (-5746, 2210, 4097)), 1,
    2, 12, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0095 : BasePool := (.leaf ⟨((4415, -3382, -4874), (170,
    -6001, 4318), (-5930, -2690, -3505)), 2, 6,
    10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0096 : BasePool := (.node gPool3p35_pool35_part_0094
    gPool3p35_pool35_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0097 : BasePool := (.leaf ⟨((-3103, -6554, -1450), (754,
    1247, -7250), (6670, -3190, 145)), 3, 1,
    11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0098 : BasePool := (.leaf ⟨((-4275, -4020, 4500), (1980,
    4275, 5700), (-5700, 4500, -1395)), 0, 0, 12,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0099 : BasePool := (.node gPool3p35_pool35_part_0097
    gPool3p35_pool35_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0100 : BasePool := (.node gPool3p35_pool35_part_0096
    gPool3p35_pool35_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0101 : BasePool := (.leaf ⟨((1615, 2330, -6830), (-1870,
    6895, 1910), (6970, 1310, 2095)),
    3, 0, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0102 : BasePool := (.leaf ⟨((-1077, -7236, 1080), (-3780,
    1485, 6180), (-6264, 348, -3915)), 0, 1,
    14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0103 : BasePool := (.node gPool3p35_pool35_part_0101
    gPool3p35_pool35_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0104 : BasePool := (.leaf ⟨((4913, 5066, 2210), (3866,
    -5263, 3470), (3950, -1150, -6145)), 1,
    4, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0105 : BasePool := (.leaf ⟨((7055, 1190, -1870), (890,
    4193,
    6026), (2030, -5974, 3857)), 1, 6, 14,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0106 : BasePool := (.node gPool3p35_pool35_part_0104
    gPool3p35_pool35_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0107 : BasePool := (.node gPool3p35_pool35_part_0103
    gPool3p35_pool35_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0108 : BasePool := (.node gPool3p35_pool35_part_0100
    gPool3p35_pool35_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0109 : BasePool := (.leaf ⟨((3905, 6278, -154), (-790,
    671,
    7322), (6230, -3850,
    1025)), 1, 6, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0110 : BasePool := (.leaf ⟨((4369, -4558, 3850), (5950,
    2975, -3230), (442, 5006, 5425)),
    3, 1, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0111 : BasePool := (.node gPool3p35_pool35_part_0109
    gPool3p35_pool35_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0112 : BasePool := (.leaf ⟨((1073, -7250, 986), (7310,
    1105,
    170), (-314, 950, 7327)), 3,
    3, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0113 : BasePool := (.leaf ⟨((145, 6250, -3950), (7250,
    -895,
    -1150), (-1450, -3850, -6145)), 1, 0, 8,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0114 : BasePool := (.node gPool3p35_pool35_part_0112
    gPool3p35_pool35_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0115 : BasePool := (.node gPool3p35_pool35_part_0111
    gPool3p35_pool35_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0116 : BasePool := (.leaf ⟨((7055, -1462, 1666), (170,
    -5185, -5270), (2210, 5066, -4913)),
    2, 6, 0, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0117 : BasePool := (.leaf ⟨((-2689, 1610, 6698), (1798,
    7105, -986), (-6650, 1270, -2975)), 1, 2,
    1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0118 : BasePool := (.node gPool3p35_pool35_part_0116
    gPool3p35_pool35_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0119 : BasePool := (.leaf ⟨((-4927, -3514, 4250), (-4186,
    -1327, -5950), (3590, -6370, -1105)),
    1, 4, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0120 : BasePool := (.leaf ⟨((6895, -1310, -2330), (2642,
    4319, 5390), (406, -5858, 4495)), 1, 4, 8,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0121 : BasePool := (.node gPool3p35_pool35_part_0119
    gPool3p35_pool35_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0122 : BasePool := (.node gPool3p35_pool35_part_0118
    gPool3p35_pool35_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0123 : BasePool := (.node gPool3p35_pool35_part_0115
    gPool3p35_pool35_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0124 : BasePool := (.node gPool3p35_pool35_part_0108
    gPool3p35_pool35_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0125 : BasePool := (.node gPool3p35_pool35_part_0093
    gPool3p35_pool35_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0126 : BasePool := (.node gPool3p35_pool35_part_0062
    gPool3p35_pool35_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0127 : BasePool := (.leaf ⟨((1615, 1870, -6970), (-5270,
    5185, 170), (4930, 4930, 2465)), 2, 0, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0128 : BasePool := (.leaf ⟨((-5713, -1450, -4466),
    (-2030,
    7105,
    290), (4234, 1450, -5887)), 2, 3, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0129 : BasePool := (.node gPool3p35_pool35_part_0127
    gPool3p35_pool35_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0130 : BasePool := (.leaf ⟨((4913, 2210, -5066), (1666,
    -7055,
    -1462), (-5270, -170, -5185)), 2, 2, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0131 : BasePool := (.leaf ⟨((4063, 5950, -1666), (1666,
    -2975,
    -6562), (-5950, 3230, -2975)), 2, 2, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0132 : BasePool := (.node gPool3p35_pool35_part_0130
    gPool3p35_pool35_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0133 : BasePool := (.node gPool3p35_pool35_part_0129
    gPool3p35_pool35_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0134 : BasePool := (.leaf ⟨((-1395, 4500, 5700),
    (5700, 4275, -1980), (-4500, 4020, -4275)), 0, 0, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0135 : BasePool := (.leaf ⟨((-2095, 3890, -5930), (4390,
    -4145, -4270), (-5570, -4730, -1135)), 2, 0, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0136 : BasePool := (.node gPool3p35_pool35_part_0134
    gPool3p35_pool35_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0137 : BasePool := (.leaf ⟨((5105, 3250, 4250),
    (4250, 1105, -5950), (-3250, 6550, -1105)), 3, 0, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0138 : BasePool := (.leaf ⟨((-545, -7090, -2030),
    (-2410, 2095, -6670), (6970, 170, -2465)), 3, 0, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0139 : BasePool := (.node gPool3p35_pool35_part_0137
    gPool3p35_pool35_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0140 : BasePool := (.node gPool3p35_pool35_part_0136
    gPool3p35_pool35_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0141 : BasePool := (.node gPool3p35_pool35_part_0133
    gPool3p35_pool35_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0142 : BasePool := (.leaf ⟨((3285, 4080, -5220), (4992,
    -5355, -1044), (-4356, -3060, -5133)), 0, 2, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0143 : BasePool := (.leaf ⟨((3213, -3060, 5916), (-6516,
    -2805, 2088), (1380, -6120, -3915)), 0, 3, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0144 : BasePool := (.node gPool3p35_pool35_part_0142
    gPool3p35_pool35_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0145 : BasePool := (.leaf ⟨((6525, -2400, -2520), (-2784,
    -6813, -720), (-2088, 1584, -6915)), 0, 4, 12, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0146 : BasePool := (.leaf ⟨((5133, -1044, -5220), (4500,
    4725, 3480), (2844, -5592, 3915)), 0, 4, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0147 : BasePool := (.node gPool3p35_pool35_part_0145
    gPool3p35_pool35_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0148 : BasePool := (.node gPool3p35_pool35_part_0144
    gPool3p35_pool35_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0149 : BasePool := (.leaf ⟨((3213, -5484, 3780), (-5100,
    -4725, -2520), (4284, -1512, -5835)), 0,
    4, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0150 : BasePool := (.leaf ⟨((-5105, -5150, 1450), (-5350,
    4895, -1450), (50, -2050, -7105)), 1, 0, 10,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0151 : BasePool := (.node gPool3p35_pool35_part_0149
    gPool3p35_pool35_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0152 : BasePool := (.leaf ⟨((-65, -3470, 6530), (-2470,
    -6145, -3290), (6970, -2210, -1105)), 2, 0,
    7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0153 : BasePool := (.leaf ⟨((145, -3950, -6250), (-1450,
    -6145, 3850), (-7250, 1150, -895)), 2, 0, 7,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0154 : BasePool := (.node gPool3p35_pool35_part_0152
    gPool3p35_pool35_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0155 : BasePool := (.node gPool3p35_pool35_part_0151
    gPool3p35_pool35_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0156 : BasePool := (.node gPool3p35_pool35_part_0148
    gPool3p35_pool35_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0157 : BasePool := (.node gPool3p35_pool35_part_0141
    gPool3p35_pool35_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0158 : BasePool := (.leaf ⟨((-483, -720, -7344), (7344,
    -765, -408), (-720,
    -7320, 765)), 0, 2, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0159 : BasePool := (.leaf ⟨((-867, -6480, -3456), (-7344,
    765, 408), (0, 3480,
    -6525)), 0, 2, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0160 : BasePool := (.node gPool3p35_pool35_part_0158
    gPool3p35_pool35_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0161 : BasePool := (.leaf ⟨((5397, 1260, -4896), (396,
    -7245, -1428), (-5040, 780,
    -5355)), 0, 3, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0162 : BasePool := (.leaf ⟨((3213, -2484, -6180), (-3060,
    -6645, 1080), (-5916, 2088,
    -3915)), 0, 4, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0163 : BasePool := (.node gPool3p35_pool35_part_0161
    gPool3p35_pool35_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0164 : BasePool := (.node gPool3p35_pool35_part_0160
    gPool3p35_pool35_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0165 : BasePool := (.leaf ⟨((1035, 456, -7308), (7320,
    117,
    1044), (180,
    -7380, -435)), 0, 6, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0166 : BasePool := (.leaf ⟨((3247, -6554, 1090), (-4454,
    -1247, 5770), (-4930,
    -3190, -4495)), 1, 1, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0167 : BasePool := (.node gPool3p35_pool35_part_0165
    gPool3p35_pool35_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0168 : BasePool := (.leaf ⟨((-2177, 2290, -6686), (-3230,
    -6545, -1190),
    (-6286, 2570, 2927)), 1, 2, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0169 : BasePool := (.leaf ⟨((3425, -5230, 3950), (3746,
    -2095, -6022), (5378,
    4790, 1679)), 1, 2, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0170 : BasePool := (.node gPool3p35_pool35_part_0168
    gPool3p35_pool35_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0171 : BasePool := (.node gPool3p35_pool35_part_0167
    gPool3p35_pool35_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0172 : BasePool := (.node gPool3p35_pool35_part_0164
    gPool3p35_pool35_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0173 : BasePool := (.leaf ⟨((-5375, -1358, 4894), (-2750,
    6769, -1142), (-4270, -2650, -5425)), 1, 6, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0174 : BasePool := (.leaf ⟨((-1265, -2438, -6866), (5830,
    3841, -2438), (4370, -5830, 1265)), 1, 6, 12, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0175 : BasePool := (.node gPool3p35_pool35_part_0173
    gPool3p35_pool35_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0176 : BasePool := (.leaf ⟨((-7055, 1090, 1930),
    (2210, 3953, 5846), (-170, 6154, -4097)), 1, 6, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0177 : BasePool := (.leaf ⟨((4655, -1630, -5510), (4994,
    4655, 2842), (2842, -5510, 4031)), 2, 2, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0178 : BasePool := (.node gPool3p35_pool35_part_0176
    gPool3p35_pool35_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0179 : BasePool := (.node gPool3p35_pool35_part_0175
    gPool3p35_pool35_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0180 : BasePool := (.leaf ⟨((1105, 5230, -5110),
    (5746, 2575, 3878), (4522, -4550, -3679)), 2, 2, 17, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0181 : BasePool := (.leaf ⟨((-6767, 1450, 2606), (2630,
    -145, 6910), (1406, 7250, -383)), 2, 3, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0182 : BasePool := (.node gPool3p35_pool35_part_0180
    gPool3p35_pool35_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0183 : BasePool := (.leaf ⟨((-4145, 5950, -1450), (4270,
    4063, 4466), (4390, 1666, -5713)), 2, 6, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0184 : BasePool := (.leaf ⟨((-1105, 2210, 6970), (3250,
    6463,
    -1534), (-6550, 2834, -1937)), 2, 6, 11, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0185 : BasePool := (.node gPool3p35_pool35_part_0183
    gPool3p35_pool35_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0186 : BasePool := (.node gPool3p35_pool35_part_0182
    gPool3p35_pool35_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0187 : BasePool := (.node gPool3p35_pool35_part_0179
    gPool3p35_pool35_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0188 : BasePool := (.node gPool3p35_pool35_part_0172
    gPool3p35_pool35_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0189 : BasePool := (.node gPool3p35_pool35_part_0157
    gPool3p35_pool35_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0190 : BasePool := (.leaf ⟨((-5665, -2374, -4118), (470,
    -6655, 3190), (-4730, 2182, 5249)), 2, 6, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0191 : BasePool := (.leaf ⟨((-7135, 698, -1814), (-1930,
    -3361, 6298), (-230, 6550, 3425)), 2, 6, 15, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0192 : BasePool := (.node gPool3p35_pool35_part_0190
    gPool3p35_pool35_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0193 : BasePool := (.leaf ⟨((607, 26, -7370), (-7226,
    1457,
    -590), (1450, 7250, 145)), 3, 1, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0194 : BasePool := (.leaf ⟨((1615, 782, 7174), (1630,
    -7201,
    418), (7030, 1490, -1745)), 3, 6, 7, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0195 : BasePool := (.node gPool3p35_pool35_part_0193
    gPool3p35_pool35_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0196 : BasePool := (.node gPool3p35_pool35_part_0192
    gPool3p35_pool35_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0197 : BasePool := (.leaf ⟨((-4625, -1282, 5626), (-50,
    -7201, -1682), (5770, -1090, 4495)), 3, 6, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0198 : BasePool := (.leaf ⟨((1055, 370, 7310), (-1370,
    7265,
    -170), (-7190, -1330, 1105)), 3, 0, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0199 : BasePool := (.node gPool3p35_pool35_part_0197
    gPool3p35_pool35_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0200 : BasePool := (.leaf ⟨((3247, -4454, 4930), (5270,
    -1615, -4930), (4046, 5678, 2465)), 1, 1, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0201 : BasePool := (.leaf ⟨((-1245, 3960, 6120), (504,
    -6147, 4080), (7272, 1104, 765)), 0, 4, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0202 : BasePool := (.node gPool3p35_pool35_part_0200
    gPool3p35_pool35_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0203 : BasePool := (.node gPool3p35_pool35_part_0199
    gPool3p35_pool35_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0204 : BasePool := (.node gPool3p35_pool35_part_0196
    gPool3p35_pool35_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0205 : BasePool := (.leaf ⟨((1035, 6120, -4020), (4536,
    -3723, -4500), (-5748, -1836, -4275)), 0, 4, 3,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0206 : BasePool := (.leaf ⟨((-4625, 2350, -5270), (3422,
    -4321, -4930), (-4646, -5522, 1615)), 1, 4, 1,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0207 : BasePool := (.node gPool3p35_pool35_part_0205
    gPool3p35_pool35_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0208 : BasePool := (.leaf ⟨((-673, 2330, -6986), (5510,
    -4495, -2030), (-4886, -5390, -1327)), 2, 3,
    8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0209 : BasePool := (.leaf ⟨((1105, -170, -7310), (-6902,
    -2465, -986), (-2414, 6970, -527)), 1, 2, 0,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0210 : BasePool := (.node gPool3p35_pool35_part_0208
    gPool3p35_pool35_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0211 : BasePool := (.node gPool3p35_pool35_part_0207
    gPool3p35_pool35_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0212 : BasePool := (.leaf ⟨((1855, 6910, 1870), (6962,
    -2191, 1190), (1666, 1462, -7055)),
    1, 4, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0213 : BasePool := (.leaf ⟨((6145, 3470, -2210), (-1150,
    5263, 5066), (3950, -3866, 4913)), 3, 6,
    1, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0214 : BasePool := (.node gPool3p35_pool35_part_0212
    gPool3p35_pool35_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0215 : BasePool := (.leaf ⟨((-145, 4930, 5510), (6670,
    2465,
    -2030), (-3190, 4930, -4495)), 3, 0,
    2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0216 : BasePool := (.leaf ⟨((5355, 0, 5100), (4080,
    -4437,
    -4284), (3060, 5916, -3213)), 0, 6, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0217 : BasePool := (.node gPool3p35_pool35_part_0215
    gPool3p35_pool35_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0218 : BasePool := (.node gPool3p35_pool35_part_0214
    gPool3p35_pool35_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0219 : BasePool := (.node gPool3p35_pool35_part_0211
    gPool3p35_pool35_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0220 : BasePool := (.node gPool3p35_pool35_part_0204
    gPool3p35_pool35_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0221 : BasePool := (.leaf ⟨((-1615, 5270, -4930), (-1870,
    -5185, -4930), (-6970, 170,
    2465)), 1, 0, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0222 : BasePool := (.leaf ⟨((6545, 1190, 3230), (-1870,
    7055, 1190), (-2890, -1870, 6545)),
    1, 0, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0223 : BasePool := (.node gPool3p35_pool35_part_0221
    gPool3p35_pool35_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0224 : BasePool := (.leaf ⟨((1247, 754, 7250), (-6554,
    -3103, 1450), (3190, -6670, 145)),
    3, 4, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0225 : BasePool := (.leaf ⟨((145, 638, -7366), (-3190,
    -6641, -638), (-6670, 3190, 145)), 4, 5, 12,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0226 : BasePool := (.node gPool3p35_pool35_part_0224
    gPool3p35_pool35_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0227 : BasePool := (.node gPool3p35_pool35_part_0223
    gPool3p35_pool35_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0228 : BasePool := (.leaf ⟨((-2465, -986, 6902), (-6670,
    2465, -2030), (-2030, -6902,
    -1711)), 2, 5, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0229 : BasePool := (.leaf ⟨((-2465, 5626, 4118), (4930,
    4495, -3190), (-4930, 1682,
    -5249)), 2, 5, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0230 : BasePool := (.node gPool3p35_pool35_part_0228
    gPool3p35_pool35_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0231 : BasePool := (.leaf ⟨((5423, 4930, 986), (3190,
    -4495,
    4930), (3886, -3190,
    -5423)), 3, 3, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0232 : BasePool := (.leaf ⟨((-145, -1450, 7250), (4930,
    -5423, -986), (5510, 4814, 1073)),
    1, 6, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0233 : BasePool := (.node gPool3p35_pool35_part_0231
    gPool3p35_pool35_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0234 : BasePool := (.node gPool3p35_pool35_part_0230
    gPool3p35_pool35_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0235 : BasePool := (.node gPool3p35_pool35_part_0227
    gPool3p35_pool35_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0236 : BasePool := (.leaf ⟨((-1615, -5678, -4454),
    (-4930,
    -2465, 4930),
    (-5270, 4046, -3247)), 4, 5, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0237 : BasePool := (.leaf ⟨((6511, 3502, 170), (3298,
    -6239,
    2210), (1190,
    -1870, -7055)), 2, 4, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0238 : BasePool := (.node gPool3p35_pool35_part_0236
    gPool3p35_pool35_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0239 : BasePool := (.leaf ⟨((5423, 986, 4930), (-2890,
    6545,
    1870), (-4114,
    -3298, 5185)), 2, 4, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0240 : BasePool := (.leaf ⟨((1615, 7174, 782), (6970,
    -1343,
    -2074), (-1870, 1190,
    -7055)), 2, 5, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0241 : BasePool := (.node gPool3p35_pool35_part_0239
    gPool3p35_pool35_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0242 : BasePool := (.node gPool3p35_pool35_part_0238
    gPool3p35_pool35_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0243 : BasePool := (.leaf ⟨((-2465, -6902, -986), (-170,
    1105, -7310),
    (6970, -2414, -527)), 1, 5, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0244 : BasePool := (.leaf ⟨((-5355, -4080, -3060), (5040,
    -3555, -4080), (780,
    -5040, 5355)), 0, 0, 4, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0245 : BasePool := (.node gPool3p35_pool35_part_0243
    gPool3p35_pool35_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0246 : BasePool := (.leaf ⟨((-3915, -1380, 6120), (5220,
    3285, 4080),
    (-3480, 6480, -765)), 0, 0, 4, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0247 : BasePool := (.leaf ⟨((1995, -1980, -6840), (-6660,
    1995, -2520),
    (2520, 6840, -1245)), 0, 0, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0248 : BasePool := (.node gPool3p35_pool35_part_0246
    gPool3p35_pool35_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0249 : BasePool := (.node gPool3p35_pool35_part_0245
    gPool3p35_pool35_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0250 : BasePool := (.node gPool3p35_pool35_part_0242
    gPool3p35_pool35_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0251 : BasePool := (.node gPool3p35_pool35_part_0235
    gPool3p35_pool35_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0252 : BasePool := (.node gPool3p35_pool35_part_0220
    gPool3p35_pool35_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0253 : BasePool := (.node gPool3p35_pool35_part_0189
    gPool3p35_pool35_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0254 : BasePool := (.node gPool3p35_pool35_part_0126
    gPool3p35_pool35_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0255 : BasePool := (.leaf ⟨((1395, -7020, -1860), (-7260,
    -1395, -180), (-180, 1860, -7155)), 0, 0, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0256 : BasePool := (.leaf ⟨((-2975, 4250, -5270), (-986,
    5423, 4930), (6698, 2686, -1615)), 3, 4, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0257 : BasePool := (.node gPool3p35_pool35_part_0255
    gPool3p35_pool35_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0258 : BasePool := (.leaf ⟨((-435, -180, -7380), (-5220,
    5235, 180), (5220, 5220, -435)), 0, 0, 12, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0259 : BasePool := (.leaf ⟨((-6165, 720, -4020), (4080,
    765,
    -6120), (-180, -7320, -1035)), 0, 0, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0260 : BasePool := (.node gPool3p35_pool35_part_0258
    gPool3p35_pool35_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0261 : BasePool := (.node gPool3p35_pool35_part_0257
    gPool3p35_pool35_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0262 : BasePool := (.leaf ⟨((-4097, -2210, 5746), (5746,
    1105, 4522), (-2210, 6970, 1105)), 1, 3, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0263 : BasePool := (.leaf ⟨((-1615, 4454, 5678), (5270,
    -3247, 4046), (4930, 4930, -2465)), 1, 6, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0264 : BasePool := (.node gPool3p35_pool35_part_0262
    gPool3p35_pool35_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0265 : BasePool := (.leaf ⟨((1615, -1258, -7106), (-6970,
    1615, -1870), (1870, 7106, -833)), 3, 6, 0, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0266 : BasePool := (.leaf ⟨((4725, 3480, 4500), (-2520,
    6525, -2400), (-5100, 0, 5355)), 0, 0, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0267 : BasePool := (.node gPool3p35_pool35_part_0265
    gPool3p35_pool35_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0268 : BasePool := (.node gPool3p35_pool35_part_0264
    gPool3p35_pool35_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0269 : BasePool := (.node gPool3p35_pool35_part_0261
    gPool3p35_pool35_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0270 : BasePool := (.leaf ⟨((-2805, 3060, -6120), (-180,
    -6645, -3240), (-6840, -1080, 2595)), 0, 0, 9,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0271 : BasePool := (.leaf ⟨((-765, -3480, -6480), (6120,
    -3915, 1380), (-4080, -5220, 3285)), 0, 0, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0272 : BasePool := (.node gPool3p35_pool35_part_0270
    gPool3p35_pool35_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0273 : BasePool := (.leaf ⟨((-2465, -170, 6970), (6902,
    -1105, 2414), (986, 7310, 527)), 1, 3, 0, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0274 : BasePool := (.leaf ⟨((-4097, 4250, -4454), (6154,
    2975, -2822), (170, -5270, -5185)), 3, 3, 0, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0275 : BasePool := (.node gPool3p35_pool35_part_0273
    gPool3p35_pool35_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0276 : BasePool := (.node gPool3p35_pool35_part_0272
    gPool3p35_pool35_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0277 : BasePool := (.leaf ⟨((405, -240, 7380), (-6480,
    -3555, 240), (3540, -6480, -405)), 0, 0, 6,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0278 : BasePool := (.leaf ⟨((7155, 1380, 1260), (-1260,
    7245, -780), (-1380, 540, 7245)), 0, 0, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0279 : BasePool := (.node gPool3p35_pool35_part_0277
    gPool3p35_pool35_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0280 : BasePool := (.leaf ⟨((6315, -720, 3780), (-720,
    6915,
    2520), (-3780, -2520, 5835)), 0, 0, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0281 : BasePool := (.leaf ⟨((5355, 5040, 780), (-4080,
    3555,
    5040), (3060, -4080, 5355)), 0, 0, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0282 : BasePool := (.node gPool3p35_pool35_part_0280
    gPool3p35_pool35_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0283 : BasePool := (.node gPool3p35_pool35_part_0279
    gPool3p35_pool35_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0284 : BasePool := (.node gPool3p35_pool35_part_0276
    gPool3p35_pool35_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0285 : BasePool := (.node gPool3p35_pool35_part_0269
    gPool3p35_pool35_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0286 : BasePool := (.leaf ⟨((405, -3060, -6720), (4620,
    5355, -2160), (5760, -4080,
    2205)), 0, 0, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0287 : BasePool := (.leaf ⟨((-765, -720, 7320), (4080,
    -6165, -180), (6120, 4020, 1035)), 0,
    0, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0288 : BasePool := (.node gPool3p35_pool35_part_0286
    gPool3p35_pool35_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0289 : BasePool := (.leaf ⟨((1615, 6970, 1870), (6830,
    -2095, 1910), (2330, 1310, -6895)), 1,
    0, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0290 : BasePool := (.leaf ⟨((-2095, 6830, 1910), (6970,
    1615, 1870), (1310, 2330, -6895)), 1, 0, 12,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0291 : BasePool := (.node gPool3p35_pool35_part_0289
    gPool3p35_pool35_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0292 : BasePool := (.node gPool3p35_pool35_part_0288
    gPool3p35_pool35_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0293 : BasePool := (.leaf ⟨((-3295, -6610, -370), (-4790,
    2095, 5230), (-4570, 2570,
    -5215)), 1, 0, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0294 : BasePool := (.leaf ⟨((-6545, -3410, -470), (2890,
    -4895, -4730), (1870, -4370,
    5665)), 1, 0, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0295 : BasePool := (.node gPool3p35_pool35_part_0293
    gPool3p35_pool35_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0296 : BasePool := (.leaf ⟨((-1105, 3590, -6370), (2210,
    6305, 3170), (6970,
    -1430, -2015)), 1, 0, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0297 : BasePool := (.leaf ⟨((3505, 3470, -5510), (3130,
    -6385, -2030), (-5710,
    -1370, -4495)), 3, 0, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0298 : BasePool := (.node gPool3p35_pool35_part_0296
    gPool3p35_pool35_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0299 : BasePool := (.node gPool3p35_pool35_part_0295
    gPool3p35_pool35_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0300 : BasePool := (.node gPool3p35_pool35_part_0292
    gPool3p35_pool35_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0301 : BasePool := (.leaf ⟨((895, -3430, 6490), (-6830,
    -2785, -530), (2690, -5930, -3505)), 3, 0, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0302 : BasePool := (.leaf ⟨((1745, 5410, 4730), (-2410,
    -4145,
    5630), (6770, -2870, 785)), 3, 0, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0303 : BasePool := (.node gPool3p35_pool35_part_0301
    gPool3p35_pool35_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0304 : BasePool := (.leaf ⟨((3535, 2030, -6170), (-1270,
    7105,
    1610), (6370, 290, 3745)), 3, 0, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0305 : BasePool := (.leaf ⟨((4465, -1930, -5570), (-3170,
    5105, -4310),
    (4970, 4990, 2255)), 3, 0, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0306 : BasePool := (.node gPool3p35_pool35_part_0304
    gPool3p35_pool35_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0307 : BasePool := (.node gPool3p35_pool35_part_0303
    gPool3p35_pool35_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0308 : BasePool := (.leaf ⟨((-3075, -5328, -4104), (6480,
    -3555, -240), (-1800, -3696, 6147)), 0, 5, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0309 : BasePool := (.leaf ⟨((-1485, 7044, 1692), (6180,
    2133,
    -3456), (-3780, 720, -6315)), 0, 5, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0310 : BasePool := (.node gPool3p35_pool35_part_0308
    gPool3p35_pool35_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0311 : BasePool := (.leaf ⟨((1395, 1860, -7020), (5700,
    4149,
    2232), (4500, -5832, -651)), 0, 5, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0312 : BasePool := (.leaf ⟨((7155, 972, 1596), (180,
    -6645,
    3240),
    (1860, -3096, -6453)), 0, 5, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0313 : BasePool := (.node gPool3p35_pool35_part_0311
    gPool3p35_pool35_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0314 : BasePool := (.node gPool3p35_pool35_part_0310
    gPool3p35_pool35_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0315 : BasePool := (.node gPool3p35_pool35_part_0307
    gPool3p35_pool35_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0316 : BasePool := (.node gPool3p35_pool35_part_0300
    gPool3p35_pool35_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0317 : BasePool := (.node gPool3p35_pool35_part_0285
    gPool3p35_pool35_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0318 : BasePool := (.leaf ⟨((3915,
    -4776, -4068), (-3480, -5643, 3276), (-5220, 180, -5235)), 0, 5, 16, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0319 : BasePool := (.leaf ⟨((6305,
    3170, 2210), (-1430, -2015, 6970), (3590, -6370, -1105)), 1, 0, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0320 : BasePool := (.node gPool3p35_pool35_part_0318
    gPool3p35_pool35_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0321 : BasePool := (.leaf ⟨((175,
    -6650, -3230), (3230, 2975, -5950), (6650, -1270, 2975)), 1, 0, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0322 : BasePool := (.leaf ⟨((4495, -2030,
    -5510), (-1370, 6385, -3470), (5710, 3130, 3505)), 1, 0, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0323 : BasePool := (.node gPool3p35_pool35_part_0321
    gPool3p35_pool35_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0324 : BasePool := (.node gPool3p35_pool35_part_0320
    gPool3p35_pool35_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0325 : BasePool := (.leaf ⟨((-545, -4130, -6110), (-2630,
    -5615, 4030), (-6890, 2470, -1055)), 1, 0, 14, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0326 : BasePool := (.leaf ⟨((3505, -3470, 5510), (-3130,
    -6385, -2030), (5710, -1370, -4495)), 2, 0, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0327 : BasePool := (.node gPool3p35_pool35_part_0325
    gPool3p35_pool35_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0328 : BasePool := (.leaf ⟨((1265, -5830, -4370), (-4030,
    -4255, 4510), (-6070, 1610, -3905)), 2, 0, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0329 : BasePool := (.leaf ⟨((-5105, -5150, -1450),
    (-5350,
    4895, 1450), (-50, 2050, -7105)), 2, 0, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0330 : BasePool := (.node gPool3p35_pool35_part_0328
    gPool3p35_pool35_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0331 : BasePool := (.node gPool3p35_pool35_part_0327
    gPool3p35_pool35_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0332 : BasePool := (.node gPool3p35_pool35_part_0324
    gPool3p35_pool35_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0333 : BasePool := (.leaf ⟨((-145, 590, -7370), (-3190,
    -6655, -470), (-6670, 3170, 385)),
    2, 0, 9, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0334 : BasePool := (.leaf ⟨((2095, -5570, -4390), (5930,
    -1135, 4270), (-3890, -4730, 4145)), 2, 0,
    10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0335 : BasePool := (.node gPool3p35_pool35_part_0333
    gPool3p35_pool35_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0336 : BasePool := (.leaf ⟨((-145, -1450, -7250), (3950,
    -6145, 1150), (-6250, -3850, 895)), 2,
    0, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0337 : BasePool := (.leaf ⟨((6895, 1910, 1870), (1310,
    2095,
    -6970), (-2330, 6830, 1615)), 3, 0, 4,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0338 : BasePool := (.node gPool3p35_pool35_part_0336
    gPool3p35_pool35_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0339 : BasePool := (.node gPool3p35_pool35_part_0335
    gPool3p35_pool35_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0340 : BasePool := (.leaf ⟨((-2015, 3170, 6370), (1430,
    -6305, 3590), (6970, 2210, 1105)),
    3, 0, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0341 : BasePool := (.leaf ⟨((-2785, -5930, -3430), (530,
    3505, -6490), (6830, -2690, -895)), 3, 0,
    12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0342 : BasePool := (.node gPool3p35_pool35_part_0340
    gPool3p35_pool35_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0343 : BasePool := (.leaf ⟨((-2815, 3670, -5770), (6530,
    3295, -1090), (2030, -5510, -4495)), 3,
    0, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0344 : BasePool := (.leaf ⟨((1055, -1370, 7190), (-370,
    -7265, -1330), (7310, -170, -1105)), 3, 0,
    16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0345 : BasePool := (.node gPool3p35_pool35_part_0343
    gPool3p35_pool35_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0346 : BasePool := (.node gPool3p35_pool35_part_0342
    gPool3p35_pool35_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0347 : BasePool := (.node gPool3p35_pool35_part_0339
    gPool3p35_pool35_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0348 : BasePool := (.node gPool3p35_pool35_part_0332
    gPool3p35_pool35_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0349 : BasePool := (.leaf ⟨((2305, 2210, -6670), (-890,
    7055, 2030),
    (6970, 170, 2465)), 4, 0, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0350 : BasePool := (.leaf ⟨((1025, 5950, 4270), (-6230,
    2975, -2650), (-3850,
    -3230, 5425)), 4, 0, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0351 : BasePool := (.node gPool3p35_pool35_part_0349
    gPool3p35_pool35_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0352 : BasePool := (.leaf ⟨((2255, -4310, -5570), (-4990,
    -5105, 1930),
    (-4970, 3170, -4465)), 4, 0, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0353 : BasePool := (.leaf ⟨((-895, 1150, -7250), (3850,
    -6145, -1450),
    (-6250, -3950, 145)), 4, 0, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0354 : BasePool := (.node gPool3p35_pool35_part_0352
    gPool3p35_pool35_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0355 : BasePool := (.node gPool3p35_pool35_part_0351
    gPool3p35_pool35_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0356 : BasePool := (.leaf ⟨((-3905, 1610, -6070), (4510,
    -4255, -4030), (-4370, -5830, 1265)), 4, 0, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0357 : BasePool := (.leaf ⟨((-3505, -5930, -2690), (-530,
    -2785, 6830), (-6490, 3430, 895)), 4, 0, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0358 : BasePool := (.node gPool3p35_pool35_part_0356
    gPool3p35_pool35_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0359 : BasePool := (.leaf ⟨((5185, 4730, 2330), (-1870,
    4705, -5390), (-4930, 3190, 4495)), 4, 0, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0360 : BasePool := (.leaf ⟨((-1105, -3590, 6370), (-2210,
    6305,
    3170), (-6970, -1430, -2015)), 4, 0, 17, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0361 : BasePool := (.node gPool3p35_pool35_part_0359
    gPool3p35_pool35_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0362 : BasePool := (.node gPool3p35_pool35_part_0358
    gPool3p35_pool35_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0363 : BasePool := (.node gPool3p35_pool35_part_0355
    gPool3p35_pool35_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0364 : BasePool := (.leaf ⟨((5185, 2330,
    4730), (-4930, 4495, 3190), (-1870, -5390, 4705)), 4, 0, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0365 : BasePool := (.leaf ⟨((-435, -5220,
    -5220), (-4572, -3915, 4296), (-5796, 3480, -2997)), 0, 3, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0366 : BasePool := (.node gPool3p35_pool35_part_0364
    gPool3p35_pool35_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0367 : BasePool := (.leaf ⟨((4437, 0,
    -5916), (1584, -7125, 1188), (-5700, -1980, -4275)), 0, 3, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0368 : BasePool := (.leaf ⟨((-2997, 3480,
    5796), (-4296, 3915, -4572), (-5220, -5220, 435)), 0, 3, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0369 : BasePool := (.node gPool3p35_pool35_part_0367
    gPool3p35_pool35_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0370 : BasePool := (.node gPool3p35_pool35_part_0366
    gPool3p35_pool35_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0371 : BasePool := (.leaf ⟨((6699, -2160, 2268), (0,
    5355,
    5100), (-3132, -4620, 4851)), 0, 3, 14, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0372 : BasePool := (.leaf ⟨((-2763,
    -516, 6840), (-5700, 4275, -1980), (-3816, -6012, -1995)), 0, 4, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0373 : BasePool := (.node gPool3p35_pool35_part_0371
    gPool3p35_pool35_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0374 : BasePool := (.leaf ⟨((3285, -1380, 6480), (6396,
    2547, -2700), (-1728, 6804, 2325)), 0, 4, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0375 : BasePool := (.leaf ⟨((-477, 936, 7320), (2520,
    6915,
    -720), (-6936, 2448, -765)), 0, 4, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0376 : BasePool := (.node gPool3p35_pool35_part_0374
    gPool3p35_pool35_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0377 : BasePool := (.node gPool3p35_pool35_part_0373
    gPool3p35_pool35_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0378 : BasePool := (.node gPool3p35_pool35_part_0370
    gPool3p35_pool35_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0379 : BasePool := (.node gPool3p35_pool35_part_0363
    gPool3p35_pool35_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0380 : BasePool := (.node gPool3p35_pool35_part_0348
    gPool3p35_pool35_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0381 : BasePool := (.node gPool3p35_pool35_part_0317
    gPool3p35_pool35_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0382 : BasePool := (.leaf ⟨((2805, 6120, 3060), (-6840,
    2421, 1428), (180,
    -3372, 6579)), 0, 5, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0383 : BasePool := (.leaf ⟨((-7155, 348, -1836), (-1380,
    3915, 6120), (1260, 6264,
    -3723)), 0, 5, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0384 : BasePool := (.node gPool3p35_pool35_part_0382
    gPool3p35_pool35_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0385 : BasePool := (.leaf ⟨((-765, -2448, 6936), (-720,
    -6915, -2520), (7320, -936,
    477)), 0, 5, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0386 : BasePool := (.leaf ⟨((6435, 2952, 2136), (1080,
    2595,
    -6840), (-3480, 6264, 1827)),
    0, 5, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0387 : BasePool := (.node gPool3p35_pool35_part_0385
    gPool3p35_pool35_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0388 : BasePool := (.node gPool3p35_pool35_part_0384
    gPool3p35_pool35_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0389 : BasePool := (.leaf ⟨((6165, -3372, 2304), (-4020,
    -4275, 4500), (-720,
    -5004, -5397)), 0, 5, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0390 : BasePool := (.leaf ⟨((1035, -4248, -5964), (6120,
    -2805, 3060), (-4020,
    -5364, 3123)), 0, 5, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0391 : BasePool := (.node gPool3p35_pool35_part_0389
    gPool3p35_pool35_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0392 : BasePool := (.leaf ⟨((-4725, 84, -5688), (-5100,
    3213, 4284), (2520,
    6660, -1995)), 0, 5, 14, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0393 : BasePool := (.leaf ⟨((-405, -4620, -5760), (3540,
    4941, -4212), (6480,
    -2988, 1941)), 0, 5, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0394 : BasePool := (.node gPool3p35_pool35_part_0392
    gPool3p35_pool35_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0395 : BasePool := (.node gPool3p35_pool35_part_0391
    gPool3p35_pool35_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0396 : BasePool := (.node gPool3p35_pool35_part_0388
    gPool3p35_pool35_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0397 : BasePool := (.leaf ⟨((-3915, 348, -6264), (6180,
    1485, -3780), (1080, -7236, -1077)), 0, 6, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0398 : BasePool := (.leaf ⟨((6645, -180, 3240), (-2700,
    3789,
    5748), (-1800, -6348, 3339)), 0, 6, 7, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0399 : BasePool := (.node gPool3p35_pool35_part_0397
    gPool3p35_pool35_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0400 : BasePool := (.leaf ⟨((435, 4572, -5796), (5220,
    3915,
    3480), (5220, -4296, -2997)), 0, 6, 7, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0401 : BasePool := (.leaf ⟨((405, 1056, -7308), (240,
    -7317,
    -1044),
    (-7380, -180, -435)), 0, 6, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0402 : BasePool := (.node gPool3p35_pool35_part_0400
    gPool3p35_pool35_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0403 : BasePool := (.node gPool3p35_pool35_part_0399
    gPool3p35_pool35_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0404 : BasePool := (.leaf ⟨((3285, 4356, 4992), (-5220,
    5133,
    -1044), (-4080, -3060, 5355)), 0, 6, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0405 : BasePool := (.leaf ⟨((-405, 5760, 4620), (6480,
    -1941, 2988),
    (3540, 4212, -4941)), 0, 6, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0406 : BasePool := (.node gPool3p35_pool35_part_0404
    gPool3p35_pool35_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0407 : BasePool := (.leaf ⟨((-3915, -4296, -4572), (3480,
    2997,
    -5796), (5220, -5220, 435)), 0, 6, 13, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0408 : BasePool := (.leaf ⟨((2205, 192, -7056), (6720,
    2205,
    2160),
    (2160, -7056, 483)), 0, 6, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0409 : BasePool := (.node gPool3p35_pool35_part_0407
    gPool3p35_pool35_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0410 : BasePool := (.node gPool3p35_pool35_part_0406
    gPool3p35_pool35_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0411 : BasePool := (.node gPool3p35_pool35_part_0403
    gPool3p35_pool35_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0412 : BasePool := (.node gPool3p35_pool35_part_0396
    gPool3p35_pool35_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0413 : BasePool := (.leaf ⟨((6525, 2784,
    2088), (2400, -6813, 1584), (2520, -720, -6915)), 0, 6, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0414 : BasePool := (.leaf ⟨((-2465, 4930, 4930),
    (3430, -3695, 5410), (6070, 4090, -1055)), 1, 0, 10, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0415 : BasePool := (.node gPool3p35_pool35_part_0413
    gPool3p35_pool35_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0416 : BasePool := (.leaf ⟨((-1855, 4010,
    5930), (6110, -2305, 3470), (3730, 5770, -2735)), 1, 0, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0417 : BasePool := (.leaf ⟨((1055, 7310, 370),
    (-7190, 1105, -1330), (-1370, -170, 7265)), 2, 0, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0418 : BasePool := (.node gPool3p35_pool35_part_0416
    gPool3p35_pool35_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0419 : BasePool := (.node gPool3p35_pool35_part_0415
    gPool3p35_pool35_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0420 : BasePool := (.leaf ⟨((7105,
    -1190, 1670), (-290, -6545, -3430), (2030, 3230, -6335)), 2, 0, 2, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0421 : BasePool := (.leaf ⟨((1745, -5410,
    -4730), (2410, -4145, 5630), (-6770, -2870, 785)), 2, 0, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0422 : BasePool := (.node gPool3p35_pool35_part_0420
    gPool3p35_pool35_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0423 : BasePool := (.leaf ⟨((-3695,
    -1490, 6230), (-5990, -1745, -3970), (2270, -7030, -335)), 2, 0, 13, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0424 : BasePool := (.leaf ⟨((3535,
    -2030, 6170), (1270, 7105, 1610), (-6370, 290, 3745)), 2, 0, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0425 : BasePool := (.node gPool3p35_pool35_part_0423
    gPool3p35_pool35_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0426 : BasePool := (.node gPool3p35_pool35_part_0422
    gPool3p35_pool35_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0427 : BasePool := (.node gPool3p35_pool35_part_0419
    gPool3p35_pool35_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0428 : BasePool := (.leaf ⟨((-1055, 4090, -6070), (5410,
    -3695, -3430), (-4930, -4930, -2465)), 2, 0, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0429 : BasePool := (.leaf ⟨((-1615, 5270, 4930), (4930,
    4495, -3190), (-5270, 2590, -4495)), 2, 0, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0430 : BasePool := (.node gPool3p35_pool35_part_0428
    gPool3p35_pool35_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0431 : BasePool := (.leaf ⟨((-2465, 3130, 6230), (4930,
    5455, -790), (-4930, 3890, -3905)), 2, 0, 18, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0432 : BasePool := (.leaf ⟨((2095, 5570, 4390), (-5930,
    -1135, 4270), (3890, -4730, 4145)), 3, 0, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0433 : BasePool := (.node gPool3p35_pool35_part_0431
    gPool3p35_pool35_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0434 : BasePool := (.node gPool3p35_pool35_part_0430
    gPool3p35_pool35_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0435 : BasePool := (.leaf ⟨((-145, -590, 7370), (3190,
    -6655, -470), (6670, 3170, 385)), 3, 0, 16,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0436 : BasePool := (.leaf ⟨((-625, -5150, -5270), (-4730,
    -3775, 4250), (-5650, 3730, -2975)), 4, 0, 1,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0437 : BasePool := (.node gPool3p35_pool35_part_0435
    gPool3p35_pool35_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0438 : BasePool := (.leaf ⟨((-2255, -6970, 1010), (-1870,
    1615, 6970), (-6790, 1870, -2255)), 4, 0,
    3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0439 : BasePool := (.leaf ⟨((-1025, -3850, 6230), (-4270,
    5425, 2650), (-5950, -3230, -2975)), 4, 0, 7,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0440 : BasePool := (.node gPool3p35_pool35_part_0438
    gPool3p35_pool35_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0441 : BasePool := (.node gPool3p35_pool35_part_0437
    gPool3p35_pool35_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0442 : BasePool := (.node gPool3p35_pool35_part_0434
    gPool3p35_pool35_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0443 : BasePool := (.node gPool3p35_pool35_part_0427
    gPool3p35_pool35_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0444 : BasePool := (.node gPool3p35_pool35_part_0412
    gPool3p35_pool35_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0445 : BasePool := (.leaf ⟨((2255, -5570, -4310), (-4970,
    -4465,
    3170), (-4990, 1930, -5105)), 4, 0, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0446 : BasePool := (.leaf ⟨((-1105, -2210, 6970), (-3290,
    -6145,
    -2470), (6530, -3470, -65)), 4, 0, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0447 : BasePool := (.node gPool3p35_pool35_part_0445
    gPool3p35_pool35_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0448 : BasePool := (.leaf ⟨((-2095, -6830, -1910),
    (-6970,
    1615, 1870), (-1310, 2330, -6895)), 4, 0, 13, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0449 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-3430,
    -3695, 5410), (-6070, 4090, -1055)), 4, 0, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0450 : BasePool := (.node gPool3p35_pool35_part_0448
    gPool3p35_pool35_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0451 : BasePool := (.node gPool3p35_pool35_part_0447
    gPool3p35_pool35_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0452 : BasePool := (.leaf ⟨((-145, 1450,
    -7250), (-3950, -6145, -1150), (-6250, 3850, 895)), 4, 0, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0453 : BasePool := (.leaf ⟨((-2805, -6120,
    -3060), (2088, -3915, 5916), (-6516, 1380, 3213)), 0, 3, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0454 : BasePool := (.node gPool3p35_pool35_part_0452
    gPool3p35_pool35_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0455 : BasePool := (.leaf ⟨((-867, 0,
    -7344), (3456, -6525, -408), (-6480, -3480, 765)), 0, 3, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0456 : BasePool := (.leaf ⟨((3285, -1380, -6480),
    (-132, -7245, 1476), (-6624, -540, -3243)), 0, 3, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0457 : BasePool := (.node gPool3p35_pool35_part_0455
    gPool3p35_pool35_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0458 : BasePool := (.node gPool3p35_pool35_part_0454
    gPool3p35_pool35_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0459 : BasePool := (.node gPool3p35_pool35_part_0451
    gPool3p35_pool35_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0460 : BasePool := (.leaf ⟨((-2781, 3960, -5592), (6840,
    1245, -2520), (-408, -6120, -4131)), 0, 3, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0461 : BasePool := (.leaf ⟨((-2547, 2700, 6396), (6804,
    2325, 1728), (-1380, 6480, -3285)), 0, 3, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0462 : BasePool := (.node gPool3p35_pool35_part_0460
    gPool3p35_pool35_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0463 : BasePool := (.leaf ⟨((1269, 6840, 2508), (6840,
    -1995, 1980), (2508, 1980, -6669)), 0, 3, 14, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0464 : BasePool := (.leaf ⟨((2205, 5760, 4080), (-2304,
    -3453, 6120), (6672, -3096, 765)), 0, 4, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0465 : BasePool := (.node gPool3p35_pool35_part_0463
    gPool3p35_pool35_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0466 : BasePool := (.node gPool3p35_pool35_part_0462
    gPool3p35_pool35_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0467 : BasePool := (.leaf ⟨((3213, -4284, -5100), (-3780,
    -5835, 2520), (-5484, 1512, -4725)), 0, 4, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0468 : BasePool := (.leaf ⟨((-2997, 4296, 5220), (3480,
    -3915, 5220), (5796, 4572, -435)), 0, 4, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0469 : BasePool := (.node gPool3p35_pool35_part_0467
    gPool3p35_pool35_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0470 : BasePool := (.leaf ⟨((-651, -2232, 7020), (5832,
    4149, 1860), (-4500, 5700, 1395)), 0, 4, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0471 : BasePool := (.leaf ⟨((6165, 1836, 3648), (-180,
    -6477, 3564), (4080, -3060, -5355)), 0, 5, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0472 : BasePool := (.node gPool3p35_pool35_part_0470
    gPool3p35_pool35_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0473 : BasePool := (.node gPool3p35_pool35_part_0469
    gPool3p35_pool35_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0474 : BasePool := (.node gPool3p35_pool35_part_0466
    gPool3p35_pool35_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0475 : BasePool := (.node gPool3p35_pool35_part_0459
    gPool3p35_pool35_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0476 : BasePool := (.leaf ⟨((6165, 2988, 2784), (-180,
    5235,
    -5220), (-4080, 4284, 4437)),
    0, 5, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0477 : BasePool := (.leaf ⟨((-5835, -4536, 252), (-2520,
    3573, 5964), (-3780, 4620, -4365)), 0, 5,
    6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0478 : BasePool := (.node gPool3p35_pool35_part_0476
    gPool3p35_pool35_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0479 : BasePool := (.leaf ⟨((-1995, 2520, 6660), (2520,
    -6219, 3108), (6660, 3108, 819)), 0, 5,
    7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0480 : BasePool := (.leaf ⟨((5235, 3276, 4068), (-180,
    -5643, 4776), (5220, -3480, -3915)), 0, 5, 7,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0481 : BasePool := (.node gPool3p35_pool35_part_0479
    gPool3p35_pool35_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0482 : BasePool := (.node gPool3p35_pool35_part_0478
    gPool3p35_pool35_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0483 : BasePool := (.leaf ⟨((1395, 180, -7260), (-4500,
    -5781, -1008), (-5700, 4608, -981)),
    0, 5, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0484 : BasePool := (.leaf ⟨((-405, 1584, 7212), (5760,
    4587,
    -684), (-4620, 5580, -1485)), 0, 5,
    12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0485 : BasePool := (.node gPool3p35_pool35_part_0483
    gPool3p35_pool35_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0486 : BasePool := (.leaf ⟨((-1995, -3816, 6012), (6840,
    -2763, 516), (1980, 5700, 4275)), 0, 5,
    15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0487 : BasePool := (.leaf ⟨((765, -4968, -5424), (-6120,
    2595, -3240), (4080, 4824, -3843)), 0, 5, 17,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0488 : BasePool := (.node gPool3p35_pool35_part_0486
    gPool3p35_pool35_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0489 : BasePool := (.node gPool3p35_pool35_part_0485
    gPool3p35_pool35_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0490 : BasePool := (.node gPool3p35_pool35_part_0482
    gPool3p35_pool35_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0491 : BasePool := (.leaf ⟨((-5355, 3564, -3648), (-3060,
    -6477, -1836), (-4080, 180,
    6165)), 0, 5, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0492 : BasePool := (.leaf ⟨((1395, 4212, -5916), (-7020,
    2325, 0), (1860, 5616, 4437)), 0,
    6, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0493 : BasePool := (.node gPool3p35_pool35_part_0491
    gPool3p35_pool35_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0494 : BasePool := (.leaf ⟨((-6915, -2448, -936), (720,
    765,
    -7320), (2520, -6936, -477)), 0,
    6, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0495 : BasePool := (.leaf ⟨((1395, -4212, 5916), (7020,
    2325, 0), (-1860, 5616, 4437)), 0, 6, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0496 : BasePool := (.node gPool3p35_pool35_part_0494
    gPool3p35_pool35_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0497 : BasePool := (.node gPool3p35_pool35_part_0493
    gPool3p35_pool35_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0498 : BasePool := (.leaf ⟨((5355, 1428, 4896), (-780,
    7245,
    -1260), (-5040, 396, 5397)), 0, 6, 10,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0499 : BasePool := (.leaf ⟨((2205, -192, 7056), (-6720,
    2205, 2160), (-2160, -7056, 483)), 0, 6, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0500 : BasePool := (.node gPool3p35_pool35_part_0498
    gPool3p35_pool35_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0501 : BasePool := (.leaf ⟨((-4255, -4030, -4510),
    (-5830,
    1265, 4370), (-1610, 6070, -3905)), 1, 0, 15,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0502 : BasePool := (.leaf ⟨((-3295, -370, -6610), (-4570,
    -5215, 2570), (-4790, 5230, 2095)), 1, 0, 15,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0503 : BasePool := (.node gPool3p35_pool35_part_0501
    gPool3p35_pool35_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0504 : BasePool := (.node gPool3p35_pool35_part_0500
    gPool3p35_pool35_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0505 : BasePool := (.node gPool3p35_pool35_part_0497
    gPool3p35_pool35_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0506 : BasePool := (.node gPool3p35_pool35_part_0490
    gPool3p35_pool35_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0507 : BasePool := (.node gPool3p35_pool35_part_0475
    gPool3p35_pool35_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0508 : BasePool := (.node gPool3p35_pool35_part_0444
    gPool3p35_pool35_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0509 : BasePool := (.node gPool3p35_pool35_part_0381
    gPool3p35_pool35_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p35_pool35_part_0510 : BasePool := (.node gPool3p35_pool35_part_0254
    gPool3p35_pool35_part_0509)

/-- Generated certificate root. -/
noncomputable def pool35 : BasePool := gPool3p35_pool35_part_0510

theorem pool35_ok : poolValid 17 29 dirs17 dirs29 pool35 = true := by
  decide +kernel

end Sun273568.Quad.Geo3
