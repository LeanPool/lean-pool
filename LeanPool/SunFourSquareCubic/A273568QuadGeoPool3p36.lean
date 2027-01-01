/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable3

/-! # Quad Geo Pool3p36 -/

@[expose] public section

namespace Sun273568.Quad.Geo3
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool36` for the quad geo pool3p36 case. -/
noncomputable abbrev gPool3p36_pool36Part0000 : BasePool := (.leaf ⟨((175, -3230, 6650), (6650,
    2975, 1270), (-3230, 5950, 2975)), 2, 0, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0001 : BasePool := (.leaf ⟨((-2785, 5930, 3430), (-530,
    3505,
    -6490), (-6830, -2690, -895)), 2, 0, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0002 : BasePool := (.node gPool3p36_pool36Part0000
    gPool3p36_pool36Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0003 : BasePool := (.leaf ⟨((2975, 6650, 1270), (-3230,
    175,
    6650), (5950, -3230, 2975)), 2, 0, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0004 : BasePool := (.leaf ⟨((1025, 4270, 5950), (-3850,
    5425, -3230),
    (-6230, -2650, 2975)), 4, 0, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0005 : BasePool := (.node gPool3p36_pool36Part0003
    gPool3p36_pool36Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0006 : BasePool := (.node gPool3p36_pool36Part0002
    gPool3p36_pool36Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0007 : BasePool := (.leaf ⟨((6385, 3470, 1370), (3130,
    -3505, -5710), (-2030, 5510, -4495)), 4, 0, 15, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0008 : BasePool := (.leaf ⟨((-145, 1450, -7250), (6050,
    -4145, -950), (-4250, -5950, -1105)), 4, 0, 16, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0009 : BasePool := (.node gPool3p36_pool36Part0007
    gPool3p36_pool36Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0010 : BasePool := (.leaf ⟨((-405, -6720, -3060),
    (7152, 405, -1836), (1836, -3060, 6477)), 0, 3, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0011 : BasePool := (.leaf ⟨((-765, 3480, -6480), (-408,
    -6525, -3456), (-7344, 0, 867)), 0, 3, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0012 : BasePool := (.node gPool3p36_pool36Part0010
    gPool3p36_pool36Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0013 : BasePool := (.node gPool3p36_pool36Part0009
    gPool3p36_pool36Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0014 : BasePool := (.node gPool3p36_pool36Part0006
    gPool3p36_pool36Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0015 : BasePool := (.leaf ⟨((-6579, -1428,
    -3060), (-3372, 2421, 6120), (-180, 6840, -2805)), 0, 4, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0016 : BasePool := (.leaf ⟨((6915, -720, 2520),
    (-1584, -6813, 2400), (2088, -2784, -6525)), 0, 4, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0017 : BasePool := (.node gPool3p36_pool36Part0015
    gPool3p36_pool36Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0018 : BasePool := (.leaf ⟨((-981, 1008,
    7260), (4608, 5781, -180), (-5700, 4500, -1395)), 0, 4, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0019 : BasePool := (.leaf ⟨((-7245, -396,
    -1428), (-1260, 5397, 4896), (780, 5040, -5355)), 0, 5, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0020 : BasePool := (.node gPool3p36_pool36Part0018
    gPool3p36_pool36Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0021 : BasePool := (.node gPool3p36_pool36Part0017
    gPool3p36_pool36Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0022 : BasePool := (.leaf ⟨((435,
    4284, 6012), (5220, -4437, 2784), (5220, 4080, -3285)), 0, 5, 2, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0023 : BasePool := (.leaf ⟨((-4725, 2568,
    -5076), (-3480, 3915, 5220), (4500, 5724, -1293)), 0, 5, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0024 : BasePool := (.node gPool3p36_pool36Part0022
    gPool3p36_pool36Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0025 : BasePool := (.leaf ⟨((5355, 5040,
    -780), (0, -1131, -7308), (-5100, 5292, -819)), 0, 5, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0026 : BasePool := (.leaf ⟨((405, -1056, 7308),
    (-240, -7317, -1044), (7380, -180, -435)), 0, 6, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0027 : BasePool := (.node gPool3p36_pool36Part0025
    gPool3p36_pool36Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0028 : BasePool := (.node gPool3p36_pool36Part0024
    gPool3p36_pool36Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0029 : BasePool := (.node gPool3p36_pool36Part0021
    gPool3p36_pool36Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0030 : BasePool := (.node gPool3p36_pool36Part0014
    gPool3p36_pool36Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0031 : BasePool := (.leaf ⟨((4063, 5950, 1666), (-1330,
    -1105, 7190), (6034, -4250, 463)), 1, 3, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0032 : BasePool := (.leaf ⟨((-2015, -1430, 6970), (3194,
    -6655, -442), (6358, 2890, 2431)), 1, 3, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0033 : BasePool := (.node gPool3p36_pool36Part0031
    gPool3p36_pool36Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0034 : BasePool := (.leaf ⟨((-271, 4730, 5678), (2822,
    -5185, 4454), (6830, 2330, -1615)), 1, 3, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0035 : BasePool := (.leaf ⟨((-1265, 4030, 6070), (-6994,
    1055, -2158), (-2042, -6110, 3631)), 1, 3, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0036 : BasePool := (.node gPool3p36_pool36Part0034
    gPool3p36_pool36Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0037 : BasePool := (.node gPool3p36_pool36Part0033
    gPool3p36_pool36Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0038 : BasePool := (.leaf ⟨((2975, 5270, 4250), (406,
    4495,
    -5858), (-6758, 2590, 1519)), 1, 3, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0039 : BasePool := (.leaf ⟨((-6337, -1150, -3634),
    (-1150,
    -6145, 3950), (-3634, 3950, 5087)), 1, 3, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0040 : BasePool := (.node gPool3p36_pool36Part0038
    gPool3p36_pool36Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0041 : BasePool := (.leaf ⟨((-929, 4990, -5378), (-622,
    -5455, -4954), (-7310, -170, 1105)), 1, 3, 10,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0042 : BasePool := (.leaf ⟨((-5215, -370, -5230), (686,
    7265, -1198), (5198, -1330, -5089)), 1, 3, 11,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0043 : BasePool := (.node gPool3p36_pool36Part0041
    gPool3p36_pool36Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0044 : BasePool := (.node gPool3p36_pool36Part0040
    gPool3p36_pool36Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0045 : BasePool := (.node gPool3p36_pool36Part0037
    gPool3p36_pool36Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0046 : BasePool := (.leaf ⟨((-5887, -1450, -4234),
    (-2870,
    -4145, 5410), (-3434,
    5950, 2737)), 1, 3, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0047 : BasePool := (.leaf ⟨((-527, -4310, 5986), (-6970,
    2255, 1010), (-2414, -5570,
    -4223)), 1, 3, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0048 : BasePool := (.node gPool3p36_pool36Part0046
    gPool3p36_pool36Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0049 : BasePool := (.leaf ⟨((6001, 3730, 2182), (782,
    2735,
    -6826), (-4250, 5770,
    1825)), 1, 3, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0050 : BasePool := (.leaf ⟨((-2015, -1430, 6970), (-6998,
    -911, -2210), (1286, -7198,
    -1105)), 1, 4, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0051 : BasePool := (.node gPool3p36_pool36Part0049
    gPool3p36_pool36Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0052 : BasePool := (.node gPool3p36_pool36Part0048
    gPool3p36_pool36Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0053 : BasePool := (.leaf ⟨((-3647, 2446, 5950), (-3746,
    4753, -4250),
    (-5230, -5110, -1105)), 1, 4, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0054 : BasePool := (.leaf ⟨((3745, 4990, 3970), (-2062,
    -3409, 6230),
    (6034, -4262, -335)), 1, 4, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0055 : BasePool := (.node gPool3p36_pool36Part0053
    gPool3p36_pool36Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0056 : BasePool := (.leaf ⟨((1135, -5930, 4270), (442,
    4369,
    5950),
    (-7294, -658, 1025)), 1, 4, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0057 : BasePool := (.leaf ⟨((2527, -2486, 6490), (-5786,
    3073, 3430), (-3850,
    -6250, -895)), 1, 4, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0058 : BasePool := (.node gPool3p36_pool36Part0056
    gPool3p36_pool36Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0059 : BasePool := (.node gPool3p36_pool36Part0055
    gPool3p36_pool36Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0060 : BasePool := (.node gPool3p36_pool36Part0052
    gPool3p36_pool36Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0061 : BasePool := (.node gPool3p36_pool36Part0045
    gPool3p36_pool36Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0062 : BasePool := (.node gPool3p36_pool36Part0030
    gPool3p36_pool36Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0063 : BasePool := (.leaf ⟨((4927, -4286,
    -3470), (4814, 1073, 5510), (-2690, -5930, 3505)), 1, 4, 5, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0064 : BasePool := (.leaf ⟨((-6815, -2030,
    -2030), (1778, 1121, -7090), (2254, -7022, -545)), 1, 4, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0065 : BasePool := (.node gPool3p36_pool36Part0063
    gPool3p36_pool36Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0066 : BasePool := (.leaf ⟨((-3535,
    -6370, -1270), (2078, -2479, 6650), (-6154, 2822, 2975)), 1, 4, 8, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0067 : BasePool := (.leaf ⟨((-4769, 142,
    5650), (-5570, 1135, -4730), (-958, -7306, -625)), 1, 4, 8, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0068 : BasePool := (.node gPool3p36_pool36Part0066
    gPool3p36_pool36Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0069 : BasePool := (.node gPool3p36_pool36Part0065
    gPool3p36_pool36Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0070 : BasePool := (.leaf ⟨((3409, -4262, 4990), (6230,
    335,
    -3970), (2062, 6034, 3745)), 1, 4, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0071 : BasePool := (.leaf ⟨((-4097,
    -4454, -4250), (3046, -5903, 3250), (-5350, 50, 5105)), 1, 4, 9, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0072 : BasePool := (.node gPool3p36_pool36Part0070
    gPool3p36_pool36Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0073 : BasePool := (.leaf ⟨((-2927,
    -4814, -4790), (-5714, -1073, 4570), (-3670, 5510, -3295)), 1, 4, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0074 : BasePool := (.leaf ⟨((-527,
    -2414, 6970), (-6914, -2273, -1310), (2570, -6610, -2095)), 1, 4, 11, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0075 : BasePool := (.node gPool3p36_pool36Part0073
    gPool3p36_pool36Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0076 : BasePool := (.node gPool3p36_pool36Part0072
    gPool3p36_pool36Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0077 : BasePool := (.node gPool3p36_pool36Part0069
    gPool3p36_pool36Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0078 : BasePool := (.leaf ⟨((1073, 4286, 5930), (-4814,
    4927, -2690), (-5510, -3470, 3505)), 1, 4, 12,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0079 : BasePool := (.leaf ⟨((-3793, 2774, -5710), (-6326,
    -2207, 3130), (-530, 6490, 3505)), 1, 4, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0080 : BasePool := (.node gPool3p36_pool36Part0078
    gPool3p36_pool36Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0081 : BasePool := (.leaf ⟨((1105, 5110, 5230), (-4522,
    -3679, 4550), (5746, -3878, 2575)), 1, 4, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0082 : BasePool := (.leaf ⟨((5105, -3250, 4250), (50,
    5903,
    4454), (-5350, -3046, 4097)), 1, 5, 1, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0083 : BasePool := (.node gPool3p36_pool36Part0081
    gPool3p36_pool36Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0084 : BasePool := (.node gPool3p36_pool36Part0080
    gPool3p36_pool36Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0085 : BasePool := (.leaf ⟨((145, 4894, 5542), (6670,
    2305,
    -2210), (-3190, 5042, -4369)), 1, 5, 1, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0086 : BasePool := (.leaf ⟨((785, -7162, -1666), (2870,
    1841, -6562), (6770, 50, 2975)), 1, 5, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0087 : BasePool := (.node gPool3p36_pool36Part0085
    gPool3p36_pool36Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0088 : BasePool := (.leaf ⟨((-2095, -694, 7058), (-2570,
    -6785, -1430), (6610, -2858, 1681)), 1, 5, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0089 : BasePool := (.leaf ⟨((-3535, -5326, -3718),
    (-6370,
    2015, 3170), (-1270, 4718, -5551)), 1, 5, 6, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0090 : BasePool := (.node gPool3p36_pool36Part0088
    gPool3p36_pool36Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0091 : BasePool := (.node gPool3p36_pool36Part0087
    gPool3p36_pool36Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0092 : BasePool := (.node gPool3p36_pool36Part0084
    gPool3p36_pool36Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0093 : BasePool := (.node gPool3p36_pool36Part0077
    gPool3p36_pool36Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0094 : BasePool := (.leaf ⟨((-7265, 1198, -686), (-1330,
    -5089, 5198), (370, 5230, 5215)),
    1, 5, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0095 : BasePool := (.leaf ⟨((-4495, -1090, -5770),
    (-4930,
    -3247, 4454), (-3190, 6554, 1247)), 1,
    5, 9, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0096 : BasePool := (.node gPool3p36_pool36Part0094
    gPool3p36_pool36Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0097 : BasePool := (.leaf ⟨((-145, 2630, -6910), (1450,
    -6767, -2606), (-7250, -1406, -383)),
    1, 5, 10, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0098 : BasePool := (.leaf ⟨((-1745, -1490, 7030), (-6770,
    2767, -1094), (-2410, -6694, -2017)), 1,
    5, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0099 : BasePool := (.node gPool3p36_pool36Part0097
    gPool3p36_pool36Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0100 : BasePool := (.node gPool3p36_pool36Part0096
    gPool3p36_pool36Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0101 : BasePool := (.leaf ⟨((-1055, 5626, -4682), (-1370,
    4495, 5710), (7190, 1682,
    401)), 1, 5, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0102 : BasePool := (.leaf ⟨((-7105, -1954, -622), (2030,
    -6385, -3130), (290, -3178, 6671)),
    1, 5, 12, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0103 : BasePool := (.node gPool3p36_pool36Part0101
    gPool3p36_pool36Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0104 : BasePool := (.leaf ⟨((-4945, 2870, -4690), (-2870,
    4033, 5494), (4690, 5494,
    -1583)), 1, 5, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0105 : BasePool := (.leaf ⟨((-1265, -6866, -2438), (4370,
    1265, -5830), (5830, -2438,
    3841)), 1, 5, 15, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0106 : BasePool := (.node gPool3p36_pool36Part0104
    gPool3p36_pool36Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0107 : BasePool := (.node gPool3p36_pool36Part0103
    gPool3p36_pool36Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0108 : BasePool := (.node gPool3p36_pool36Part0100
    gPool3p36_pool36Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0109 : BasePool := (.leaf ⟨((-2975, 4558, -5006), (5950,
    4369,
    442), (3230, -3850, -5425)), 1, 5, 17, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0110 : BasePool := (.leaf ⟨((-4655, 2290, -5270), (-4610,
    -5537,
    1666), (-3430, 4334, 4913)), 1, 6, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0111 : BasePool := (.node gPool3p36_pool36Part0109
    gPool3p36_pool36Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0112 : BasePool := (.leaf ⟨((1855, -350, 7150), (-3730,
    6257,
    1274), (-6110, -3926, 1393)), 1, 6, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0113 : BasePool := (.leaf ⟨((-2815, 2294, -6442), (-3670,
    -6385,
    -670), (-5770, 2942, 3569)), 1, 6, 6, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0114 : BasePool := (.node gPool3p36_pool36Part0112
    gPool3p36_pool36Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0115 : BasePool := (.node gPool3p36_pool36Part0111
    gPool3p36_pool36Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0116 : BasePool := (.leaf ⟨((1055, 698, 7286), (-4090,
    6161, 2), (-6070, -4030, 1265)), 1, 6, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0117 : BasePool := (.leaf ⟨((-4495, 1370, -5710), (3190,
    6607,
    -926), (4930, -3026, -4607)), 1, 6, 12, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0118 : BasePool := (.node gPool3p36_pool36Part0116
    gPool3p36_pool36Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0119 : BasePool := (.leaf ⟨((-7105, -622, -1954), (290,
    6671, -3178), (2030, -3130, -6385)), 1, 6, 15, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0120 : BasePool := (.leaf ⟨((7265, -502, 1286), (-170,
    6511,
    3502), (-1370, -3470, 6385)), 1, 6, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0121 : BasePool := (.node gPool3p36_pool36Part0119
    gPool3p36_pool36Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0122 : BasePool := (.node gPool3p36_pool36Part0118
    gPool3p36_pool36Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0123 : BasePool := (.node gPool3p36_pool36Part0115
    gPool3p36_pool36Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0124 : BasePool := (.node gPool3p36_pool36Part0108
    gPool3p36_pool36Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0125 : BasePool := (.node gPool3p36_pool36Part0093
    gPool3p36_pool36Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0126 : BasePool := (.node gPool3p36_pool36Part0062
    gPool3p36_pool36Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0127 : BasePool := (.leaf ⟨((7055, -286, 2198), (-1870,
    -4705, 5390), (1190, -5698, -4561)), 1, 6, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0128 : BasePool := (.leaf ⟨((-545, 2410, -6970), (-5878,
    4079, 1870), (4454, 5678, 1615)), 2, 4, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0129 : BasePool := (.node gPool3p36_pool36Part0127
    gPool3p36_pool36Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0130 : BasePool := (.leaf ⟨((1247, -6946, -2210), (-754,
    -2353, 6970), (-7250, -950, -1105)), 2, 4, 4, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0131 : BasePool := (.leaf ⟨((-1025, 3850, 6230), (2198,
    -5839, 3970), (6986, 2402, -335)), 2, 4, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0132 : BasePool := (.node gPool3p36_pool36Part0130
    gPool3p36_pool36Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0133 : BasePool := (.node gPool3p36_pool36Part0129
    gPool3p36_pool36Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0134 : BasePool := (.leaf ⟨((4655, 5510, 1630), (-2842,
    4031, -5510), (-4994, 2842, 4655)), 2, 4, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0135 : BasePool := (.leaf ⟨((-1423, 314, -7250), (-6886,
    2273, 1450), (2290, 7030, -145)), 2, 4, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0136 : BasePool := (.node gPool3p36_pool36Part0134
    gPool3p36_pool36Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0137 : BasePool := (.leaf ⟨((335, 2270, 7030), (562,
    7009,
    -2290), (-7366, 638, 145)), 2, 4, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0138 : BasePool := (.leaf ⟨((3409,
    -4262, -4990), (6230, 335, 3970), (-2062, -6034, 3745)), 2, 4, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0139 : BasePool := (.node gPool3p36_pool36Part0137
    gPool3p36_pool36Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0140 : BasePool := (.node gPool3p36_pool36Part0136
    gPool3p36_pool36Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0141 : BasePool := (.node gPool3p36_pool36Part0133
    gPool3p36_pool36Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0142 : BasePool := (.leaf ⟨((-6161, -2, -4090), (-4030,
    1265, 6070), (698, 7286, -1055)), 2, 4, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0143 : BasePool := (.leaf ⟨((2513, -3634, -5930), (6766,
    2737, 1190), (1610, -5830, 4255)), 2, 4, 10, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0144 : BasePool := (.node gPool3p36_pool36Part0142
    gPool3p36_pool36Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0145 : BasePool := (.leaf ⟨((7105, -290, 2030), (622,
    -6671,
    -3130), (1954, 3178, -6385)), 2, 4, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0146 : BasePool := (.leaf ⟨((1297, 1654, -7090), (-6154,
    4097, -170), (3890, 5930, 2095)), 2, 4, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0147 : BasePool := (.node gPool3p36_pool36Part0145
    gPool3p36_pool36Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0148 : BasePool := (.node gPool3p36_pool36Part0144
    gPool3p36_pool36Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0149 : BasePool := (.leaf ⟨((-2785, 530, -6830), (-6302,
    -3089, 2330), (-2686, 6698, 1615)), 2, 4,
    12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0150 : BasePool := (.leaf ⟨((-4961, 898, -5410), (-4930,
    2465, 4930), (2402, 6914, -1055)), 2, 4, 13,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0151 : BasePool := (.node gPool3p36_pool36Part0149
    gPool3p36_pool36Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0152 : BasePool := (.leaf ⟨((785, 2870, -6770), (-7162,
    1841, -50), (1666, 6562, 2975)), 2, 4, 13,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0153 : BasePool := (.leaf ⟨((5249, 4118, 3190), (4730,
    -5665, -470), (2182, 2374, -6655)), 2, 4, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0154 : BasePool := (.node gPool3p36_pool36Part0152
    gPool3p36_pool36Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0155 : BasePool := (.node gPool3p36_pool36Part0151
    gPool3p36_pool36Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0156 : BasePool := (.node gPool3p36_pool36Part0148
    gPool3p36_pool36Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0157 : BasePool := (.node gPool3p36_pool36Part0141
    gPool3p36_pool36Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0158 : BasePool := (.leaf ⟨((7009, -362, 2330), (-1850,
    -5375, 4730), (1462, -5066,
    -5185)), 2, 4, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0159 : BasePool := (.leaf ⟨((-3793, 2774, 5710), (-6326,
    -2207, -3130), (530, -6490,
    3505)), 2, 4, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0160 : BasePool := (.node gPool3p36_pool36Part0158
    gPool3p36_pool36Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0161 : BasePool := (.leaf ⟨((-6655, 590, -3170), (-1538,
    5809, 4310), (2834, 4538,
    -5105)), 2, 4, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0162 : BasePool := (.leaf ⟨((2975, 4250, -5270), (4102,
    -5711, -2290), (-5386, -2002,
    -4655)), 2, 4, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0163 : BasePool := (.node gPool3p36_pool36Part0161
    gPool3p36_pool36Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0164 : BasePool := (.node gPool3p36_pool36Part0160
    gPool3p36_pool36Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0165 : BasePool := (.leaf ⟨((-3103, -5146, -4310),
    (-6554,
    1297, 3170),
    (-1450, 5150, -5105)), 2, 4, 15, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0166 : BasePool := (.leaf ⟨((5185, -2330, 4730), (-1462,
    -7009, -1850),
    (5066, 362, -5375)), 2, 4, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0167 : BasePool := (.node gPool3p36_pool36Part0165
    gPool3p36_pool36Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0168 : BasePool := (.leaf ⟨((4097, -3046, 5350), (-4454,
    -5903, 50),
    (4250, -3250, -5105)), 2, 4, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0169 : BasePool := (.leaf ⟨((-1615, 4454, -5678), (-2330,
    5185, 4730),
    (6830, 2822, 271)), 2, 5, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0170 : BasePool := (.node gPool3p36_pool36Part0168
    gPool3p36_pool36Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0171 : BasePool := (.node gPool3p36_pool36Part0167
    gPool3p36_pool36Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0172 : BasePool := (.node gPool3p36_pool36Part0164
    gPool3p36_pool36Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0173 : BasePool := (.leaf ⟨((3905, 6230, 790), (6070,
    -3983, 1406), (1610, -94, -7217)), 2, 5, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0174 : BasePool := (.leaf ⟨((4255, -518, 6026), (1610,
    7199,
    -518), (-5830, 1610, 4255)), 2, 5, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0175 : BasePool := (.node gPool3p36_pool36Part0173
    gPool3p36_pool36Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0176 : BasePool := (.leaf ⟨((545, 362, 7366), (6890,
    2609,
    -638), (-2630, 6910, -145)), 2, 5, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0177 : BasePool := (.leaf ⟨((1055, 2402, -6914), (-5410,
    4961, 898),
    (4930, 4930, 2465)), 2, 5, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0178 : BasePool := (.node gPool3p36_pool36Part0176
    gPool3p36_pool36Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0179 : BasePool := (.node gPool3p36_pool36Part0175
    gPool3p36_pool36Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0180 : BasePool := (.leaf ⟨((-175, -3382, 6574), (-6650,
    -2801, -1618), (3230, -5950, -2975)), 2, 5, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0181 : BasePool := (.leaf ⟨((6415, -1946, 3122), (3430,
    895,
    -6490), (1330, 7078, 1679)), 2, 5, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0182 : BasePool := (.node gPool3p36_pool36Part0180
    gPool3p36_pool36Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0183 : BasePool := (.leaf ⟨((5345, 2030, 4690), (4130,
    -5713,
    -2234), (3010, 4234, -5263)), 2, 5, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0184 : BasePool := (.leaf ⟨((-1025, -2198, 6986), (-3850,
    -5839,
    -2402), (6230, -3970, -335)), 2, 5, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0185 : BasePool := (.node gPool3p36_pool36Part0183
    gPool3p36_pool36Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0186 : BasePool := (.node gPool3p36_pool36Part0182
    gPool3p36_pool36Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0187 : BasePool := (.node gPool3p36_pool36Part0179
    gPool3p36_pool36Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0188 : BasePool := (.node gPool3p36_pool36Part0172
    gPool3p36_pool36Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0189 : BasePool := (.node gPool3p36_pool36Part0157
    gPool3p36_pool36Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0190 : BasePool := (.leaf ⟨((-145, 7250, 1450), (-2290,
    -1423, 6886), (7030, -314, 2273)), 2, 5, 12, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0191 : BasePool := (.leaf ⟨((5185, -2822, 4454), (4570,
    5521, -1822), (-2630, 4030, 5615)), 2, 5, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0192 : BasePool := (.node gPool3p36_pool36Part0190
    gPool3p36_pool36Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0193 : BasePool := (.leaf ⟨((-2975, 6154, 2822), (1270,
    3535, -6370), (-6650, -2078, -2479)), 2, 5, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0194 : BasePool := (.leaf ⟨((1105, 6694, 2942), (-6970,
    65,
    2470), (2210, -3142, 6319)), 2, 5, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0195 : BasePool := (.node gPool3p36_pool36Part0193
    gPool3p36_pool36Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0196 : BasePool := (.node gPool3p36_pool36Part0192
    gPool3p36_pool36Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0197 : BasePool := (.leaf ⟨((3695, -4930, 4090), (2270,
    5423, 4486), (-5990, -986, 4223)), 2, 6, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0198 : BasePool := (.leaf ⟨((-4945, 518, -5474), (-5110,
    -3151, 4318), (-2030, 6670, 2465)), 2, 6, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0199 : BasePool := (.node gPool3p36_pool36Part0197
    gPool3p36_pool36Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0200 : BasePool := (.leaf ⟨((-2095, 5930, -3890), (-170,
    -4097, -6154), (-7090, -1654, 1297)), 2, 6, 7, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0201 : BasePool := (.leaf ⟨((-1745, -4730, -5410),
    (-5990,
    4033, -1594), (3970, 4006, -4783)), 2, 6, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0202 : BasePool := (.node gPool3p36_pool36Part0200
    gPool3p36_pool36Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0203 : BasePool := (.node gPool3p36_pool36Part0199
    gPool3p36_pool36Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0204 : BasePool := (.node gPool3p36_pool36Part0196
    gPool3p36_pool36Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0205 : BasePool := (.leaf ⟨((3425, -22, -6554), (-6550,
    -271, -3422), (-230, 7390, -145)),
    2, 6, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0206 : BasePool := (.leaf ⟨((-145, 638, 7366), (6910,
    -2609,
    362), (2630, 6890, -545)), 2, 6, 14,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0207 : BasePool := (.node gPool3p36_pool36Part0205
    gPool3p36_pool36Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0208 : BasePool := (.leaf ⟨((-895, 926, 7282), (-670,
    7295,
    -1010), (-7310, -782, -799)), 2, 6, 15,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0209 : BasePool := (.leaf ⟨((335, -562, 7366), (-2270,
    7009,
    638), (-7030, -2290, 145)), 2, 6, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0210 : BasePool := (.node gPool3p36_pool36Part0208
    gPool3p36_pool36Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0211 : BasePool := (.node gPool3p36_pool36Part0207
    gPool3p36_pool36Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0212 : BasePool := (.leaf ⟨((-7055, 1930, -1090), (-170,
    -4097, -6154), (-2210, -5846, 3953)), 2,
    6, 17, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0213 : BasePool := (.leaf ⟨((-5489, -4090, -2798), (-502,
    -3695, 6386), (-4930, 4930, 2465)), 3, 3,
    5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0214 : BasePool := (.node gPool3p36_pool36Part0212
    gPool3p36_pool36Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0215 : BasePool := (.leaf ⟨((-1073, -670, -7286), (7250,
    895, -1150), (986, -7310, 527)), 3, 3,
    6, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0216 : BasePool := (.leaf ⟨((-5887, -3290, -3034), (1450,
    -6145, 3850), (-4234, 2470, 5537)), 3, 3, 6,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0217 : BasePool := (.node gPool3p36_pool36Part0215
    gPool3p36_pool36Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0218 : BasePool := (.node gPool3p36_pool36Part0214
    gPool3p36_pool36Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0219 : BasePool := (.node gPool3p36_pool36Part0211
    gPool3p36_pool36Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0220 : BasePool := (.node gPool3p36_pool36Part0204
    gPool3p36_pool36Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0221 : BasePool := (.leaf ⟨((4417, -2650, -5306), (-5930,
    -1855, -4010),
    (106, 6650, -3233)), 3, 3, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0222 : BasePool := (.leaf ⟨((-1679, 3950, 6022), (5378,
    -3425, 3746), (4790,
    5230, -2095)), 3, 3, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0223 : BasePool := (.node gPool3p36_pool36Part0221
    gPool3p36_pool36Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0224 : BasePool := (.leaf ⟨((5249, 3190, 4118), (4618,
    -145,
    -5774), (-2410,
    6670, -2095)), 3, 3, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0225 : BasePool := (.leaf ⟨((-6721, -1910, -2422), (1078,
    -6895, 2446), (-2890,
    1870, 6545)), 3, 3, 12, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0226 : BasePool := (.node gPool3p36_pool36Part0224
    gPool3p36_pool36Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0227 : BasePool := (.node gPool3p36_pool36Part0223
    gPool3p36_pool36Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0228 : BasePool := (.leaf ⟨((-2255, 5570, -4310), (-6974,
    -1135,
    2182), (982, 4730, 5599)), 3, 3, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0229 : BasePool := (.leaf ⟨((-97, -7154, -1870), (-6754,
    847, -2890),
    (3010, 1670, -6545)), 3, 4, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0230 : BasePool := (.node gPool3p36_pool36Part0228
    gPool3p36_pool36Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0231 : BasePool := (.leaf ⟨((961, 6602, 3190), (-5270,
    -1615, 4930),
    (5098, -2914, 4495)), 3, 4, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0232 : BasePool := (.leaf ⟨((-2095, 6610, 2570), (7058,
    1681, 1430), (694,
    2858, -6785)), 3, 4, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0233 : BasePool := (.node gPool3p36_pool36Part0231
    gPool3p36_pool36Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0234 : BasePool := (.node gPool3p36_pool36Part0230
    gPool3p36_pool36Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0235 : BasePool := (.node gPool3p36_pool36Part0227
    gPool3p36_pool36Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0236 : BasePool := (.leaf ⟨((3647, -3746, -5230), (-2446,
    4753, -5110), (5950, 4250, 1105)), 3, 4, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0237 : BasePool := (.leaf ⟨((335, -6230, -3970), (4262,
    3409,
    -4990), (6034, -2062, 3745)), 3, 4, 7, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0238 : BasePool := (.node gPool3p36_pool36Part0236
    gPool3p36_pool36Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0239 : BasePool := (.leaf ⟨((4367, 5794, 1430), (-4706,
    4433,
    -3590), (-3670, 1210, 6305)), 3, 4, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0240 : BasePool := (.leaf ⟨((2305, 4010, 5770), (-6442,
    3631, 50),
    (-2806, -5042, 4625)), 3, 4, 10, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0241 : BasePool := (.node gPool3p36_pool36Part0239
    gPool3p36_pool36Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0242 : BasePool := (.node gPool3p36_pool36Part0238
    gPool3p36_pool36Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0243 : BasePool := (.leaf ⟨((-3775, -5150, -3730), (562,
    -4591, 5770), (-6334, 2662, 2735)), 3, 4, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0244 : BasePool := (.leaf ⟨((2017, 1094, 7030), (6694,
    -2767,
    -1490), (2410, 6770, -1745)), 3, 4, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0245 : BasePool := (.node gPool3p36_pool36Part0243
    gPool3p36_pool36Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0246 : BasePool := (.leaf ⟨((-2849, 1982, -6530), (-290,
    -7105, -2030), (-6818, -526, 2815)), 3, 4, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0247 : BasePool := (.leaf ⟨((-3295, -4790, -4570), (4262,
    -5441, 2630), (-5066, -1462, 5185)), 3, 4, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0248 : BasePool := (.node gPool3p36_pool36Part0246
    gPool3p36_pool36Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0249 : BasePool := (.node gPool3p36_pool36Part0245
    gPool3p36_pool36Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0250 : BasePool := (.node gPool3p36_pool36Part0242
    gPool3p36_pool36Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0251 : BasePool := (.node gPool3p36_pool36Part0235
    gPool3p36_pool36Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0252 : BasePool := (.node gPool3p36_pool36Part0220
    gPool3p36_pool36Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0253 : BasePool := (.node gPool3p36_pool36Part0189
    gPool3p36_pool36Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0254 : BasePool := (.node gPool3p36_pool36Part0126
    gPool3p36_pool36Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0255 : BasePool := (.leaf ⟨((-3631, -2042, 6110), (-6070,
    -1265, -4030), (2158, -6994, -1055)), 3,
    4, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0256 : BasePool := (.leaf ⟨((3905, 4930, 3890), (4370,
    -5423, 2486), (4510, 986, -5777)), 3, 5, 3,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0257 : BasePool := (.node gPool3p36_pool36Part0255
    gPool3p36_pool36Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0258 : BasePool := (.leaf ⟨((-1615, -4454, 5678), (2330,
    5185, 4730), (-6830, 2822, 271)), 3, 5, 3,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0259 : BasePool := (.leaf ⟨((895, 5270, 5110), (6250,
    -3247,
    2254), (3850, 4046, -4847)), 3, 5, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0260 : BasePool := (.node gPool3p36_pool36Part0258
    gPool3p36_pool36Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0261 : BasePool := (.node gPool3p36_pool36Part0257
    gPool3p36_pool36Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0262 : BasePool := (.leaf ⟨((-2255, -1870, 6790), (4990,
    4607, 2926), (-4970, 5474, -143)), 3, 5,
    3, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0263 : BasePool := (.leaf ⟨((-3695, 1778, 6154), (1490,
    -6671, 2822), (6230, 2650, 2975)), 3, 5, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0264 : BasePool := (.node gPool3p36_pool36Part0262
    gPool3p36_pool36Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0265 : BasePool := (.leaf ⟨((145, 5510, 4930), (-6250,
    -2543, 3026), (3950, -4226, 4607)), 3, 5, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0266 : BasePool := (.leaf ⟨((4705, 5390, 1870), (-1870,
    -833, 7106), (5390, -4994, 833)), 3, 5, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0267 : BasePool := (.node gPool3p36_pool36Part0265
    gPool3p36_pool36Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0268 : BasePool := (.node gPool3p36_pool36Part0264
    gPool3p36_pool36Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0269 : BasePool := (.node gPool3p36_pool36Part0261
    gPool3p36_pool36Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0270 : BasePool := (.leaf ⟨((2465, -986, 6902), (6070,
    3905,
    -1610), (-3430, 6202, 2111)), 3, 5, 6,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0271 : BasePool := (.leaf ⟨((-6385, 1954, -3178), (-2030,
    -7105, -290), (-3130, 622, 6671)), 3, 5, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0272 : BasePool := (.node gPool3p36_pool36Part0270
    gPool3p36_pool36Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0273 : BasePool := (.leaf ⟨((-2255, -106, 7042), (4970,
    5215, 1670), (-4990, 5242, -1519)), 3, 5, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0274 : BasePool := (.leaf ⟨((625, -958, 7306), (5650,
    4769,
    142), (-4730, 5570, 1135)), 3, 5, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0275 : BasePool := (.node gPool3p36_pool36Part0273
    gPool3p36_pool36Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0276 : BasePool := (.node gPool3p36_pool36Part0272
    gPool3p36_pool36Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0277 : BasePool := (.leaf ⟨((1855, 4406, -5642), (-4570,
    5215, 2570), (5510, 2842, 4031)), 3, 5, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0278 : BasePool := (.leaf ⟨((145, -2290, 7030), (7250,
    1423,
    314), (-1450, 6886, 2273)), 3, 5, 9, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0279 : BasePool := (.node gPool3p36_pool36Part0277
    gPool3p36_pool36Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0280 : BasePool := (.leaf ⟨((1025, -6818, -2674), (5950,
    -799, 4318), (-4270, -2750, 5375)), 3, 5, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0281 : BasePool := (.leaf ⟨((2095, -2410, 6670), (4390,
    5903, 754), (-5570, 3746, 3103)), 3, 5, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0282 : BasePool := (.node gPool3p36_pool36Part0280
    gPool3p36_pool36Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0283 : BasePool := (.node gPool3p36_pool36Part0279
    gPool3p36_pool36Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0284 : BasePool := (.node gPool3p36_pool36Part0276
    gPool3p36_pool36Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0285 : BasePool := (.node gPool3p36_pool36Part0269
    gPool3p36_pool36Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0286 : BasePool := (.leaf ⟨((-2305, 5770, 4010), (-6970,
    -1343, -2074), (-890, -4426,
    5857)), 3, 5, 12, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0287 : BasePool := (.leaf ⟨((-1025, 2198, -6986), (3850,
    -5839, -2402), (-6230, -3970,
    -335)), 3, 5, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0288 : BasePool := (.node gPool3p36_pool36Part0286
    gPool3p36_pool36Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0289 : BasePool := (.leaf ⟨((-145, -7250, -1450), (2290,
    -1423, 6886), (-7030,
    -314, 2273)), 3, 5, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0290 : BasePool := (.leaf ⟨((1105, -6694, -2942), (6970,
    65,
    2470), (-2210, -3142,
    6319)), 3, 5, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0291 : BasePool := (.node gPool3p36_pool36Part0289
    gPool3p36_pool36Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0292 : BasePool := (.node gPool3p36_pool36Part0288
    gPool3p36_pool36Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0293 : BasePool := (.leaf ⟨((2465, -6242, -3106), (4930,
    -769, 5458),
    (-4930, -3890, 3905)), 3, 5, 18, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0294 : BasePool := (.leaf ⟨((-1745, 4730, 5410), (5990,
    4033, -1594),
    (-3970, 4006, -4783)), 3, 6, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0295 : BasePool := (.node gPool3p36_pool36Part0293
    gPool3p36_pool36Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0296 : BasePool := (.leaf ⟨((2785, -5782, -3674), (5930,
    49,
    4418),
    (-3430, -4610, 4655)), 3, 6, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0297 : BasePool := (.leaf ⟨((-2575, -2114, 6602), (5230,
    -5215, 370), (4550,
    4798, 3311)), 3, 6, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0298 : BasePool := (.node gPool3p36_pool36Part0296
    gPool3p36_pool36Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0299 : BasePool := (.node gPool3p36_pool36Part0295
    gPool3p36_pool36Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0300 : BasePool := (.node gPool3p36_pool36Part0292
    gPool3p36_pool36Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0301 : BasePool := (.leaf ⟨((1055, 2470, 6890), (-2470,
    6673,
    -2014), (-6890, -2014, 1777)), 3, 6, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0302 : BasePool := (.leaf ⟨((-4945, -1442, 5306), (-4690,
    4831,
    -3058), (-2870, -5410, -4145)), 3, 6, 9, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0303 : BasePool := (.node gPool3p36_pool36Part0301
    gPool3p36_pool36Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0304 : BasePool := (.leaf ⟨((2015, -3038, 6434), (-6370,
    2209, 3038), (-3170, -6370, -2015)), 3, 6, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0305 : BasePool := (.leaf ⟨((3905, -1610, -6070), (790,
    7217,
    -1406), (6230, 94, 3983)), 3, 6, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0306 : BasePool := (.node gPool3p36_pool36Part0304
    gPool3p36_pool36Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0307 : BasePool := (.node gPool3p36_pool36Part0303
    gPool3p36_pool36Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0308 : BasePool := (.leaf ⟨((-5215, -4130, -3230),
    (-1646, 5615, -4522), (4978, -2470, -4879)), 4, 3, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0309 : BasePool := (.leaf ⟨((-1055, -2470, 6890),
    (7306, 65, 1142), (-442, 6970, 2431)), 4, 3, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0310 : BasePool := (.node gPool3p36_pool36Part0308
    gPool3p36_pool36Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0311 : BasePool := (.leaf ⟨((-4975, -4730, -2750),
    (2134, 1745, -6862), (5038, -5410, 191)), 4, 3, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0312 : BasePool := (.leaf ⟨((-5903, -3250, -3046), (50,
    -5105, 5350), (-4454, 4250, 4097)), 4, 3, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0313 : BasePool := (.node gPool3p36_pool36Part0311
    gPool3p36_pool36Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0314 : BasePool := (.node gPool3p36_pool36Part0310
    gPool3p36_pool36Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0315 : BasePool := (.node gPool3p36_pool36Part0307
    gPool3p36_pool36Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0316 : BasePool := (.node gPool3p36_pool36Part0300
    gPool3p36_pool36Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0317 : BasePool := (.node gPool3p36_pool36Part0285
    gPool3p36_pool36Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0318 : BasePool := (.leaf ⟨((3793, 530, 6326), (-5710,
    3505,
    3130), (-2774, -6490, 2207)), 4, 3, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0319 : BasePool := (.leaf ⟨((-401, 3470, 6518), (-4318,
    5185, -3026), (-5990, -3970, 1745)), 4, 3, 9, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0320 : BasePool := (.node gPool3p36_pool36Part0318
    gPool3p36_pool36Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0321 : BasePool := (.leaf ⟨((-2639, -6670, -1798), (5198,
    -3185, 4186), (-4550, 230, 5825)), 4, 3, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0322 : BasePool := (.leaf ⟨((1601, -5930, -4118), (1882,
    4415, -5626), (6970, 170, 2465)), 4, 3, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0323 : BasePool := (.node gPool3p36_pool36Part0321
    gPool3p36_pool36Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0324 : BasePool := (.node gPool3p36_pool36Part0320
    gPool3p36_pool36Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0325 : BasePool := (.leaf ⟨((191, -2750, 6862), (5038,
    -4975, -2134), (5410, 4730, 1745)), 4, 3, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0326 : BasePool := (.leaf ⟨((-3505, -530, 6490), (-1406,
    -7135, -1342), (6358, -1870, 3281)), 4, 3, 12, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0327 : BasePool := (.node gPool3p36_pool36Part0325
    gPool3p36_pool36Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0328 : BasePool := (.leaf ⟨((527, -7310, -986), (1150,
    -895,
    7250), (-7286, -670, 1073)), 4, 3, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0329 : BasePool := (.leaf ⟨((-1519, 2590, -6758), (-5858,
    -4495, -406), (-4250, 5270, 2975)), 4, 3, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0330 : BasePool := (.node gPool3p36_pool36Part0328
    gPool3p36_pool36Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0331 : BasePool := (.node gPool3p36_pool36Part0327
    gPool3p36_pool36Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0332 : BasePool := (.node gPool3p36_pool36Part0324
    gPool3p36_pool36Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0333 : BasePool := (.leaf ⟨((5345, -2030, 4690), (-4046,
    2465, 5678), (-3122, -6670, 671)),
    4, 3, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0334 : BasePool := (.leaf ⟨((5729, 3430, 3178), (-4522,
    2785, 5146), (1190, -5930, 4255)), 4, 3,
    17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0335 : BasePool := (.node gPool3p36_pool36Part0333
    gPool3p36_pool36Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0336 : BasePool := (.leaf ⟨((2785, -2686, 6302), (6830,
    1615, -2330), (-530, 6698, 3089)), 4, 5,
    2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0337 : BasePool := (.leaf ⟨((1055, 442, 7306), (6890,
    2431,
    -1142), (-2470, 6970, -65)), 4, 5, 2, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0338 : BasePool := (.node gPool3p36_pool36Part0336
    gPool3p36_pool36Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0339 : BasePool := (.node gPool3p36_pool36Part0335
    gPool3p36_pool36Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0340 : BasePool := (.leaf ⟨((-1055, -5410, -4930),
    (-7310,
    527, 986), (-370, 5014, -5423)), 4, 5,
    4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0341 : BasePool := (.leaf ⟨((4145, 1450, 5950), (-2870,
    -5887, 3434), (5410, -4234, -2737)), 4, 5, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0342 : BasePool := (.node gPool3p36_pool36Part0340
    gPool3p36_pool36Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0343 : BasePool := (.leaf ⟨((1745, 418, 7174), (-1490,
    -7201, 782), (7030, -1630, -1615)), 4, 5, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0344 : BasePool := (.leaf ⟨((2815, 6398, 2414), (-2030,
    -1711, 6902), (6530, -3290, 1105)), 4, 5, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0345 : BasePool := (.node gPool3p36_pool36Part0343
    gPool3p36_pool36Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0346 : BasePool := (.node gPool3p36_pool36Part0342
    gPool3p36_pool36Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0347 : BasePool := (.node gPool3p36_pool36Part0339
    gPool3p36_pool36Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0348 : BasePool := (.node gPool3p36_pool36Part0332
    gPool3p36_pool36Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0349 : BasePool := (.leaf ⟨((-3185, 3818, 5474), (230,
    -5999, 4318), (6670, 2030,
    2465)), 4, 5, 4, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0350 : BasePool := (.leaf ⟨((145, -4894, -5542), (-6670,
    2305, -2210), (3190, 5042,
    -4369)), 4, 5, 4, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0351 : BasePool := (.node gPool3p36_pool36Part0349
    gPool3p36_pool36Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0352 : BasePool := (.leaf ⟨((-3505, -3470, -5510),
    (-2690,
    -4927, 4814), (-5930,
    4286, 1073)), 4, 5, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0353 : BasePool := (.leaf ⟨((4895, 1450, 5350), (5350,
    -3103, -4054), (1450, 6554,
    -3103)), 4, 5, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0354 : BasePool := (.node gPool3p36_pool36Part0352
    gPool3p36_pool36Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0355 : BasePool := (.node gPool3p36_pool36Part0351
    gPool3p36_pool36Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0356 : BasePool := (.leaf ⟨((-4465, 1798, 5614), (4970,
    -2639, 4798),
    (3170, 6670, 385)), 4, 5, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0357 : BasePool := (.leaf ⟨((-6385, -2294, -2942), (3670,
    -2815, -5770), (670,
    -6442, 3569)), 4, 5, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0358 : BasePool := (.node gPool3p36_pool36Part0356
    gPool3p36_pool36Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0359 : BasePool := (.leaf ⟨((-3535, 5326, 3718), (6370,
    2015, 3170), (1270,
    4718, -5551)), 4, 5, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0360 : BasePool := (.leaf ⟨((2785, -814, -6802), (-530,
    7295, -1090), (6830, 898,
    2689)), 4, 5, 7, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0361 : BasePool := (.node gPool3p36_pool36Part0359
    gPool3p36_pool36Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0362 : BasePool := (.node gPool3p36_pool36Part0358
    gPool3p36_pool36Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0363 : BasePool := (.node gPool3p36_pool36Part0355
    gPool3p36_pool36Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0364 : BasePool := (.leaf ⟨((-895, -6638, -3134), (2690,
    2641,
    -6362), (6830, -1910, 2095)), 4, 5, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0365 : BasePool := (.leaf ⟨((6655, 1538, 2834), (590,
    5809,
    -4538),
    (-3170, 4310, 5105)), 4, 5, 11, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0366 : BasePool := (.node gPool3p36_pool36Part0364
    gPool3p36_pool36Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0367 : BasePool := (.leaf ⟨((-1745, 1490, -7030), (6770,
    2767,
    -1094), (2410, -6694, -2017)), 4, 5, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0368 : BasePool := (.leaf ⟨((2095, -6670, -2410), (5570,
    3103,
    -3746), (4390, -754, 5903)), 4, 5, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0369 : BasePool := (.node gPool3p36_pool36Part0367
    gPool3p36_pool36Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0370 : BasePool := (.node gPool3p36_pool36Part0366
    gPool3p36_pool36Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0371 : BasePool := (.leaf ⟨((65, 6694, 3142), (-6970,
    1105, -2210), (-2470, -2942, 6319)), 4, 5, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0372 : BasePool := (.leaf ⟨((-3505, 6082, 2326), (-5710,
    -1601, -4418), (-3130, -3890, 5455)), 4, 5, 15, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0373 : BasePool := (.node gPool3p36_pool36Part0371
    gPool3p36_pool36Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0374 : BasePool := (.leaf ⟨((-5455, -3590, -3470),
    (3130, -6463, 1766), (-3890, -166, 6287)), 4, 5, 16, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0375 : BasePool := (.leaf ⟨((6545, -2570, 2290),
    (-1190, 2927, 6686), (-3230, -6286, 2177)), 4, 5, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0376 : BasePool := (.node gPool3p36_pool36Part0374
    gPool3p36_pool36Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0377 : BasePool := (.node gPool3p36_pool36Part0373
    gPool3p36_pool36Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0378 : BasePool := (.node gPool3p36_pool36Part0370
    gPool3p36_pool36Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0379 : BasePool := (.node gPool3p36_pool36Part0363
    gPool3p36_pool36Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0380 : BasePool := (.node gPool3p36_pool36Part0348
    gPool3p36_pool36Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0381 : BasePool := (.node gPool3p36_pool36Part0317
    gPool3p36_pool36Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0382 : BasePool := (.leaf ⟨((1615, 782, -7174), (4930,
    5249,
    1682), (5270, -5150, 625)), 4, 5, 17,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0383 : BasePool := (.leaf ⟨((2465, -6386, -2798), (4930,
    3695, -4090), (4930, -502, 5489)), 4, 5, 18, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0384 : BasePool := (.node gPool3p36_pool36Part0382
    gPool3p36_pool36Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0385 : BasePool := (.leaf ⟨((3695, 4090, 4930), (-5990,
    4223, 986), (-2270, -4486, 5423)), 4, 6, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0386 : BasePool := (.leaf ⟨((785, 406, 7342), (-2870,
    6815,
    -70), (-6770, -2842, 881)), 4, 6, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0387 : BasePool := (.node gPool3p36_pool36Part0385
    gPool3p36_pool36Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0388 : BasePool := (.node gPool3p36_pool36Part0384
    gPool3p36_pool36Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0389 : BasePool := (.leaf ⟨((5825, -2546, 3778), (-2270,
    3695, 5990), (-3950, -5878, 2129)), 4, 6, 8, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0390 : BasePool := (.leaf ⟨((545, -2030, 7090), (6110,
    -3857, -1574), (4130, 5974, 1393)), 4, 6, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0391 : BasePool := (.node gPool3p36_pool36Part0389
    gPool3p36_pool36Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0392 : BasePool := (.leaf ⟨((-3505, 922, -6446), (5510,
    4321, -2378), (3470, -5930, -2735)), 4, 6, 9, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0393 : BasePool := (.leaf ⟨((-4495, 406, -5858), (5270,
    -2975, -4250), (-2590, -6758, 1519)), 4, 6, 10, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0394 : BasePool := (.node gPool3p36_pool36Part0392
    gPool3p36_pool36Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0395 : BasePool := (.node gPool3p36_pool36Part0391
    gPool3p36_pool36Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0396 : BasePool := (.node gPool3p36_pool36Part0388
    gPool3p36_pool36Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0397 : BasePool := (.leaf ⟨((-4255, -2606, 5458), (-5630,
    4145, -2410), (-2210, -5542, -4369)), 4,
    6, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0398 : BasePool := (.leaf ⟨((625, -1126, -7282), (4730,
    5665, -470), (5650, -4618, 1199)), 4, 6, 11,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0399 : BasePool := (.node gPool3p36_pool36Part0397
    gPool3p36_pool36Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0400 : BasePool := (.leaf ⟨((-1105, -4250, 5950), (5110,
    -4753, -2446), (5230, 3746, 3647)), 4, 6,
    14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0401 : BasePool := (.leaf ⟨((-2095, 4390, -5570), (2410,
    5903, 3746), (6670, -754, -3103)), 4, 6, 14,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0402 : BasePool := (.node gPool3p36_pool36Part0400
    gPool3p36_pool36Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0403 : BasePool := (.node gPool3p36_pool36Part0399
    gPool3p36_pool36Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0404 : BasePool := (.leaf ⟨((895, -6250, -3850), (5270,
    3247, -4046), (5110, -2254, 4847)),
    4, 6, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0405 : BasePool := (.leaf ⟨((1855, 5930, 4010), (2650,
    -4417, 5306), (6650, 106, -3233)), 4, 6,
    16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0406 : BasePool := (.node gPool3p36_pool36Part0404
    gPool3p36_pool36Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0407 : BasePool := (.leaf ⟨((1105, -1330, 7190), (5950,
    -4063, -1666), (4250, 6034, 463)), 4, 6,
    17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0408 : BasePool := (.leaf ⟨((-1105, 6550, 3250), (170,
    -3263, 6634), (7310, 1066, 337)), 4, 6, 18,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0409 : BasePool := (.node gPool3p36_pool36Part0407
    gPool3p36_pool36Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0410 : BasePool := (.node gPool3p36_pool36Part0406
    gPool3p36_pool36Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0411 : BasePool := (.node gPool3p36_pool36Part0403
    gPool3p36_pool36Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0412 : BasePool := (.node gPool3p36_pool36Part0396
    gPool3p36_pool36Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0413 : BasePool := (.leaf ⟨((-1105, -2210, -6970), (170,
    -7055, 2210),
    (-7310, 170, 1105)), 3, 0, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0414 : BasePool := (.leaf ⟨((6545, -1190, -3230), (1870,
    7055, 1190), (2890,
    -1870, 6545)), 4, 0, 0, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0415 : BasePool := (.node gPool3p36_pool36Part0413
    gPool3p36_pool36Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0416 : BasePool := (.leaf ⟨((-1073, 5510, 4814), (7250,
    145,
    1450), (986,
    4930, -5423)), 4, 3, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0417 : BasePool := (.leaf ⟨((145, -1450, 7250), (-6670,
    3103, 754), (-3190, -6554,
    -1247)), 4, 5, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0418 : BasePool := (.node gPool3p36_pool36Part0416
    gPool3p36_pool36Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0419 : BasePool := (.node gPool3p36_pool36Part0415
    gPool3p36_pool36Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0420 : BasePool := (.leaf ⟨((-145, 6670, -3190), (7366,
    -145, -638),
    (-638, -3190, -6641)), 3, 3, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0421 : BasePool := (.leaf ⟨((3103, -754, 6670), (-6554,
    1247, 3190), (-1450,
    -7250, -145)), 3, 4, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0422 : BasePool := (.node gPool3p36_pool36Part0420
    gPool3p36_pool36Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0423 : BasePool := (.leaf ⟨((4495, 1682, 5626), (-3190,
    -5249, 4118), (4930,
    -4930, -2465)), 3, 5, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0424 : BasePool := (.leaf ⟨((-1105, 2210, 6970), (-170,
    -7055, 2210), (7310, 170,
    1105)), 2, 0, 0, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0425 : BasePool := (.node gPool3p36_pool36Part0423
    gPool3p36_pool36Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0426 : BasePool := (.node gPool3p36_pool36Part0422
    gPool3p36_pool36Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0427 : BasePool := (.node gPool3p36_pool36Part0419
    gPool3p36_pool36Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0428 : BasePool := (.leaf ⟨((-145, 1450, -7250), (-4930,
    -5423,
    -986), (-5510, 4814, 1073)), 4, 6, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0429 : BasePool := (.leaf ⟨((5887, -1450, 4234), (-290,
    -7105, -2030),
    (4466, 1450, -5713)), 3, 3, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0430 : BasePool := (.node gPool3p36_pool36Part0428
    gPool3p36_pool36Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0431 : BasePool := (.leaf ⟨((1105, -6902, 2414), (170,
    2465,
    6970),
    (-7310, -986, 527)), 2, 5, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0432 : BasePool := (.leaf ⟨((1105, 6902, -2414), (-170,
    2465, 6970), (7310,
    -986, 527)), 3, 5, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0433 : BasePool := (.node gPool3p36_pool36Part0431
    gPool3p36_pool36Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0434 : BasePool := (.node gPool3p36_pool36Part0430
    gPool3p36_pool36Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0435 : BasePool := (.leaf ⟨((-1615, -4454, -5678),
    (-5270,
    -3247,
    4046), (-4930, 4930, -2465)), 4, 6, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0436 : BasePool := (.leaf ⟨((-1105, -7310, 170), (-5950,
    799, -4318),
    (4250, -782, -6001)), 3, 5, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0437 : BasePool := (.node gPool3p36_pool36Part0435
    gPool3p36_pool36Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0438 : BasePool := (.leaf ⟨((-2975, 3230, -5950), (6562,
    2975,
    -1666), (1666, -5950, -4063)), 4, 3, 0, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0439 : BasePool := (.leaf ⟨((1105, 4250, -5950), (-170,
    -6001,
    -4318), (-7310, 782, -799)), 4, 5, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0440 : BasePool := (.node gPool3p36_pool36Part0438
    gPool3p36_pool36Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0441 : BasePool := (.node gPool3p36_pool36Part0437
    gPool3p36_pool36Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0442 : BasePool := (.node gPool3p36_pool36Part0434
    gPool3p36_pool36Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0443 : BasePool := (.node gPool3p36_pool36Part0427
    gPool3p36_pool36Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0444 : BasePool := (.node gPool3p36_pool36Part0412
    gPool3p36_pool36Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0445 : BasePool := (.leaf ⟨((-3915, 1380, -6120), (-5220,
    3285, 4080), (3480, 6480, -765)), 0, 0, 1, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0446 : BasePool := (.leaf ⟨((-2465, 6902, 986), (170,
    1105,
    -7310), (-6970, -2414, -527)), 4, 5, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0447 : BasePool := (.node gPool3p36_pool36Part0445
    gPool3p36_pool36Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0448 : BasePool := (.leaf ⟨((1995, 1980, 6840), (6660,
    1995,
    -2520), (-2520, 6840, -1245)), 0, 0, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0449 : BasePool := (.leaf ⟨((4725, -3480, -4500), (2520,
    6525, -2400), (5100, 0, 5355)), 0, 0, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0450 : BasePool := (.node gPool3p36_pool36Part0448
    gPool3p36_pool36Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0451 : BasePool := (.node gPool3p36_pool36Part0447
    gPool3p36_pool36Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0452 : BasePool := (.leaf ⟨((5423, 4930, 986), (4114,
    -5185,
    3298), (2890, -1870, -6545)), 3, 3, 0, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0453 : BasePool := (.leaf ⟨((-5355, 4080, 3060), (-5040,
    -3555, -4080), (-780, -5040, 5355)), 0, 0, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0454 : BasePool := (.node gPool3p36_pool36Part0452
    gPool3p36_pool36Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0455 : BasePool := (.leaf ⟨((405, 240, -7380), (6480,
    -3555,
    240), (-3540, -6480, -405)), 0, 0, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0456 : BasePool := (.leaf ⟨((-3905, -1610, 6070), (-4510,
    -4255, -4030), (4370, -5830, 1265)), 1, 0, 12, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0457 : BasePool := (.node gPool3p36_pool36Part0455
    gPool3p36_pool36Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0458 : BasePool := (.node gPool3p36_pool36Part0454
    gPool3p36_pool36Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0459 : BasePool := (.node gPool3p36_pool36Part0451
    gPool3p36_pool36Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0460 : BasePool := (.leaf ⟨((-435, 5220, 5220), (-180,
    -5235, 5220), (7380, 180, 435)), 0, 0, 8,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0461 : BasePool := (.leaf ⟨((-435, 180, 7380), (5220,
    5235,
    180), (-5220, 5220, -435)), 0, 0, 13, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0462 : BasePool := (.node gPool3p36_pool36Part0460
    gPool3p36_pool36Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0463 : BasePool := (.leaf ⟨((1395, 7020, 1860), (7260,
    -1395, -180), (180, 1860, -7155)), 0, 0, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0464 : BasePool := (.leaf ⟨((-6165, -720, 4020), (-4080,
    765, -6120), (180, -7320, -1035)), 0, 0, 14, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0465 : BasePool := (.node gPool3p36_pool36Part0463
    gPool3p36_pool36Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0466 : BasePool := (.node gPool3p36_pool36Part0462
    gPool3p36_pool36Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0467 : BasePool := (.leaf ⟨((-6785, -1430, -2570), (2270,
    -6655, -2290), (-1870, -2890, 6545)), 1,
    0, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0468 : BasePool := (.leaf ⟨((-785, -5630, -4730), (-2870,
    -4145, 5410), (-6770, 2410, -1745)), 1, 0,
    12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0469 : BasePool := (.node gPool3p36_pool36Part0467
    gPool3p36_pool36Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0470 : BasePool := (.leaf ⟨((3505, 530, 6490), (-5930,
    -2785, 3430), (2690, -6830, -895)), 3, 0,
    11, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0471 : BasePool := (.leaf ⟨((-1105, -950, -7250), (-5950,
    -4145, 1450), (-4250, 6050, -145)), 4, 0, 17,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0472 : BasePool := (.node gPool3p36_pool36Part0470
    gPool3p36_pool36Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0473 : BasePool := (.node gPool3p36_pool36Part0469
    gPool3p36_pool36Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0474 : BasePool := (.node gPool3p36_pool36Part0466
    gPool3p36_pool36Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0475 : BasePool := (.node gPool3p36_pool36Part0459
    gPool3p36_pool36Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0476 : BasePool := (.leaf ⟨((-4725, -5484, -1512),
    (-5100,
    3213, 4284),
    (-2520, 3780, -5835)), 0, 5, 15, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0477 : BasePool := (.leaf ⟨((3075, -1800, -6480), (1800,
    -6645, 2700),
    (-6480, -2700, -2325)), 0, 0, 13, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0478 : BasePool := (.node gPool3p36_pool36Part0476
    gPool3p36_pool36Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0479 : BasePool := (.leaf ⟨((-2255, 6970, -1010), (1870,
    1615,
    6970), (6790, 1870, -2255)), 1, 0, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0480 : BasePool := (.leaf ⟨((-5185, 5270, 170), (-670,
    -895,
    7310),
    (5230, 5110, 1105)), 1, 0, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0481 : BasePool := (.node gPool3p36_pool36Part0479
    gPool3p36_pool36Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0482 : BasePool := (.node gPool3p36_pool36Part0478
    gPool3p36_pool36Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0483 : BasePool := (.leaf ⟨((4415, 5930, 170), (-5630,
    4255,
    -2210), (-1870, 1190, 7055)), 1, 0, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0484 : BasePool := (.leaf ⟨((-6655, -3190, 470), (590,
    -145,
    7370),
    (-3170, 6670, 385)), 1, 0, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0485 : BasePool := (.node gPool3p36_pool36Part0483
    gPool3p36_pool36Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0486 : BasePool := (.leaf ⟨((-2305, 6110, 3470), (4010,
    -1855, 5930),
    (5770, 3730, -2735)), 1, 0, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0487 : BasePool := (.leaf ⟨((2255, 4310, 5570), (4990,
    -5105, 1930), (4970,
    3170, -4465)), 1, 0, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0488 : BasePool := (.node gPool3p36_pool36Part0486
    gPool3p36_pool36Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0489 : BasePool := (.node gPool3p36_pool36Part0485
    gPool3p36_pool36Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0490 : BasePool := (.node gPool3p36_pool36Part0482
    gPool3p36_pool36Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0491 : BasePool := (.leaf ⟨((2095, -4790, -5230), (-6610,
    -3295, 370), (-2570, 4570, -5215)), 2, 0, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0492 : BasePool := (.leaf ⟨((-145, 7250, 1450), (-6250,
    -895,
    3850), (3950, -1150, 6145)), 2, 0, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0493 : BasePool := (.node gPool3p36_pool36Part0491
    gPool3p36_pool36Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0494 : BasePool := (.leaf ⟨((-4655, -1630, -5510),
    (-5270,
    -1615, 4930), (-2290, 7030, -145)), 3, 0, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0495 : BasePool := (.leaf ⟨((-625, 5650, 4730), (5270,
    -2975,
    4250), (5150, 3730, -3775)), 3, 0, 9, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0496 : BasePool := (.node gPool3p36_pool36Part0494
    gPool3p36_pool36Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0497 : BasePool := (.node gPool3p36_pool36Part0493
    gPool3p36_pool36Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0498 : BasePool := (.leaf ⟨((-545, 4130, -6110),
    (2630, -5615, -4030), (-6890, -2470, -1055)), 3, 0, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0499 : BasePool := (.leaf ⟨((-3695, 1490, -6230),
    (5990, -1745, -3970), (-2270, -7030, -335)), 3, 0, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0500 : BasePool := (.node gPool3p36_pool36Part0498
    gPool3p36_pool36Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0501 : BasePool := (.leaf ⟨((5215, 1670,
    -4970), (-3230, 6545, -1190), (4130, 3010, 5345)), 3, 0, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0502 : BasePool := (.leaf ⟨((-5105, 5150, 1450),
    (5350, 4895, 1450), (50, 2050, -7105)), 3, 0, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0503 : BasePool := (.node gPool3p36_pool36Part0501
    gPool3p36_pool36Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0504 : BasePool := (.node gPool3p36_pool36Part0500
    gPool3p36_pool36Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0505 : BasePool := (.node gPool3p36_pool36Part0497
    gPool3p36_pool36Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0506 : BasePool := (.node gPool3p36_pool36Part0490
    gPool3p36_pool36Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0507 : BasePool := (.node gPool3p36_pool36Part0475
    gPool3p36_pool36Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0508 : BasePool := (.node gPool3p36_pool36Part0444
    gPool3p36_pool36Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0509 : BasePool := (.node gPool3p36_pool36Part0381
    gPool3p36_pool36Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p36_pool36Part0510 : BasePool := (.node gPool3p36_pool36Part0254
    gPool3p36_pool36Part0509)

/-- Generated certificate root. -/
noncomputable def pool36 : BasePool := gPool3p36_pool36Part0510

theorem pool36_ok : poolValid 17 29 dirs17 dirs29 pool36 = true := by
  decide +kernel

end Sun273568.Quad.Geo3
