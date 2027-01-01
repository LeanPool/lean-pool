/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable3

/-! # Quad Geo Pool3p62 -/

@[expose] public section

namespace Sun273568.Quad.Geo3
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool62` for the quad geo pool3p62 case. -/
noncomputable abbrev gPool3p62_pool62_part_0000 : BasePool := (.leaf ⟨((-65, -6530, 3470), (-6970,
    -1105, -2210), (2470, -3290, -6145)), 2, 0, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0001 : BasePool := (.leaf ⟨((2975, 5950, -3230), (1270,
    2975,
    6650), (6650, -3230, 175)), 4, 0, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0002 : BasePool := (.node gPool3p62_pool62_part_0000
    gPool3p62_pool62_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0003 : BasePool := (.leaf ⟨((2465, 6970, -170), (-6670,
    2305,
    -2210), (-2030, 890, 7055)), 4, 0, 4, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0004 : BasePool := (.leaf ⟨((-145, 7030, 2290), (4930,
    -1615, 5270),
    (5510, 1630, -4655)), 4, 0, 13, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0005 : BasePool := (.node gPool3p62_pool62_part_0003
    gPool3p62_pool62_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0006 : BasePool := (.node gPool3p62_pool62_part_0002
    gPool3p62_pool62_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0007 : BasePool := (.leaf ⟨((-5643, 2676, -3960), (4620,
    1485, -5580), (-1224, -6732, -2805)), 0, 1, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0008 : BasePool := (.leaf ⟨((2735, 5930, -3470), (3730,
    1855, 6110), (5770, -4010, -2305)), 2, 0, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0009 : BasePool := (.node gPool3p62_pool62_part_0007
    gPool3p62_pool62_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0010 : BasePool := (.leaf ⟨((-6385, 2030, 3130), (1370,
    -4495, 5710), (3470, 5510, 3505)), 2, 0, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0011 : BasePool := (.leaf ⟨((-1827, 3480, -6264), (2136,
    6435,
    2952), (6840, -1080, -2595)), 0, 3, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0012 : BasePool := (.node gPool3p62_pool62_part_0010
    gPool3p62_pool62_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0013 : BasePool := (.node gPool3p62_pool62_part_0009
    gPool3p62_pool62_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0014 : BasePool := (.node gPool3p62_pool62_part_0006
    gPool3p62_pool62_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0015 : BasePool := (.leaf ⟨((4365, 4620,
    -3780), (5964, -3573, 2520), (-252, -4536, -5835)), 0, 1, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0016 : BasePool := (.leaf ⟨((-3555, 1584,
    -6288), (-5040, 3837, 3816), (4080, 6120, -765)), 0, 5, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0017 : BasePool := (.node gPool3p62_pool62_part_0015
    gPool3p62_pool62_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0018 : BasePool := (.leaf ⟨((1393, 5974,
    -4130), (-1574, -3857, -6110), (-7090, 2030, 545)), 1, 1, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0019 : BasePool := (.leaf ⟨((2273, -6886,
    -1450), (314, -1423, 7250), (-7030, -2290, -145)), 1, 1, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0020 : BasePool := (.node gPool3p62_pool62_part_0018
    gPool3p62_pool62_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0021 : BasePool := (.node gPool3p62_pool62_part_0017
    gPool3p62_pool62_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0022 : BasePool := (.leaf ⟨((-5329, -5122, 230), (4990,
    -5105, 1930), (-1178, 1546, 7135)), 1, 1, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0023 : BasePool := (.leaf ⟨((4913, 434, 5510), (1666,
    6913,
    -2030), (-5270, 2590, 4495)), 1, 1, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0024 : BasePool := (.node gPool3p62_pool62_part_0022
    gPool3p62_pool62_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0025 : BasePool := (.leaf ⟨((-5489, 4930, 502), (-2798,
    -2465, -6386), (-4090, -4930, 3695)), 1, 3, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0026 : BasePool := (.leaf ⟨((-6785, 1870, -2270), (2686,
    1615, -6698), (-1198, -6970, -2161)), 1, 3, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0027 : BasePool := (.node gPool3p62_pool62_part_0025
    gPool3p62_pool62_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0028 : BasePool := (.node gPool3p62_pool62_part_0024
    gPool3p62_pool62_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0029 : BasePool := (.node gPool3p62_pool62_part_0021
    gPool3p62_pool62_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0030 : BasePool := (.node gPool3p62_pool62_part_0014
    gPool3p62_pool62_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0031 : BasePool := (.leaf ⟨((-545, 6970, 2410), (-4454,
    1615, -5678), (-5878, -1870, 4079)),
    1, 3, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0032 : BasePool := (.leaf ⟨((-4577, -5150, 2686), (3250,
    -5105, -4250), (4814, -1450, 5423)), 1, 3,
    4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0033 : BasePool := (.node gPool3p62_pool62_part_0031
    gPool3p62_pool62_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0034 : BasePool := (.leaf ⟨((7265, -1330, -370), (994,
    6415,
    -3542), (958, 3430, 6481)), 1, 3, 7,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0035 : BasePool := (.leaf ⟨((-1681, -6610, 2858), (-7058,
    2095, 694), (-1430, -2570, -6785)), 1, 3, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0036 : BasePool := (.node gPool3p62_pool62_part_0034
    gPool3p62_pool62_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0037 : BasePool := (.node gPool3p62_pool62_part_0033
    gPool3p62_pool62_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0038 : BasePool := (.leaf ⟨((4561, -4130, 4102), (-4802,
    -5615, -314), (3290, -2470, -6145)), 1, 3,
    15, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0039 : BasePool := (.leaf ⟨((2431, -4250, 5542), (-6358,
    -3775, -106), (2890, -4730, -4895)), 1, 3, 18,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0040 : BasePool := (.node gPool3p62_pool62_part_0038
    gPool3p62_pool62_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0041 : BasePool := (.leaf ⟨((2641, -4838, 4930), (-790,
    -5455, -4930), (6862, 1234, -2465)), 1, 4,
    4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0042 : BasePool := (.leaf ⟨((-4655, 5590, 1330), (22,
    1729,
    -7190), (-5746, -4522, -1105)), 1, 4, 14,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0043 : BasePool := (.node gPool3p62_pool62_part_0041
    gPool3p62_pool62_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0044 : BasePool := (.node gPool3p62_pool62_part_0040
    gPool3p62_pool62_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0045 : BasePool := (.node gPool3p62_pool62_part_0037
    gPool3p62_pool62_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0046 : BasePool := (.leaf ⟨((-607, 7226, -1450), (-26,
    -1457, -7250), (-7370, -590,
    145)), 1, 4, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0047 : BasePool := (.leaf ⟨((-6001, 4118, 1310), (170,
    2465,
    -6970), (-4318, -5626, -2095)),
    1, 4, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0048 : BasePool := (.node gPool3p62_pool62_part_0046
    gPool3p62_pool62_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0049 : BasePool := (.leaf ⟨((-5185, 2630, -4570), (-1462,
    5441, 4790), (5066, 4262,
    -3295)), 1, 4, 17, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0050 : BasePool := (.leaf ⟨((3505, 6358, -1406), (-6490,
    3281, -1342), (-530, 1870,
    7135)), 1, 5, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0051 : BasePool := (.node gPool3p62_pool62_part_0049
    gPool3p62_pool62_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0052 : BasePool := (.node gPool3p62_pool62_part_0048
    gPool3p62_pool62_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0053 : BasePool := (.leaf ⟨((785, -7342, -406), (6770,
    881,
    -2842), (2870,
    -70, 6815)), 1, 5, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0054 : BasePool := (.leaf ⟨((3295, -5510, 3670), (4570,
    -1073, -5714), (4790, 4814,
    2927)), 1, 5, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0055 : BasePool := (.node gPool3p62_pool62_part_0053
    gPool3p62_pool62_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0056 : BasePool := (.leaf ⟨((5825, -3778, 2546), (3950,
    2129, -5878), (2270, 5990,
    3695)), 1, 5, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0057 : BasePool := (.leaf ⟨((-145, 5774, -4618), (-6670,
    -2095, -2410), (-3190, 4118,
    5249)), 1, 5, 6, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0058 : BasePool := (.node gPool3p62_pool62_part_0056
    gPool3p62_pool62_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0059 : BasePool := (.node gPool3p62_pool62_part_0055
    gPool3p62_pool62_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0060 : BasePool := (.node gPool3p62_pool62_part_0052
    gPool3p62_pool62_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0061 : BasePool := (.node gPool3p62_pool62_part_0045
    gPool3p62_pool62_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0062 : BasePool := (.node gPool3p62_pool62_part_0030
    gPool3p62_pool62_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0063 : BasePool := (.leaf ⟨((1745, -2410, 6770),
    (7030, 2017, -1094), (-1490, 6694, 2767)), 1, 5, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0064 : BasePool := (.leaf ⟨((-6895, 1310, 2330), (-350,
    -6833, 2806), (2650, 2506, 6433)), 1, 5, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0065 : BasePool := (.node gPool3p62_pool62_part_0063
    gPool3p62_pool62_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0066 : BasePool := (.leaf ⟨((2975, -6766, -238), (3730,
    1855, -6110), (5650, 2338, 4159)), 1, 5, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0067 : BasePool := (.leaf ⟨((2975, -6562, -1666), (5650,
    3409,
    -3338), (3730, 70, 6385)), 1, 5, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0068 : BasePool := (.node gPool3p62_pool62_part_0066
    gPool3p62_pool62_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0069 : BasePool := (.node gPool3p62_pool62_part_0065
    gPool3p62_pool62_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0070 : BasePool := (.leaf ⟨((1825, 4006, -5942),
    (-5770, -2815, -3670), (-4250, 5542, 2431)), 1, 5, 14, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0071 : BasePool := (.leaf ⟨((-2575, 6602, 2114),
    (4550, 3311, -4798), (-5230, -370, -5215)), 1, 6, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0072 : BasePool := (.node gPool3p62_pool62_part_0070
    gPool3p62_pool62_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0073 : BasePool := (.leaf ⟨((3905, 5822, 2354),
    (4510, -671, -5822), (-4370, 4510, -3905)), 1, 6, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0074 : BasePool := (.leaf ⟨((6655, -2834, -1538),
    (3170, 5105, 4310), (-590, -4538, 5809)), 1, 6, 16, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0075 : BasePool := (.node gPool3p62_pool62_part_0073
    gPool3p62_pool62_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0076 : BasePool := (.node gPool3p62_pool62_part_0072
    gPool3p62_pool62_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0077 : BasePool := (.node gPool3p62_pool62_part_0069
    gPool3p62_pool62_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0078 : BasePool := (.leaf ⟨((-5185, 5234, 638), (-4930,
    -4495, -3190), (-1870, -2662, 6641)), 1, 6, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0079 : BasePool := (.leaf ⟨((-1247, -2546, 6830), (-754,
    -6847, -2690), (7250, -1150, 895)), 2, 1, 7, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0080 : BasePool := (.node gPool3p62_pool62_part_0078
    gPool3p62_pool62_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0081 : BasePool := (.leaf ⟨((3841, 6238, 1010), (5150,
    -3775, 3730), (3662, -1234, -6305)), 2, 1, 11, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0082 : BasePool := (.leaf ⟨((1393, -3926, 6110), (-1274,
    -6257, -3730), (7150, -350, -1855)), 2, 1, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0083 : BasePool := (.node gPool3p62_pool62_part_0081
    gPool3p62_pool62_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0084 : BasePool := (.node gPool3p62_pool62_part_0080
    gPool3p62_pool62_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0085 : BasePool := (.leaf ⟨((2095, 2410, -6670), (4118,
    5249, 3190), (5774, -4618, 145)), 2, 1, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0086 : BasePool := (.leaf ⟨((-2273, 6610, 2414), (1310,
    -2095, 6970), (6914, 2570, -527)), 2, 3, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0087 : BasePool := (.node gPool3p62_pool62_part_0085
    gPool3p62_pool62_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0088 : BasePool := (.leaf ⟨((2239, 7030, -502), (-2602,
    335,
    -6914), (-6550, 2270, 2575)), 2, 3, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0089 : BasePool := (.leaf ⟨((6385, -3470, 1370), (254,
    -2305, -7022), (3722, 6110, -1871)), 2, 3, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0090 : BasePool := (.node gPool3p62_pool62_part_0088
    gPool3p62_pool62_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0091 : BasePool := (.node gPool3p62_pool62_part_0087
    gPool3p62_pool62_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0092 : BasePool := (.node gPool3p62_pool62_part_0084
    gPool3p62_pool62_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0093 : BasePool := (.node gPool3p62_pool62_part_0077
    gPool3p62_pool62_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0094 : BasePool := (.leaf ⟨((6641, -3190, -638), (-2662,
    -4495, -5234), (1870, 4930,
    -5185)), 2, 3, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0095 : BasePool := (.leaf ⟨((-2849, -6818, 290), (6530,
    -2815, -2030), (1982, -526,
    7105)), 2, 4, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0096 : BasePool := (.node gPool3p62_pool62_part_0094
    gPool3p62_pool62_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0097 : BasePool := (.leaf ⟨((2833, 106, 6830), (4394,
    5633,
    -1910), (-5230, 4790,
    2095)), 2, 4, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0098 : BasePool := (.leaf ⟨((2609, -6862, -890), (1870,
    1615, -6970), (6662, 2234, 2305)),
    2, 4, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0099 : BasePool := (.node gPool3p62_pool62_part_0097
    gPool3p62_pool62_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0100 : BasePool := (.node gPool3p62_pool62_part_0096
    gPool3p62_pool62_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0101 : BasePool := (.leaf ⟨((-2255, 4990, 4970), (-7042,
    -1519, -1670), (-106,
    -5242, 5215)), 2, 4, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0102 : BasePool := (.leaf ⟨((-337, -6634, 3250), (1066,
    -3263, -6550), (7310, 170,
    1105)), 2, 4, 9, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0103 : BasePool := (.node gPool3p62_pool62_part_0101
    gPool3p62_pool62_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0104 : BasePool := (.leaf ⟨((2785, -6830, 530), (-6802,
    -2689, 1090), (-814, -898,
    -7295)), 2, 4, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0105 : BasePool := (.leaf ⟨((-5551, 4718, 1270), (3170,
    2015, 6370), (3718, 5326, -3535)),
    2, 4, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0106 : BasePool := (.node gPool3p62_pool62_part_0104
    gPool3p62_pool62_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0107 : BasePool := (.node gPool3p62_pool62_part_0103
    gPool3p62_pool62_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0108 : BasePool := (.node gPool3p62_pool62_part_0100
    gPool3p62_pool62_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0109 : BasePool := (.leaf ⟨((4561, -2198, 5390), (-1190,
    -7055, -1870),
    (5698, 286, -4705)), 2, 4, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0110 : BasePool := (.leaf ⟨((2353, 6946, 950), (754,
    -1247,
    7250), (6970,
    -2210, -1105)), 2, 4, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0111 : BasePool := (.node gPool3p62_pool62_part_0109
    gPool3p62_pool62_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0112 : BasePool := (.leaf ⟨((-6319, 2942, 2470), (-2210,
    1105, -6970),
    (-3142, -6694, -65)), 2, 4, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0113 : BasePool := (.leaf ⟨((-5455, 3890, 3130), (-4418,
    -1601, -5710),
    (-2326, -6082, 3505)), 2, 4, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0114 : BasePool := (.node gPool3p62_pool62_part_0112
    gPool3p62_pool62_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0115 : BasePool := (.node gPool3p62_pool62_part_0111
    gPool3p62_pool62_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0116 : BasePool := (.leaf ⟨((145, 7390, 230), (3422,
    -271,
    6550), (6554, -22, -3425)), 2, 4, 15, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0117 : BasePool := (.leaf ⟨((6655, -3194, -442), (1430,
    2015, 6970),
    (-2890, -6358, 2431)), 2, 5, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0118 : BasePool := (.node gPool3p62_pool62_part_0116
    gPool3p62_pool62_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0119 : BasePool := (.leaf ⟨((-145, -7366, -638), (7030,
    -335, 2270),
    (-2290, -562, 7009)), 2, 5, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0120 : BasePool := (.leaf ⟨((-6305, 3046, 2378), (3670,
    3295, 5510), (1210,
    5878, -4321)), 2, 5, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0121 : BasePool := (.node gPool3p62_pool62_part_0119
    gPool3p62_pool62_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0122 : BasePool := (.node gPool3p62_pool62_part_0118
    gPool3p62_pool62_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0123 : BasePool := (.node gPool3p62_pool62_part_0115
    gPool3p62_pool62_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0124 : BasePool := (.node gPool3p62_pool62_part_0108
    gPool3p62_pool62_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0125 : BasePool := (.node gPool3p62_pool62_part_0093
    gPool3p62_pool62_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0126 : BasePool := (.node gPool3p62_pool62_part_0062
    gPool3p62_pool62_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0127 : BasePool := (.leaf ⟨((-5455,
    4094, -2858), (3470, 65, -6530), (-3590, -6158, -1969)), 2, 5, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0128 : BasePool := (.leaf ⟨((-1615, 4454,
    -5678), (-6970, 545, 2410), (1870, 5878, 4079)), 2, 5, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0129 : BasePool := (.node gPool3p62_pool62_part_0127
    gPool3p62_pool62_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0130 : BasePool := (.leaf ⟨((2255, 6554,
    2578), (-6970, 2465, -170), (-1010, -2378, 6929)), 2, 6, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0131 : BasePool := (.leaf ⟨((-2255, -6790,
    1870), (-6182, 2849, 2890), (-3374, -682, -6545)), 3, 1, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0132 : BasePool := (.node gPool3p62_pool62_part_0130
    gPool3p62_pool62_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0133 : BasePool := (.node gPool3p62_pool62_part_0129
    gPool3p62_pool62_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0134 : BasePool := (.leaf ⟨((-65, -2470, 6970), (-3142,
    6319, 2210), (-6694, -2942, -1105)), 3, 1, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0135 : BasePool := (.leaf ⟨((3361, 698, 6550), (1930,
    -7135,
    -230), (6298, 1814, -3425)), 3, 1, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0136 : BasePool := (.node gPool3p62_pool62_part_0134
    gPool3p62_pool62_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0137 : BasePool := (.leaf ⟨((-5185, 1870, -4930), (4702,
    -1489, -5510), (-2386, -6998, -145)), 3, 1, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0138 : BasePool := (.leaf ⟨((671, -5822, -4510), (-4510,
    -3905, 4370), (-5822, 2354, -3905)), 3, 1, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0139 : BasePool := (.node gPool3p62_pool62_part_0137
    gPool3p62_pool62_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0140 : BasePool := (.node gPool3p62_pool62_part_0136
    gPool3p62_pool62_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0141 : BasePool := (.node gPool3p62_pool62_part_0133
    gPool3p62_pool62_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0142 : BasePool := (.leaf ⟨((-1247, 6554, 3190), (-5546,
    1247, -4730), (-4730, -3190, 4705)), 3, 1,
    15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0143 : BasePool := (.leaf ⟨((3247, -2254, 6250), (4046,
    -4847, -3850), (5270, 5110, -895)), 3, 1, 18,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0144 : BasePool := (.node gPool3p62_pool62_part_0142
    gPool3p62_pool62_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0145 : BasePool := (.leaf ⟨((-6305, 3170, -2210), (-2014,
    -6305, -3298), (-3298, -2210, 6239)), 3,
    3, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0146 : BasePool := (.leaf ⟨((2479, -6370, -2822), (2078,
    3535, -6154), (6650, 1270, 2975)), 3, 3, 4,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0147 : BasePool := (.node gPool3p62_pool62_part_0145
    gPool3p62_pool62_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0148 : BasePool := (.node gPool3p62_pool62_part_0144
    gPool3p62_pool62_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0149 : BasePool := (.leaf ⟨((1247, 5770, 4454), (-3190,
    4495, -4930), (-6554, -1090, 3247)),
    3, 3, 4, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0150 : BasePool := (.leaf ⟨((-3233, 4010, -5306), (-6650,
    -1855, 2650), (106, 5930, 4417)), 3, 3,
    5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0151 : BasePool := (.node gPool3p62_pool62_part_0149
    gPool3p62_pool62_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0152 : BasePool := (.leaf ⟨((-1871, -6550, 2878), (6778,
    -2575, -1454), (2290, 2270, 6655)), 3,
    3, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0153 : BasePool := (.leaf ⟨((-5185, 4930, -1870), (-5234,
    -4495, 2662), (638, 3190, 6641)), 3, 3, 8,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0154 : BasePool := (.node gPool3p62_pool62_part_0152
    gPool3p62_pool62_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0155 : BasePool := (.node gPool3p62_pool62_part_0151
    gPool3p62_pool62_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0156 : BasePool := (.node gPool3p62_pool62_part_0148
    gPool3p62_pool62_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0157 : BasePool := (.node gPool3p62_pool62_part_0141
    gPool3p62_pool62_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0158 : BasePool := (.leaf ⟨((2641, 1910, -6638), (6362,
    2095, 3134), (2690,
    -6830, -895)), 3, 3, 11, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0159 : BasePool := (.leaf ⟨((-5887, 1450, -4234), (-3290,
    -6145, 2470), (-3034,
    3850, 5537)), 3, 3, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0160 : BasePool := (.node gPool3p62_pool62_part_0158
    gPool3p62_pool62_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0161 : BasePool := (.leaf ⟨((-4913, 3950, -3866), (-2210,
    -6145, -3470),
    (-5066, -1150, 5263)), 3, 3, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0162 : BasePool := (.leaf ⟨((2465, 3430, -6070), (986,
    -6545, -3298),
    (-6902, 290, -2639)), 3, 3, 17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0163 : BasePool := (.node gPool3p62_pool62_part_0161
    gPool3p62_pool62_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0164 : BasePool := (.node gPool3p62_pool62_part_0160
    gPool3p62_pool62_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0165 : BasePool := (.leaf ⟨((-1055, 6890, 2470), (442,
    -2431, 6970), (7306, 1142, -65)), 3, 4, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0166 : BasePool := (.leaf ⟨((-3631, 2158, -6070), (-6110,
    1055,
    4030), (2042, 6994, 1265)), 3, 4, 5, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0167 : BasePool := (.node gPool3p62_pool62_part_0165
    gPool3p62_pool62_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0168 : BasePool := (.leaf ⟨((2641, 6362, -2690), (-1910,
    -2095,
    -6830), (-6638, 3134, 895)), 3, 4, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0169 : BasePool := (.leaf ⟨((-6655, 3190, 470), (-2182,
    -5249, 4730),
    (2374, 4118, 5665)), 3, 4, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0170 : BasePool := (.node gPool3p62_pool62_part_0168
    gPool3p62_pool62_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0171 : BasePool := (.node gPool3p62_pool62_part_0167
    gPool3p62_pool62_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0172 : BasePool := (.node gPool3p62_pool62_part_0164
    gPool3p62_pool62_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0173 : BasePool := (.leaf ⟨((3857, 5974, 2030), (1574,
    1393, -7090), (-6110, 4130, -545)), 3, 4, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0174 : BasePool := (.leaf ⟨((5423, -4814, -1450), (-2686,
    -4577, 5150), (-4250, -3250, -5105)), 3, 4, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0175 : BasePool := (.node gPool3p62_pool62_part_0173
    gPool3p62_pool62_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0176 : BasePool := (.leaf ⟨((785, 3694, -6358),
    (-5630, 4415, 1870), (4730, 4642, 3281)), 3, 5, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0177 : BasePool := (.leaf ⟨((-5215, 2974, -4318), (3230,
    -2975, -5950), (-4130, -6082, 799)), 3, 5, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0178 : BasePool := (.node gPool3p62_pool62_part_0176
    gPool3p62_pool62_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0179 : BasePool := (.node gPool3p62_pool62_part_0175
    gPool3p62_pool62_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0180 : BasePool := (.leaf ⟨((-2095, -7058,
    -694), (-6610, 1681, 2858), (-2570, 1430, -6785)), 3, 5, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0181 : BasePool := (.leaf ⟨((4145, -950, 6050),
    (4730, 5137, -2434), (-3890, 5234, 3487)), 3, 5, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0182 : BasePool := (.node gPool3p62_pool62_part_0180
    gPool3p62_pool62_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0183 : BasePool := (.leaf ⟨((7105, -1450, 1450),
    (-1610, -7183, 706), (1270, -994, -7217)), 3, 5, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0184 : BasePool := (.leaf ⟨((895, -6490, 3430), (-3850,
    2527, 5786), (-6250, -2486, -3073)), 3, 5, 7, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0185 : BasePool := (.node gPool3p62_pool62_part_0183
    gPool3p62_pool62_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0186 : BasePool := (.node gPool3p62_pool62_part_0182
    gPool3p62_pool62_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0187 : BasePool := (.node gPool3p62_pool62_part_0179
    gPool3p62_pool62_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0188 : BasePool := (.node gPool3p62_pool62_part_0172
    gPool3p62_pool62_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0189 : BasePool := (.node gPool3p62_pool62_part_0157
    gPool3p62_pool62_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0190 : BasePool := (.leaf ⟨((895, 2690, -6830), (1150,
    -6847, -2546), (-7250, -754, -1247)), 3, 5, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0191 : BasePool := (.leaf ⟨((-6655, 2878, 1454), (2290,
    1871, 6778), (2270, 6550, -2575)), 3, 5, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0192 : BasePool := (.node gPool3p62_pool62_part_0190
    gPool3p62_pool62_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0193 : BasePool := (.leaf ⟨((1105, 6902, -2414), (3590,
    -2639, -5902), (-6370, -290, -3745)), 3, 5, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0194 : BasePool := (.leaf ⟨((-6305, 3590, -1430), (1210,
    4433, 5794), (3670, 4706, -4367)), 3, 5, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0195 : BasePool := (.node gPool3p62_pool62_part_0193
    gPool3p62_pool62_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0196 : BasePool := (.node gPool3p62_pool62_part_0192
    gPool3p62_pool62_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0197 : BasePool := (.leaf ⟨((-335, 6986, -2402), (6230,
    -1025, -3850), (-3970, -2198, -5839)), 3, 5, 10,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0198 : BasePool := (.leaf ⟨((1745, 6862, -2134), (5410,
    191,
    5038), (4730, -2750, -4975)), 3, 5, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0199 : BasePool := (.node gPool3p62_pool62_part_0197
    gPool3p62_pool62_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0200 : BasePool := (.leaf ⟨((-2095, -6362, 3134), (-1910,
    -2641, -6638), (6830, -2690, -895)), 3, 5, 12,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0201 : BasePool := (.leaf ⟨((3905, -6278, -154), (790,
    671,
    -7322), (6230, 3850, 1025)), 3, 5, 12, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0202 : BasePool := (.node gPool3p62_pool62_part_0200
    gPool3p62_pool62_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0203 : BasePool := (.node gPool3p62_pool62_part_0199
    gPool3p62_pool62_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0204 : BasePool := (.node gPool3p62_pool62_part_0196
    gPool3p62_pool62_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0205 : BasePool := (.leaf ⟨((-895, -3134, 6638), (6830,
    2095, 1910), (-2690, 6362, 2641)),
    3, 5, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0206 : BasePool := (.leaf ⟨((-335, -6034, -4262), (3970,
    -3745, 4990), (-6230, -2062, 3409)), 3,
    5, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0207 : BasePool := (.node gPool3p62_pool62_part_0205
    gPool3p62_pool62_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0208 : BasePool := (.leaf ⟨((-2095, -5774, 4118), (6670,
    -145, 3190), (-2410, 4618, 5249)),
    3, 5, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0209 : BasePool := (.leaf ⟨((-3745, 5902, 2414), (290,
    -2639, 6902), (6370, 3590, 1105)), 3, 6, 1,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0210 : BasePool := (.node gPool3p62_pool62_part_0208
    gPool3p62_pool62_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0211 : BasePool := (.node gPool3p62_pool62_part_0207
    gPool3p62_pool62_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0212 : BasePool := (.leaf ⟨((-3745, 4990, -3970), (-6370,
    -3137, 2066), (-290, 4466, 5887)),
    3, 6, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0213 : BasePool := (.leaf ⟨((2975, 6562, -1666), (-50,
    1841,
    7162), (6770, -2870, 785)), 3, 6, 8,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0214 : BasePool := (.node gPool3p62_pool62_part_0212
    gPool3p62_pool62_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0215 : BasePool := (.leaf ⟨((-4495, -5858, -406), (5390,
    -4319, 2642), (-2330, 1310, 6895)), 3, 6,
    14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0216 : BasePool := (.leaf ⟨((-1105, -7226, 1118), (170,
    1105, 7310), (-7310, 1118, 1)), 3, 6, 18,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0217 : BasePool := (.node gPool3p62_pool62_part_0215
    gPool3p62_pool62_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0218 : BasePool := (.node gPool3p62_pool62_part_0214
    gPool3p62_pool62_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0219 : BasePool := (.node gPool3p62_pool62_part_0211
    gPool3p62_pool62_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0220 : BasePool := (.node gPool3p62_pool62_part_0204
    gPool3p62_pool62_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0221 : BasePool := (.leaf ⟨((-5423, 986, -4930), (5014,
    527,
    -5410), (-370,
    -7310, -1055)), 4, 1, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0222 : BasePool := (.leaf ⟨((1247, -4454, 5770), (-6554,
    -3247, -1090), (3190,
    -4930, -4495)), 4, 1, 3, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0223 : BasePool := (.node gPool3p62_pool62_part_0221
    gPool3p62_pool62_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0224 : BasePool := (.leaf ⟨((5105, -4310, -3170), (4538,
    5809, -590),
    (2834, -1538, 6655)), 4, 1, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0225 : BasePool := (.leaf ⟨((-6721, 2422, -1910), (2890,
    6545, -1870), (1078,
    -2446, -6895)), 4, 1, 9, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0226 : BasePool := (.node gPool3p62_pool62_part_0224
    gPool3p62_pool62_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0227 : BasePool := (.node gPool3p62_pool62_part_0223
    gPool3p62_pool62_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0228 : BasePool := (.leaf ⟨((5441, -4790, 1462), (4262,
    3295,
    -5066), (2630, 4570, 5185)), 4, 3, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0229 : BasePool := (.leaf ⟨((-2207, -3130, 6326), (6490,
    -3505, 530),
    (2774, 5710, 3793)), 4, 3, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0230 : BasePool := (.node gPool3p62_pool62_part_0228
    gPool3p62_pool62_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0231 : BasePool := (.leaf ⟨((-3199, 4390, -5018), (-6118,
    -4145, 274),
    (-2650, 4270, 5425)), 4, 3, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0232 : BasePool := (.leaf ⟨((1711, 6230, -3598), (-6902,
    2465, 986), (2030,
    3130, 6385)), 4, 3, 10, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0233 : BasePool := (.node gPool3p62_pool62_part_0231
    gPool3p62_pool62_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0234 : BasePool := (.node gPool3p62_pool62_part_0230
    gPool3p62_pool62_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0235 : BasePool := (.node gPool3p62_pool62_part_0227
    gPool3p62_pool62_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0236 : BasePool := (.leaf ⟨((3313, 6050, 2666), (-5630,
    4145, -2410), (-3466, -950, 6463)), 4, 3, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0237 : BasePool := (.leaf ⟨((-3425, 230, -6550), (6554,
    145,
    -3422), (22, -7390, -271)), 4, 3, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0238 : BasePool := (.node gPool3p62_pool62_part_0236
    gPool3p62_pool62_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0239 : BasePool := (.leaf ⟨((4097, -6110, 754), (2210,
    2305,
    6670), (-5746, -3470, 3103)), 4, 3, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0240 : BasePool := (.leaf ⟨((-1969, -6158, -3590), (6530,
    -65,
    -3470), (2858, -4094, 5455)), 4, 4, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0241 : BasePool := (.node gPool3p62_pool62_part_0239
    gPool3p62_pool62_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0242 : BasePool := (.node gPool3p62_pool62_part_0238
    gPool3p62_pool62_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0243 : BasePool := (.leaf ⟨((-145, -3950, 6250),
    (-4930, -4607, -3026), (5510, -4226, -2543)), 4, 5, 5, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0244 : BasePool := (.leaf ⟨((-7105, 2050, -50),
    (-290, -1183, -7294), (-2030, -7006, 1217)), 4, 5, 9, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0245 : BasePool := (.node gPool3p62_pool62_part_0243
    gPool3p62_pool62_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0246 : BasePool := (.leaf ⟨((1055, 7306, 442),
    (-2470, -65, 6970), (6890, -1142, 2431)), 4, 6, 1, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0247 : BasePool := (.leaf ⟨((-3295, -6530, 1090), (6610,
    -3313, 134), (370, 1034, 7313)), 4, 6, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0248 : BasePool := (.node gPool3p62_pool62_part_0246
    gPool3p62_pool62_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0249 : BasePool := (.node gPool3p62_pool62_part_0245
    gPool3p62_pool62_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0250 : BasePool := (.node gPool3p62_pool62_part_0242
    gPool3p62_pool62_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0251 : BasePool := (.node gPool3p62_pool62_part_0235
    gPool3p62_pool62_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0252 : BasePool := (.node gPool3p62_pool62_part_0220
    gPool3p62_pool62_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0253 : BasePool := (.node gPool3p62_pool62_part_0189
    gPool3p62_pool62_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0254 : BasePool := (.node gPool3p62_pool62_part_0126
    gPool3p62_pool62_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0255 : BasePool := (.leaf ⟨((-4495, 406, -5858), (-2330,
    -6895, 1310), (-5390, 2642, 4319)), 4, 6,
    10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0256 : BasePool := (.leaf ⟨((-2975, 5006, -4558), (-3230,
    -5425, -3850), (-5950, 442, 4369)), 4, 6, 18,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0257 : BasePool := (.node gPool3p62_pool62_part_0255
    gPool3p62_pool62_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0258 : BasePool := (.leaf ⟨((7105, -2030, -290), (-1450,
    -5713, 4466), (-1450, -4234, -5887)), 1, 5,
    15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0259 : BasePool := (.leaf ⟨((-4437, 5220, -2784), (4284,
    5235, 2988), (4080, 180, -6165)), 0, 3, 18,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0260 : BasePool := (.node gPool3p62_pool62_part_0258
    gPool3p62_pool62_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0261 : BasePool := (.node gPool3p62_pool62_part_0257
    gPool3p62_pool62_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0262 : BasePool := (.leaf ⟨((-6305, 3730, -1010), (-1234,
    -3775, -6238), (-3662, -5150,
    3841)), 1, 3, 6, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0263 : BasePool := (.leaf ⟨((-3905, 6070, -1610), (-986,
    -2465, -6902), (-6202, -3430,
    2111)), 1, 3, 15, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0264 : BasePool := (.node gPool3p62_pool62_part_0262
    gPool3p62_pool62_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0265 : BasePool := (.leaf ⟨((-1327, 4886, 5390), (-6986,
    673, -2330), (-2030,
    -5510, 4495)), 1, 4, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0266 : BasePool := (.leaf ⟨((5825, 3950, 2270), (-3778,
    2129, 5990), (2546, -5878,
    3695)), 1, 4, 14, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0267 : BasePool := (.node gPool3p62_pool62_part_0265
    gPool3p62_pool62_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0268 : BasePool := (.node gPool3p62_pool62_part_0264
    gPool3p62_pool62_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0269 : BasePool := (.node gPool3p62_pool62_part_0261
    gPool3p62_pool62_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0270 : BasePool := (.leaf ⟨((-1055, 6574, -3218), (-370,
    -3295,
    -6610), (-7310, -782, 799)), 1, 5, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0271 : BasePool := (.leaf ⟨((-3535, 4838, 4334), (-6170,
    -959, -3962),
    (-2030, -5510, 4495)), 1, 5, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0272 : BasePool := (.node gPool3p62_pool62_part_0270
    gPool3p62_pool62_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0273 : BasePool := (.leaf ⟨((-5185, -4702, -2386),
    (-1870,
    -1489,
    6998), (-4930, 5510, -145)), 1, 5, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0274 : BasePool := (.leaf ⟨((-4495, 1682, 5626), (5710,
    -401, 4682),
    (1370, 7190, -1055)), 2, 5, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0275 : BasePool := (.node gPool3p62_pool62_part_0273
    gPool3p62_pool62_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0276 : BasePool := (.node gPool3p62_pool62_part_0272
    gPool3p62_pool62_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0277 : BasePool := (.leaf ⟨((145, -6670, 3190), (5774,
    2095,
    4118), (-4618, 2410, 5249)), 3, 3, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0278 : BasePool := (.leaf ⟨((145, 5510, 4930), (-4250,
    4097,
    -4454),
    (-6050, -2746, 3247)), 3, 5, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0279 : BasePool := (.node gPool3p62_pool62_part_0277
    gPool3p62_pool62_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0280 : BasePool := (.leaf ⟨((4705, -5698, 286), (-5390,
    -4561,
    -2198), (1870, 1190, -7055)), 3, 5, 8, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0281 : BasePool := (.leaf ⟨((191, 6862, -2750), (5410,
    1745,
    4730),
    (5038, -2134, -4975)), 4, 4, 15, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0282 : BasePool := (.node gPool3p62_pool62_part_0280
    gPool3p62_pool62_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0283 : BasePool := (.node gPool3p62_pool62_part_0279
    gPool3p62_pool62_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0284 : BasePool := (.node gPool3p62_pool62_part_0276
    gPool3p62_pool62_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0285 : BasePool := (.node gPool3p62_pool62_part_0269
    gPool3p62_pool62_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0286 : BasePool := (.leaf ⟨((-1615, -6830,
    -2330), (-5678, -271, 4730), (-4454, 2822, -5185)), 4, 4, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0287 : BasePool := (.leaf ⟨((3425, 6298,
    -1814), (6550, -3361, 698), (-230, -1930, -7135)), 4, 6, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0288 : BasePool := (.node gPool3p62_pool62_part_0286
    gPool3p62_pool62_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0289 : BasePool := (.leaf ⟨((-5355,
    3648, 3564), (4080, 6165, -180), (-3060, 1836, -6477)), 0, 5, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0290 : BasePool := (.leaf ⟨((4655, -4994,
    -2842), (1630, 4655, -5510), (5510, 2842, 4031)), 3, 5, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0291 : BasePool := (.node gPool3p62_pool62_part_0289
    gPool3p62_pool62_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0292 : BasePool := (.node gPool3p62_pool62_part_0288
    gPool3p62_pool62_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0293 : BasePool := (.leaf ⟨((-1855, -6650, -2650), (4010,
    -3233, 5306), (-5930, -106, 4417)), 3, 5, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0294 : BasePool := (.leaf ⟨((1615, -2914, 6602), (4930,
    -4495, -3190), (5270, 5098, 961)), 4, 6, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0295 : BasePool := (.node gPool3p62_pool62_part_0293
    gPool3p62_pool62_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0296 : BasePool := (.leaf ⟨((2767, 6694, -1490), (1094,
    -2017, -7030), (-6770, 2410, -1745)), 1, 4, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0297 : BasePool := (.leaf ⟨((625, 958, 7306), (-5650,
    4769,
    -142), (-4730, -5570, 1135)), 1, 6, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0298 : BasePool := (.node gPool3p62_pool62_part_0296
    gPool3p62_pool62_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0299 : BasePool := (.node gPool3p62_pool62_part_0295
    gPool3p62_pool62_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0300 : BasePool := (.node gPool3p62_pool62_part_0292
    gPool3p62_pool62_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0301 : BasePool := (.leaf ⟨((2305, 890, 6970), (4010,
    5857,
    -2074), (-5770, 4426, 1343)), 3, 5, 4,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0302 : BasePool := (.leaf ⟨((145, -6670, 3190), (-6050,
    1727, 3886), (-4250, -2686, -5423)), 3, 5, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0303 : BasePool := (.node gPool3p62_pool62_part_0301
    gPool3p62_pool62_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0304 : BasePool := (.leaf ⟨((3695, -314, 6398), (3430,
    6335,
    -1670), (-5410, 3802, 3311)), 3, 5, 9, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0305 : BasePool := (.leaf ⟨((-7135, 1546, -1178), (1930,
    5105, -4990), (-230, -5122, -5329)), 4, 6, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0306 : BasePool := (.node gPool3p62_pool62_part_0304
    gPool3p62_pool62_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0307 : BasePool := (.node gPool3p62_pool62_part_0303
    gPool3p62_pool62_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0308 : BasePool := (.leaf ⟨((3023, -4114, -5350), (4814,
    5423, -1450), (4730, -2890, 4895)), 1, 4,
    3, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0309 : BasePool := (.leaf ⟨((6769, -1142, -2750), (-2650,
    -5425, -4270), (-1358, 4894, -5375)), 1, 4, 14,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0310 : BasePool := (.node gPool3p62_pool62_part_0308
    gPool3p62_pool62_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0311 : BasePool := (.leaf ⟨((-4465, -5614, 1798), (-3170,
    385, -6670), (4970, -4798, -2639)), 2, 5,
    8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0312 : BasePool := (.leaf ⟨((-6335, 3230, 2030), (722,
    4879,
    -5510), (-3746, -4522, -4495)), 4, 4, 3,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0313 : BasePool := (.node gPool3p62_pool62_part_0311
    gPool3p62_pool62_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0314 : BasePool := (.node gPool3p62_pool62_part_0310
    gPool3p62_pool62_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0315 : BasePool := (.node gPool3p62_pool62_part_0307
    gPool3p62_pool62_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0316 : BasePool := (.node gPool3p62_pool62_part_0300
    gPool3p62_pool62_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0317 : BasePool := (.node gPool3p62_pool62_part_0285
    gPool3p62_pool62_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0318 : BasePool := (.leaf ⟨((1055, -2402, -6914), (5410,
    4961, -898),
    (4930, -4930, 2465)), 4, 6, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0319 : BasePool := (.leaf ⟨((-6305, 3590, -1430), (2210,
    1105, -6970),
    (-3170, -6370, -2015)), 3, 0, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0320 : BasePool := (.node gPool3p62_pool62_part_0318
    gPool3p62_pool62_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0321 : BasePool := (.leaf ⟨((-5105, 1930, 4990), (1546,
    7135,
    -1178), (-5122, 230, -5329)), 1, 3, 8, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0322 : BasePool := (.leaf ⟨((-5423, 5014, -370), (-986,
    -527, 7310),
    (4930, 5410, 1055)), 2, 4, 17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0323 : BasePool := (.node gPool3p62_pool62_part_0321
    gPool3p62_pool62_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0324 : BasePool := (.node gPool3p62_pool62_part_0320
    gPool3p62_pool62_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0325 : BasePool := (.leaf ⟨((5455, 790, -4930), (-170,
    7327,
    986), (4990, -614, 5423)), 2, 5, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0326 : BasePool := (.leaf ⟨((-6335, 3746, 722), (2030,
    4495,
    -5510),
    (-3230, -4522, -4879)), 4, 6, 12, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0327 : BasePool := (.node gPool3p62_pool62_part_0325
    gPool3p62_pool62_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0328 : BasePool := (.leaf ⟨((-7265, 1330, -370), (170,
    -1105,
    -7310), (-1370, -7190, 1055)), 2, 0, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0329 : BasePool := (.leaf ⟨((-4053, 5796, -2160), (-3780,
    -4365,
    -4620), (-4896, -1428, 5355)), 0, 1, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0330 : BasePool := (.node gPool3p62_pool62_part_0328
    gPool3p62_pool62_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0331 : BasePool := (.node gPool3p62_pool62_part_0327
    gPool3p62_pool62_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0332 : BasePool := (.node gPool3p62_pool62_part_0324
    gPool3p62_pool62_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0333 : BasePool := (.leaf ⟨((-4303, -4954,
    3410), (-5654, 1903, -4370), (2050, -5150, -4895)), 1, 1, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0334 : BasePool := (.leaf ⟨((-6001, -4318,
    170), (-2690, 3505, -5930), (3382, -4874, -4415)), 1, 1, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0335 : BasePool := (.node gPool3p62_pool62_part_0333
    gPool3p62_pool62_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0336 : BasePool := (.leaf ⟨((6481, 958,
    3430), (-370, 7265, -1330), (-3542, 994, 6415)), 1, 1, 10, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0337 : BasePool := (.leaf ⟨((-385, 3170, -6670),
    (-6178, 3521, 2030), (4046, 5678, 2465)), 1, 1, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0338 : BasePool := (.node gPool3p62_pool62_part_0336
    gPool3p62_pool62_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0339 : BasePool := (.node gPool3p62_pool62_part_0335
    gPool3p62_pool62_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0340 : BasePool := (.leaf ⟨((5729, -4522,
    1190), (3430, 2785, -5930), (3178, 5146, 4255)), 1, 4, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0341 : BasePool := (.leaf ⟨((2609, 6662, 1870),
    (-890, 2305, -6970), (-6862, 2234, 1615)), 2, 1, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0342 : BasePool := (.node gPool3p62_pool62_part_0340
    gPool3p62_pool62_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0343 : BasePool := (.leaf ⟨((3505, -5510, 3470),
    (-922, -4321, -5930), (6446, 2378, -2735)), 2, 1, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0344 : BasePool := (.leaf ⟨((1423, 6886, -2290), (314,
    2273, 7030), (7250, -1450, 145)), 2, 4, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0345 : BasePool := (.node gPool3p62_pool62_part_0343
    gPool3p62_pool62_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0346 : BasePool := (.node gPool3p62_pool62_part_0342
    gPool3p62_pool62_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0347 : BasePool := (.node gPool3p62_pool62_part_0339
    gPool3p62_pool62_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0348 : BasePool := (.node gPool3p62_pool62_part_0332
    gPool3p62_pool62_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0349 : BasePool := (.leaf ⟨((5825, -2914, 3502), (2270,
    6785, 1870), (-3950, -398, 6239)), 2, 6, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0350 : BasePool := (.leaf ⟨((6145,
    3850, -1450), (-2470, 5537, 4234), (3290, -3034, 5887)), 2, 6, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0351 : BasePool := (.node gPool3p62_pool62_part_0349
    gPool3p62_pool62_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0352 : BasePool := (.leaf ⟨((-1519, 5242, -4990), (-1670,
    -5215, -4970), (-7042, 106, 2255)), 3, 4, 13, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0353 : BasePool := (.leaf ⟨((2465, -2378, 6554), (-6970,
    -671, 2378), (-170, -6970, -2465)), 3, 6, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0354 : BasePool := (.node gPool3p62_pool62_part_0352
    gPool3p62_pool62_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0355 : BasePool := (.node gPool3p62_pool62_part_0351
    gPool3p62_pool62_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0356 : BasePool := (.leaf ⟨((-1055, -4090, -6070),
    (-7190,
    1727, 86), (1370, 5914, -4223)), 4, 5, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0357 : BasePool := (.leaf ⟨((1105, 6902, -2414), (3290,
    1711, 6398), (6530, -2030, -2815)), 3, 5, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0358 : BasePool := (.node gPool3p62_pool62_part_0356
    gPool3p62_pool62_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0359 : BasePool := (.leaf ⟨((-2465, 986, -6902), (170,
    7327,
    986), (6970, 170, -2465)), 3, 5, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0360 : BasePool := (.leaf ⟨((5809, 238, 4570), (-2290,
    6545,
    2570), (-3962, -3434, 5215)), 1, 4, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0361 : BasePool := (.node gPool3p62_pool62_part_0359
    gPool3p62_pool62_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0362 : BasePool := (.node gPool3p62_pool62_part_0358
    gPool3p62_pool62_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0363 : BasePool := (.node gPool3p62_pool62_part_0355
    gPool3p62_pool62_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0364 : BasePool := (.leaf ⟨((145, 3190, 6670), (4618,
    -5249,
    2410), (5774, 4118, -2095)), 1, 4, 7,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0365 : BasePool := (.leaf ⟨((3905, -790, 6230), (-1610,
    -7217, 94), (6070, -1406, -3983)), 1, 5, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0366 : BasePool := (.node gPool3p62_pool62_part_0364
    gPool3p62_pool62_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0367 : BasePool := (.leaf ⟨((3775, -6238, -1234), (5150,
    3841, -3662), (3730, 1010, 6305)), 4, 5, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0368 : BasePool := (.leaf ⟨((3285, -2784, -6012), (-4080,
    4437, -4284), (5220, 5220, 435)), 0, 5, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0369 : BasePool := (.node gPool3p62_pool62_part_0367
    gPool3p62_pool62_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0370 : BasePool := (.node gPool3p62_pool62_part_0366
    gPool3p62_pool62_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0371 : BasePool := (.leaf ⟨((-895, -6250, -3850), (-3430,
    -3073, 5786), (-6490, 2486, -2527)), 1,
    5, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0372 : BasePool := (.leaf ⟨((-4495, 1682, -5626), (5710,
    -401, -4682), (-1370, -7190, -1055)), 1, 6,
    7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0373 : BasePool := (.node gPool3p62_pool62_part_0371
    gPool3p62_pool62_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0374 : BasePool := (.leaf ⟨((2595, 3240, -6120), (-4824,
    -3843, -4080), (-4968, 5424, 765)), 0, 4,
    4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0375 : BasePool := (.leaf ⟨((-6239, 3298, -2210), (3970,
    5185, -3470), (2, -4114, -6145)), 1, 1, 2,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0376 : BasePool := (.node gPool3p62_pool62_part_0374
    gPool3p62_pool62_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0377 : BasePool := (.node gPool3p62_pool62_part_0373
    gPool3p62_pool62_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0378 : BasePool := (.node gPool3p62_pool62_part_0370
    gPool3p62_pool62_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0379 : BasePool := (.node gPool3p62_pool62_part_0363
    gPool3p62_pool62_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0380 : BasePool := (.node gPool3p62_pool62_part_0348
    gPool3p62_pool62_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0381 : BasePool := (.node gPool3p62_pool62_part_0317
    gPool3p62_pool62_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0382 : BasePool := (.leaf ⟨((2465, 170, -6970), (-2378,
    -6929, -1010), (-6554, 2578, -2255)), 1, 1, 6, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0383 : BasePool := (.leaf ⟨((5713, -4466, 1450), (4466,
    4463,
    -3850), (1450, 3850, 6145)), 1, 1, 8, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0384 : BasePool := (.node gPool3p62_pool62_part_0382
    gPool3p62_pool62_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0385 : BasePool := (.leaf ⟨((-3505, -6490, 530), (-6358,
    3281,
    -1870), (1406, -1342, -7135)), 1, 1, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0386 : BasePool := (.leaf ⟨((-2095, 1310, -6970), (4318,
    6001,
    -170), (5626, -4118, -2465)), 1, 4, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0387 : BasePool := (.node gPool3p62_pool62_part_0385
    gPool3p62_pool62_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0388 : BasePool := (.node gPool3p62_pool62_part_0384
    gPool3p62_pool62_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0389 : BasePool := (.leaf ⟨((2513, 1610, 6766),
    (-5930, 4255, 1190), (-3634, -5830, 2737)), 2, 3, 1, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0390 : BasePool := (.leaf ⟨((-2815, -5770, 3670),
    (4006, 1825, 5942), (-5542, 4250, 2431)), 2, 3, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0391 : BasePool := (.node gPool3p62_pool62_part_0389
    gPool3p62_pool62_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0392 : BasePool := (.leaf ⟨((2465, 6902, -986),
    (-6070, 2639, 3298), (3430, -290, 6545)), 2, 6, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0393 : BasePool := (.leaf ⟨((6385, -1286, -3502), (-1370,
    -7265, 170), (-3470, 502, -6511)), 2, 6, 4, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0394 : BasePool := (.node gPool3p62_pool62_part_0392
    gPool3p62_pool62_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0395 : BasePool := (.node gPool3p62_pool62_part_0391
    gPool3p62_pool62_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0396 : BasePool := (.node gPool3p62_pool62_part_0388
    gPool3p62_pool62_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0397 : BasePool := (.leaf ⟨((4465, 4970,
    -3170), (-4886, 5345, 1498), (3298, 1190, 6511)), 3, 3, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0398 : BasePool := (.leaf ⟨((3051, 6720, -468),
    (240, 405, 7380), (6732, -3060, -51)), 0, 3, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0399 : BasePool := (.node gPool3p62_pool62_part_0397
    gPool3p62_pool62_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0400 : BasePool := (.leaf ⟨((-4725, -1512, -5484),
    (2520, 5835, -3780), (5100, -4284, -3213)), 0, 6, 12, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0401 : BasePool := (.leaf ⟨((3745, -1610, -6170),
    (4922, 5279, 1610), (4054, -4922, 3745)), 1, 4, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0402 : BasePool := (.node gPool3p62_pool62_part_0400
    gPool3p62_pool62_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0403 : BasePool := (.node gPool3p62_pool62_part_0399
    gPool3p62_pool62_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0404 : BasePool := (.leaf ⟨((2305, 2806,
    6442), (-5770, 4625, 50), (-4010, -5042, 3631)), 1, 6, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0405 : BasePool := (.leaf ⟨((-5249, 2182, 4730),
    (-3190, -6655, -470), (4118, -2374, 5665)), 2, 4, 9, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0406 : BasePool := (.node gPool3p62_pool62_part_0404
    gPool3p62_pool62_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0407 : BasePool := (.leaf ⟨((-7135, -530,
    -1870), (-1406, -3505, 6358), (-1342, 6490, 3281)), 3, 3, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0408 : BasePool := (.leaf ⟨((3745, 5270, 3590),
    (-6374, 2975, 2282), (182, -4250, 6049)), 4, 3, 3, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0409 : BasePool := (.node gPool3p62_pool62_part_0407
    gPool3p62_pool62_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0410 : BasePool := (.node gPool3p62_pool62_part_0406
    gPool3p62_pool62_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0411 : BasePool := (.node gPool3p62_pool62_part_0403
    gPool3p62_pool62_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0412 : BasePool := (.node gPool3p62_pool62_part_0396
    gPool3p62_pool62_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0413 : BasePool := (.leaf ⟨((5235, -2988, 4284), (180,
    6165,
    4080), (-5220, -2784, 4437)), 0, 6, 1, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0414 : BasePool := (.leaf ⟨((-3617, -1594, 6250), (5606,
    2767, 3950), (-3190, 6670, -145)), 3, 4, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0415 : BasePool := (.node gPool3p62_pool62_part_0413
    gPool3p62_pool62_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0416 : BasePool := (.leaf ⟨((5185, -5066, -1462), (-5270,
    -4913, -1666), (170, 2210, -7055)), 2, 6, 0, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0417 : BasePool := (.leaf ⟨((785, 4730, 5630), (-6358,
    3281,
    -1870), (-3694, -4642, 4415)), 1, 1, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0418 : BasePool := (.node gPool3p62_pool62_part_0416
    gPool3p62_pool62_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0419 : BasePool := (.node gPool3p62_pool62_part_0415
    gPool3p62_pool62_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0420 : BasePool := (.leaf ⟨((5345, -70, -5110), (2534,
    -6385, 2738), (-4438, -3730, -4591)), 1, 3,
    15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0421 : BasePool := (.leaf ⟨((2305, -5770, 4010), (-2806,
    -4625, -5042), (6442, 50, -3631)), 4, 3, 11,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0422 : BasePool := (.node gPool3p62_pool62_part_0420
    gPool3p62_pool62_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0423 : BasePool := (.leaf ⟨((2641, -6638, 1910), (2690,
    -895, -6830), (6362, 3134, 2095)), 2, 4, 9,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0424 : BasePool := (.leaf ⟨((-1105, 7190, 1330), (-4522,
    -1729, 5590), (5746, 22, 4655)), 2, 4, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0425 : BasePool := (.node gPool3p62_pool62_part_0423
    gPool3p62_pool62_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0426 : BasePool := (.node gPool3p62_pool62_part_0422
    gPool3p62_pool62_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0427 : BasePool := (.node gPool3p62_pool62_part_0419
    gPool3p62_pool62_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0428 : BasePool := (.leaf ⟨((5887, -3970, -2066), (290,
    3745, -6370), (4466, 4990, 3137)),
    3, 3, 8, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0429 : BasePool := (.leaf ⟨((-6545, -470, 3410), (1870,
    5665, 4370), (-2890, 4730, -4895)), 2, 0,
    17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0430 : BasePool := (.node gPool3p62_pool62_part_0428
    gPool3p62_pool62_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0431 : BasePool := (.leaf ⟨((6001, -2690, 3382), (4318,
    3505, -4874), (170, 5930, 4415)), 1, 3,
    17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0432 : BasePool := (.leaf ⟨((527, 6914, 2570), (-2414,
    -2273, 6610), (6970, -1310, 2095)), 1, 4, 17,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0433 : BasePool := (.node gPool3p62_pool62_part_0431
    gPool3p62_pool62_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0434 : BasePool := (.node gPool3p62_pool62_part_0430
    gPool3p62_pool62_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0435 : BasePool := (.leaf ⟨((-2305, 6662, 2234), (-890,
    -2609, 6862), (6970, 1870, 1615)),
    1, 6, 15, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0436 : BasePool := (.leaf ⟨((2111, -3430, 6202), (6902,
    2465, -986), (-1610, 6070, 3905)), 2, 3,
    16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0437 : BasePool := (.node gPool3p62_pool62_part_0435
    gPool3p62_pool62_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0438 : BasePool := (.leaf ⟨((3535, -2030, 6170), (-5858,
    -4031, 2030), (2806, -5858, -3535)), 2,
    4, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0439 : BasePool := (.leaf ⟨((-401, -5710, -4682), (-1682,
    -4495, 5626), (-7190, 1370, -1055)), 3, 3,
    10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0440 : BasePool := (.node gPool3p62_pool62_part_0438
    gPool3p62_pool62_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0441 : BasePool := (.node gPool3p62_pool62_part_0437
    gPool3p62_pool62_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0442 : BasePool := (.node gPool3p62_pool62_part_0434
    gPool3p62_pool62_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0443 : BasePool := (.node gPool3p62_pool62_part_0427
    gPool3p62_pool62_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0444 : BasePool := (.node gPool3p62_pool62_part_0412
    gPool3p62_pool62_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0445 : BasePool := (.leaf ⟨((65, 6694, -3142), (-6970,
    1105,
    2210), (2470, 2942, 6319)), 3, 6, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0446 : BasePool := (.leaf ⟨((2927, -1190, -6686), (-2570,
    6545,
    -2290), (6286, 3230, 2177)), 4, 3, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0447 : BasePool := (.node gPool3p62_pool62_part_0445
    gPool3p62_pool62_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0448 : BasePool := (.leaf ⟨((-7105, -1610, -1270), (290,
    3745,
    -6370), (2030, -6170, -3535)), 3, 0, 8, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0449 : BasePool := (.leaf ⟨((2833, 106, -6830), (4394,
    5633,
    1910),
    (5230, -4790, 2095)), 1, 4, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0450 : BasePool := (.node gPool3p62_pool62_part_0448
    gPool3p62_pool62_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0451 : BasePool := (.node gPool3p62_pool62_part_0447
    gPool3p62_pool62_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0452 : BasePool := (.leaf ⟨((5423, -4114, -2890), (-4814,
    -3023, -4730), (1450, 5350, -4895)), 1, 4, 14, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0453 : BasePool := (.leaf ⟨((5215, 3230, 4130), (1670,
    -6545,
    3010), (4970, -1190, -5345)), 4, 0, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0454 : BasePool := (.node gPool3p62_pool62_part_0452
    gPool3p62_pool62_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0455 : BasePool := (.leaf ⟨((-4415, 5630, 1870), (-3694,
    -785, -6358), (-4642, -4730, 3281)), 3, 3, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0456 : BasePool := (.leaf ⟨((-6001, -782, 4250), (4318,
    -799,
    5950), (-170, 7310, 1105)), 3, 4, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0457 : BasePool := (.node gPool3p62_pool62_part_0455
    gPool3p62_pool62_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0458 : BasePool := (.node gPool3p62_pool62_part_0454
    gPool3p62_pool62_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0459 : BasePool := (.node gPool3p62_pool62_part_0451
    gPool3p62_pool62_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0460 : BasePool := (.leaf ⟨((-4705, 5390, 1870),
    (3190, 4495, -4930), (-4730, -2330, -5185)), 2, 0, 1, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0461 : BasePool := (.leaf ⟨((1105, 7310, 170), (-7190,
    1055, 1370), (1330, -370, 7265)), 4, 0, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0462 : BasePool := (.node gPool3p62_pool62_part_0460
    gPool3p62_pool62_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0463 : BasePool := (.leaf ⟨((-6525, 576, 3432), (0,
    7293, -1224), (-3480, -1080, -6435)), 0, 6, 8, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0464 : BasePool := (.leaf ⟨((-385, 3170, 6670), (-470,
    6655,
    -3190), (-7370, -590, -145)), 2, 0, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0465 : BasePool := (.node gPool3p62_pool62_part_0463
    gPool3p62_pool62_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0466 : BasePool := (.node gPool3p62_pool62_part_0462
    gPool3p62_pool62_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0467 : BasePool := (.leaf ⟨((-4365, 5796, 1428),
    (3780, 4053, -4896), (-4620, -2160, -5355)), 0, 5, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0468 : BasePool := (.leaf ⟨((5643, -1224, -4620),
    (-3960, 2805, -5580), (2676, 6732, 1485)), 0, 4, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0469 : BasePool := (.node gPool3p62_pool62_part_0467
    gPool3p62_pool62_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0470 : BasePool := (.leaf ⟨((-2161, -6970,
    -1198), (6698, -1615, -2686), (2270, -1870, 6785)), 1, 2, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0471 : BasePool := (.leaf ⟨((-1711, 2030,
    6902), (-3598, -6385, 986), (6230, -3130, 2465)), 1, 2, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0472 : BasePool := (.node gPool3p62_pool62_part_0470
    gPool3p62_pool62_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0473 : BasePool := (.node gPool3p62_pool62_part_0469
    gPool3p62_pool62_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0474 : BasePool := (.node gPool3p62_pool62_part_0466
    gPool3p62_pool62_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0475 : BasePool := (.node gPool3p62_pool62_part_0459
    gPool3p62_pool62_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0476 : BasePool := (.leaf ⟨((5537, -2470, -4234), (3850,
    6145, 1450), (3034, -3290, 5887)), 1, 2, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0477 : BasePool := (.leaf ⟨((1615, 6970, 1870), (2234,
    -2305, 6662), (6862, -890, -2609)), 1, 2, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0478 : BasePool := (.node gPool3p62_pool62_part_0476
    gPool3p62_pool62_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0479 : BasePool := (.leaf ⟨((2465, -4930, -4930), (6386,
    3695, -502), (2798, -4090, 5489)), 1, 2, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0480 : BasePool := (.leaf ⟨((271, 7390, 22), (-3422, 145,
    -6554), (-6550, 230, 3425)), 1, 3, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0481 : BasePool := (.node gPool3p62_pool62_part_0479
    gPool3p62_pool62_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0482 : BasePool := (.node gPool3p62_pool62_part_0478
    gPool3p62_pool62_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0483 : BasePool := (.leaf ⟨((2833, -6830, 106), (5230,
    2095,
    -4790), (4394, 1910, 5633)), 1, 3, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0484 : BasePool := (.leaf ⟨((-5615, 2470, -4130), (314,
    -6145, -4102), (-4802, -3290, 4561)), 1, 3, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0485 : BasePool := (.node gPool3p62_pool62_part_0483
    gPool3p62_pool62_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0486 : BasePool := (.leaf ⟨((527, 2570, 6914), (6970,
    2095,
    -1310), (-2414, 6610, -2273)), 1, 3, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0487 : BasePool := (.leaf ⟨((-191, 5038, 5410), (2750,
    -4975, 4730), (6862, 2134, -1745)), 1, 4, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0488 : BasePool := (.node gPool3p62_pool62_part_0486
    gPool3p62_pool62_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0489 : BasePool := (.node gPool3p62_pool62_part_0485
    gPool3p62_pool62_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0490 : BasePool := (.node gPool3p62_pool62_part_0482
    gPool3p62_pool62_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0491 : BasePool := (.leaf ⟨((5825, -4186, -1798), (230,
    3185, -6670), (4550, 5198, 2639)), 1, 5, 6,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0492 : BasePool := (.leaf ⟨((1055, 6914, 2402), (-4930,
    2465, -4930), (-5410, -898, 4961)), 1, 5, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0493 : BasePool := (.node gPool3p62_pool62_part_0491
    gPool3p62_pool62_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0494 : BasePool := (.leaf ⟨((6785, -2914, 398), (-2270,
    -5825, -3950), (1870, 3502, -6239)), 1, 5, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0495 : BasePool := (.leaf ⟨((3775, 6334, 562), (-3730,
    2735,
    -5770), (-5150, 2662, 4591)), 1, 5, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0496 : BasePool := (.node gPool3p62_pool62_part_0494
    gPool3p62_pool62_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0497 : BasePool := (.node gPool3p62_pool62_part_0493
    gPool3p62_pool62_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0498 : BasePool := (.leaf ⟨((6545, -2422, -2446), (-2890,
    -6721, -1078), (-1870, 1910, -6895)), 1, 5, 18,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0499 : BasePool := (.leaf ⟨((785, -1666, -7162), (6770,
    2975, 50), (2870, -6562, 1841)), 1, 6, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0500 : BasePool := (.node gPool3p62_pool62_part_0498
    gPool3p62_pool62_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0501 : BasePool := (.leaf ⟨((-5345, 5110, 70), (-1190,
    -1343, 7174), (4970, 5174, 1793)), 1, 6, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0502 : BasePool := (.leaf ⟨((-6655, 1430, 2890), (3194,
    2015, 6358), (442, 6970, -2431)), 2, 3, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0503 : BasePool := (.node gPool3p62_pool62_part_0501
    gPool3p62_pool62_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0504 : BasePool := (.node gPool3p62_pool62_part_0500
    gPool3p62_pool62_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0505 : BasePool := (.node gPool3p62_pool62_part_0497
    gPool3p62_pool62_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0506 : BasePool := (.node gPool3p62_pool62_part_0490
    gPool3p62_pool62_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0507 : BasePool := (.node gPool3p62_pool62_part_0475
    gPool3p62_pool62_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0508 : BasePool := (.node gPool3p62_pool62_part_0444
    gPool3p62_pool62_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0509 : BasePool := (.node gPool3p62_pool62_part_0381
    gPool3p62_pool62_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p62_pool62_part_0510 : BasePool := (.node gPool3p62_pool62_part_0254
    gPool3p62_pool62_part_0509)

/-- Generated certificate root. -/
noncomputable def pool62 : BasePool := gPool3p62_pool62_part_0510

theorem pool62_ok : poolValid 17 29 dirs17 dirs29 pool62 = true := by
  decide +kernel

end Sun273568.Quad.Geo3
