/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable5

/-! # Quad Geo Pool5p29 -/

@[expose] public section

namespace Sun273568.Quad.Geo5
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool29` for the quad geo pool5p29 case. -/
noncomputable abbrev gPool5p29_pool29_part_0000 : BasePool := (.leaf ⟨((-5255, -470, 3890), (-3814,
    2105, -4898), (-898, -6190, -1961)), 2, 3, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0001 : BasePool := (.leaf ⟨((1175, -4570, -4550), (2506,
    4585,
    -3958), (5942, -1030, 2569)), 2, 3, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0002 : BasePool := (.node gPool5p29_pool29_part_0000
    gPool5p29_pool29_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0003 : BasePool := (.leaf ⟨((6025, -1070, -2350), (146,
    -5815, 3022), (-2578, -2830, -5321)), 2, 3, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0004 : BasePool := (.leaf ⟨((-4999, -1318, 4030), (-3110,
    -3095, -4870), (2882, -5626, 1735)), 2, 4, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0005 : BasePool := (.node gPool5p29_pool29_part_0003
    gPool5p29_pool29_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0006 : BasePool := (.node gPool5p29_pool29_part_0002
    gPool5p29_pool29_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0007 : BasePool := (.leaf ⟨((-2105, 6190,
    470), (4898, 1961, -3890), (-3814, -898, -5255)), 2, 4, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0008 : BasePool := (.leaf ⟨((-5161, 3698, 1630),
    (590, 3305, -5630), (-3998, -4286, -2935)), 2, 4, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0009 : BasePool := (.node gPool5p29_pool29_part_0007
    gPool5p29_pool29_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0010 : BasePool := (.leaf ⟨((3305, -1918,
    5326), (-5390, -2951, 2282), (1730, -5530, -3065)), 2, 5, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0011 : BasePool := (.leaf ⟨((1975, -4886,
    -3898), (70, 4105, -5110), (6250, 1498, 1289)), 2, 5, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0012 : BasePool := (.node gPool5p29_pool29_part_0010
    gPool5p29_pool29_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0013 : BasePool := (.node gPool5p29_pool29_part_0009
    gPool5p29_pool29_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0014 : BasePool := (.node gPool5p29_pool29_part_0006
    gPool5p29_pool29_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0015 : BasePool := (.leaf ⟨((-2455, 5990, 1030), (-6070,
    -2473, -86), (310, -986, 6473)), 2, 6, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0016 : BasePool := (.leaf ⟨((1591,
    5762, -2690), (-4430, -985, -4730), (-4562, 2966, 3655)), 3, 4, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0017 : BasePool := (.node gPool5p29_pool29_part_0015
    gPool5p29_pool29_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0018 : BasePool := (.leaf ⟨((-5305, 1126, -3682), (-1030,
    -6455, -490), (-3710, 182, 5401)), 3, 5, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0019 : BasePool := (.leaf ⟨((5495, -1982, -2974), (3490,
    4151, 3682), (770, -4670, 4535)), 3, 6, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0020 : BasePool := (.node gPool5p29_pool29_part_0018
    gPool5p29_pool29_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0021 : BasePool := (.node gPool5p29_pool29_part_0017
    gPool5p29_pool29_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0022 : BasePool := (.leaf ⟨((-295, -6530, 490), (-3074,
    -295, -5782), (5782, -490, -3049)), 4, 2, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0023 : BasePool := (.leaf ⟨((-5801, 3050, -118), (982,
    1625,
    -6274), (-2890, -5570, -1895)), 4, 2, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0024 : BasePool := (.node gPool5p29_pool29_part_0022
    gPool5p29_pool29_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0025 : BasePool := (.leaf ⟨((-1225, 6430, -350), (-6014,
    -1015, 2402), (2302, 770, 6089)), 4, 3, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0026 : BasePool := (.leaf ⟨((-4823, -286, 4430), (1214,
    -6377, 910), (4270, 1490, 4745)), 4, 4, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0027 : BasePool := (.node gPool5p29_pool29_part_0025
    gPool5p29_pool29_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0028 : BasePool := (.node gPool5p29_pool29_part_0024
    gPool5p29_pool29_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0029 : BasePool := (.node gPool5p29_pool29_part_0021
    gPool5p29_pool29_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0030 : BasePool := (.node gPool5p29_pool29_part_0014
    gPool5p29_pool29_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0031 : BasePool := (.leaf ⟨((-4937, 2966, -3130), (-3866,
    -937, 5210), (1910, 5770, 2455)),
    4, 4, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0032 : BasePool := (.leaf ⟨((-1045, -4940, 4180), (-3572,
    3971, 3800), (-5396, -1672, -3325)), 4,
    4, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0033 : BasePool := (.node gPool5p29_pool29_part_0031
    gPool5p29_pool29_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0034 : BasePool := (.leaf ⟨((-1175, 4550, 4570), (5570,
    -1625, 3050), (3250, 4430, -3575)), 3,
    0, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0035 : BasePool := (.leaf ⟨((-1895, 1030, -6190), (-3670,
    5063, 1966), (5090, 4034, -887)), 2, 6, 12,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0036 : BasePool := (.node gPool5p29_pool29_part_0034
    gPool5p29_pool29_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0037 : BasePool := (.node gPool5p29_pool29_part_0033
    gPool5p29_pool29_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0038 : BasePool := (.leaf ⟨((4715, -3220, 3220), (3220,
    5635, 920), (-3220, 920, 5635)), 2,
    0, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0039 : BasePool := (.leaf ⟨((905, -5090, -4030), (6410,
    55,
    1370), (-1030, -4130, 4985)), 3, 0, 11,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0040 : BasePool := (.node gPool5p29_pool29_part_0038
    gPool5p29_pool29_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0041 : BasePool := (.leaf ⟨((4265, 1030, -4870), (2270,
    5305, 3110), (4430, -3710, 3095)), 3, 0, 19,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0042 : BasePool := (.leaf ⟨((2205, 2640, 5580), (-3744,
    5283, -1020), (-4908, -2844, 3285)), 0, 1, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0043 : BasePool := (.node gPool5p29_pool29_part_0041
    gPool5p29_pool29_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0044 : BasePool := (.node gPool5p29_pool29_part_0040
    gPool5p29_pool29_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0045 : BasePool := (.node gPool5p29_pool29_part_0037
    gPool5p29_pool29_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0046 : BasePool := (.leaf ⟨((-1317, -3240, 5544), (1944,
    -5595, -2808), (6120, 1080, 2085)),
    0, 2, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0047 : BasePool := (.leaf ⟨((2115, 1980, 5880), (-6204,
    747,
    1980), (-72, -6204, 2115)), 0, 4, 20,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0048 : BasePool := (.node gPool5p29_pool29_part_0046
    gPool5p29_pool29_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0049 : BasePool := (.leaf ⟨((3815, 5330, 70), (-1282,
    1001,
    -6350), (-5174, 3682, 1625)), 2, 4, 20,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0050 : BasePool := (.leaf ⟨((-3415, -4774, -2918),
    (-2570,
    4375, -4150), (4970, -1018, -4151)), 2, 6, 7,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0051 : BasePool := (.node gPool5p29_pool29_part_0049
    gPool5p29_pool29_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0052 : BasePool := (.node gPool5p29_pool29_part_0048
    gPool5p29_pool29_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0053 : BasePool := (.leaf ⟨((4345, 4670, 1510), (1310,
    -3047, 5654), (4730, -3446, -2953)),
    3, 5, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0054 : BasePool := (.leaf ⟨((2875, 4600, 3680), (5704,
    -3197, -460), (1472, 3404, -5405)), 2, 4,
    4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0055 : BasePool := (.node gPool5p29_pool29_part_0053
    gPool5p29_pool29_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0056 : BasePool := (.leaf ⟨((3515, 1520, 5320), (-3344,
    5605, 608), (-4408, -3040, 3781)), 2, 2,
    0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0057 : BasePool := (.leaf ⟨((5355, -3060, -2220), (-2316,
    387, -6120), (2988, 5784, -765)), 0, 1, 4,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0058 : BasePool := (.node gPool5p29_pool29_part_0056
    gPool5p29_pool29_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0059 : BasePool := (.node gPool5p29_pool29_part_0055
    gPool5p29_pool29_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0060 : BasePool := (.node gPool5p29_pool29_part_0052
    gPool5p29_pool29_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0061 : BasePool := (.node gPool5p29_pool29_part_0045
    gPool5p29_pool29_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0062 : BasePool := (.node gPool5p29_pool29_part_0030
    gPool5p29_pool29_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0063 : BasePool := (.leaf ⟨((3017, -3130, 4906), (-2390,
    -5705,
    -2170), (5306, -790, -3767)), 2, 2, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0064 : BasePool := (.leaf ⟨((-6103, -2270, -754), (2350,
    -5305,
    -3050), (446, -3110, 5753)), 3, 2, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0065 : BasePool := (.node gPool5p29_pool29_part_0063
    gPool5p29_pool29_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0066 : BasePool := (.leaf ⟨((-1771, -3772, -5060), (5428,
    1771, -3220), (3220, -5060, 2645)), 2, 4, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0067 : BasePool := (.leaf ⟨((-6025, -2050, 1570), (2570,
    -4375,
    4150), (-250, 4430, 4825)), 2, 0, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0068 : BasePool := (.node gPool5p29_pool29_part_0066
    gPool5p29_pool29_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0069 : BasePool := (.node gPool5p29_pool29_part_0065
    gPool5p29_pool29_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0070 : BasePool := (.leaf ⟨((55, -1370, 6410), (4130,
    4985, 1030), (-5090, 4030, 905)), 2, 0, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0071 : BasePool := (.leaf ⟨((315, 5880, 2880), (6408,
    315,
    -1344), (-1344, 2880, -5733)), 0, 3, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0072 : BasePool := (.node gPool5p29_pool29_part_0070
    gPool5p29_pool29_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0073 : BasePool := (.leaf ⟨((5949, 1080, -2532), (-1560,
    -3645, -5220), (-2268, 5340, -3051)), 0, 3, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0074 : BasePool := (.leaf ⟨((2667, 4644, -3780), (3780,
    -4515, -2880), (-4644, -1008, -4515)), 0, 4, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0075 : BasePool := (.node gPool5p29_pool29_part_0073
    gPool5p29_pool29_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0076 : BasePool := (.node gPool5p29_pool29_part_0072
    gPool5p29_pool29_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0077 : BasePool := (.node gPool5p29_pool29_part_0069
    gPool5p29_pool29_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0078 : BasePool := (.leaf ⟨((2759,
    -4138, -4270), (2570, -3415, 4970), (-5362, -3766, 185)), 1, 1, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0079 : BasePool := (.leaf ⟨((-4937, -2966,
    3130), (3866, -937, 5210), (-1910, 5770, 2455)), 1, 1, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0080 : BasePool := (.node gPool5p29_pool29_part_0078
    gPool5p29_pool29_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0081 : BasePool := (.leaf ⟨((887, 4034,
    5090), (-1966, 5063, -3670), (-6190, -1030, 1895)), 1, 4, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0082 : BasePool := (.leaf ⟨((-5161, 3998, 590),
    (1630, 2935, -5630), (-3698, -4286, -3305)), 1, 4, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0083 : BasePool := (.node gPool5p29_pool29_part_0081
    gPool5p29_pool29_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0084 : BasePool := (.node gPool5p29_pool29_part_0080
    gPool5p29_pool29_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0085 : BasePool := (.leaf ⟨((-215,
    1030, 6470), (-5542, -3481, 370), (3494, -5458, 985)), 2, 1, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0086 : BasePool := (.leaf ⟨((6343, -926,
    1370), (-674, -6407, -1210), (1510, 1030, -6295)), 2, 1, 19, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0087 : BasePool := (.node gPool5p29_pool29_part_0085
    gPool5p29_pool29_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0088 : BasePool := (.leaf ⟨((3017, 2390,
    -5306), (3130, -5705, -790), (-4906, -2170, -3767)), 2, 3, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0089 : BasePool := (.leaf ⟨((4535, 770, -4670),
    (-2702, -4889, -3430), (-3886, 4298, -3065)), 2, 4, 19, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0090 : BasePool := (.node gPool5p29_pool29_part_0088
    gPool5p29_pool29_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0091 : BasePool := (.node gPool5p29_pool29_part_0087
    gPool5p29_pool29_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0092 : BasePool := (.node gPool5p29_pool29_part_0084
    gPool5p29_pool29_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0093 : BasePool := (.node gPool5p29_pool29_part_0077
    gPool5p29_pool29_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0094 : BasePool := (.leaf ⟨((-5545, 3410, -770), (770,
    -217,
    -6506), (-3410, -5594, -217)), 2, 5, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0095 : BasePool := (.leaf ⟨((-5705, 118, -3226), (2390,
    -4249, -4382), (-2170, -4990, 3655)), 2, 5, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0096 : BasePool := (.node gPool5p29_pool29_part_0094
    gPool5p29_pool29_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0097 : BasePool := (.leaf ⟨((-6505, -610, -530), (-610,
    887,
    6466), (-530, 6466, -937)), 2, 5, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0098 : BasePool := (.leaf ⟨((-5495, 3370, 1190), (2330,
    5033, -3494), (-2710, -2506, -5417)), 2, 6, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0099 : BasePool := (.node gPool5p29_pool29_part_0097
    gPool5p29_pool29_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0100 : BasePool := (.node gPool5p29_pool29_part_0096
    gPool5p29_pool29_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0101 : BasePool := (.leaf ⟨((-505, 4730, 4510), (4730,
    -2857, 3526), (4510, 3526, -3193)), 2, 6, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0102 : BasePool := (.leaf ⟨((695, 26, -6518), (2570,
    -6025,
    250), (-5990, -2582, -649)), 2, 6, 19, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0103 : BasePool := (.node gPool5p29_pool29_part_0101
    gPool5p29_pool29_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0104 : BasePool := (.leaf ⟨((-6025, -2150, 1430), (-2522,
    4121, -4430), (554, -4622, -4615)), 3, 4, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0105 : BasePool := (.leaf ⟨((5753, -3046, 770), (-2954,
    -4697, 3490), (-1070, -3410, -5495)), 1, 1, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0106 : BasePool := (.node gPool5p29_pool29_part_0104
    gPool5p29_pool29_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0107 : BasePool := (.node gPool5p29_pool29_part_0103
    gPool5p29_pool29_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0108 : BasePool := (.node gPool5p29_pool29_part_0100
    gPool5p29_pool29_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0109 : BasePool := (.leaf ⟨((-5591, -1238, -3190),
    (-2150,
    6025, 1430), (2662, 2266,
    -5545)), 2, 1, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0110 : BasePool := (.leaf ⟨((6185, 770, -2030), (-1778,
    -1721, -6070), (-1246, 6278,
    -1415)), 2, 4, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0111 : BasePool := (.node gPool5p29_pool29_part_0109
    gPool5p29_pool29_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0112 : BasePool := (.leaf ⟨((-3285, -2532, -5076),
    (-5220,
    3645, 1560), (2220,
    4824, -3843)), 0, 5, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0113 : BasePool := (.leaf ⟨((3065, -1730, -5530), (-1370,
    -6295, 1210), (-5630, 590,
    -3305)), 3, 0, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0114 : BasePool := (.node gPool5p29_pool29_part_0112
    gPool5p29_pool29_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0115 : BasePool := (.node gPool5p29_pool29_part_0111
    gPool5p29_pool29_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0116 : BasePool := (.leaf ⟨((-55, -5390, -3730), (3110,
    -3305, 4730),
    (-5770, -1730, 2585)), 3, 0, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0117 : BasePool := (.leaf ⟨((4125, 5076, 432), (-2700,
    1707,
    5724), (4320,
    -3780, 3165)), 0, 6, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0118 : BasePool := (.node gPool5p29_pool29_part_0116
    gPool5p29_pool29_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0119 : BasePool := (.leaf ⟨((-3645, -2532, -4824),
    (-5220,
    3285, 2220),
    (1560, 5076, -3843)), 0, 6, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0120 : BasePool := (.leaf ⟨((2953, -5654, -1510), (3446,
    3047, -4670),
    (4730, 1310, 4345)), 2, 4, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0121 : BasePool := (.node gPool5p29_pool29_part_0119
    gPool5p29_pool29_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0122 : BasePool := (.node gPool5p29_pool29_part_0118
    gPool5p29_pool29_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0123 : BasePool := (.node gPool5p29_pool29_part_0115
    gPool5p29_pool29_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0124 : BasePool := (.node gPool5p29_pool29_part_0108
    gPool5p29_pool29_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0125 : BasePool := (.node gPool5p29_pool29_part_0093
    gPool5p29_pool29_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0126 : BasePool := (.node gPool5p29_pool29_part_0062
    gPool5p29_pool29_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0127 : BasePool := (.leaf ⟨((2633, -5294, -2830), (5794,
    1433, 2710), (-1570, -3590, 5255)), 3, 4, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0128 : BasePool := (.leaf ⟨((-5495, -3410, 1070), (2710,
    -5255, -2830), (2330, -1930, 5815)), 2, 0, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0129 : BasePool := (.node gPool5p29_pool29_part_0127
    gPool5p29_pool29_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0130 : BasePool := (.leaf ⟨((-1755, 4920, 3960), (-1560,
    3645, -5220), (-6120, -2340, 195)), 0, 0, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0131 : BasePool := (.leaf ⟨((1155, -5580, 3240), (-1548,
    -3435, -5364), (6264, 180, -1923)), 0, 2, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0132 : BasePool := (.node gPool5p29_pool29_part_0130
    gPool5p29_pool29_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0133 : BasePool := (.node gPool5p29_pool29_part_0129
    gPool5p29_pool29_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0134 : BasePool := (.leaf ⟨((1449, -1518, -6210), (-3450,
    5175, -2070), (5382, 3726, 345)), 0, 1,
    14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0135 : BasePool := (.leaf ⟨((-2875, -5704, -1472), (4600,
    -3197, 3404), (-3680, 460, 5405)), 2, 5, 20,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0136 : BasePool := (.node gPool5p29_pool29_part_0134
    gPool5p29_pool29_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0137 : BasePool := (.leaf ⟨((2603, 5396, -2660), (6004,
    -2147, 1520), (380, -3040, -5795)), 2, 4, 0,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0138 : BasePool := (.leaf ⟨((-2115, 5880, 1980), (-4920,
    -315, -4320), (-3780, -2880, 4515)), 0, 0, 14,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0139 : BasePool := (.node gPool5p29_pool29_part_0137
    gPool5p29_pool29_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0140 : BasePool := (.node gPool5p29_pool29_part_0136
    gPool5p29_pool29_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0141 : BasePool := (.node gPool5p29_pool29_part_0133
    gPool5p29_pool29_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0142 : BasePool := (.leaf ⟨((4345, 4570, 1790), (4670,
    -4585, 370), (1510, 1030,
    -6295)), 2, 0, 19, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0143 : BasePool := (.leaf ⟨((-985, 6070, 2270), (-370,
    -2345, 6110), (6470, 790, 695)), 3,
    0, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0144 : BasePool := (.node gPool5p29_pool29_part_0142
    gPool5p29_pool29_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0145 : BasePool := (.leaf ⟨((-1945, 610, 6230), (4790,
    4345,
    1070), (-4030, 4870, -1735)), 3,
    0, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0146 : BasePool := (.leaf ⟨((4221, 3828, -3240), (972,
    -4779, -4380), (-4920, 2340, -3645)), 0, 1, 9,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0147 : BasePool := (.node gPool5p29_pool29_part_0145
    gPool5p29_pool29_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0148 : BasePool := (.node gPool5p29_pool29_part_0144
    gPool5p29_pool29_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0149 : BasePool := (.leaf ⟨((1923, 5364, -3240), (180,
    -3435, -5580), (-6264, 1548, -1155)),
    0, 1, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0150 : BasePool := (.leaf ⟨((-3165, -4320, -3780),
    (-5616,
    1437, 3060), (-1188, 4716, -4395)), 0,
    1, 19, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0151 : BasePool := (.node gPool5p29_pool29_part_0149
    gPool5p29_pool29_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0152 : BasePool := (.leaf ⟨((-2781, -4800, -3492), (720,
    3555, -5460), (5892, -2700, -981)),
    0, 3, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0153 : BasePool := (.leaf ⟨((-3747, 4320, -3204), (-1296,
    -4515, -4572), (-5220, -1980, 3435)), 0,
    3, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0154 : BasePool := (.node gPool5p29_pool29_part_0152
    gPool5p29_pool29_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0155 : BasePool := (.node gPool5p29_pool29_part_0151
    gPool5p29_pool29_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0156 : BasePool := (.node gPool5p29_pool29_part_0148
    gPool5p29_pool29_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0157 : BasePool := (.node gPool5p29_pool29_part_0141
    gPool5p29_pool29_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0158 : BasePool := (.leaf ⟨((405, -6540, -180), (-6516,
    -387, -600),
    (588, 216, -6525)), 0, 4, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0159 : BasePool := (.leaf ⟨((765, -2220, 6120), (4716,
    4437,
    1020), (-4488,
    4284, 2115)), 0, 4, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0160 : BasePool := (.node gPool5p29_pool29_part_0158
    gPool5p29_pool29_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0161 : BasePool := (.leaf ⟨((-2205, 5580, 2640), (-2220,
    1899, -5868),
    (-5760, -2868, 1251)), 0, 5, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0162 : BasePool := (.leaf ⟨((-2205, 3744, 4908), (2640,
    5283, -2844),
    (-5580, 1020, -3285)), 0, 6, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0163 : BasePool := (.node gPool5p29_pool29_part_0161
    gPool5p29_pool29_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0164 : BasePool := (.node gPool5p29_pool29_part_0160
    gPool5p29_pool29_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0165 : BasePool := (.leaf ⟨((4125, -5076, -432), (2700,
    1707, 5724), (-4320, -3780, 3165)), 0, 6, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0166 : BasePool := (.leaf ⟨((4457, 4226, 2290), (3326,
    -457,
    -5630), (-3470, 4990, -2455)), 2, 1, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0167 : BasePool := (.node gPool5p29_pool29_part_0165
    gPool5p29_pool29_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0168 : BasePool := (.leaf ⟨((-5753, -2954, 1070), (3046,
    -4697, 3410), (-770, 3490, 5495)), 2, 1, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0169 : BasePool := (.leaf ⟨((2455, -5630, -2290), (1934,
    3065,
    -5462), (5762, 1370, 2809)), 2, 3, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0170 : BasePool := (.node gPool5p29_pool29_part_0168
    gPool5p29_pool29_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0171 : BasePool := (.node gPool5p29_pool29_part_0167
    gPool5p29_pool29_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0172 : BasePool := (.node gPool5p29_pool29_part_0164
    gPool5p29_pool29_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0173 : BasePool := (.leaf ⟨((-5689, -898,
    3130), (3250, -1175, 5570), (-202, 6386, 1465)), 2, 4, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0174 : BasePool := (.leaf ⟨((5159, -3262, -2390),
    (-3730, -5335, -770), (-1562, 1966, -6055)), 2, 4, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0175 : BasePool := (.node gPool5p29_pool29_part_0173
    gPool5p29_pool29_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0176 : BasePool := (.leaf ⟨((-1511, -602,
    6350), (2170, -6185, -70), (5998, 2086, 1625)), 2, 4, 20, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0177 : BasePool := (.leaf ⟨((-1625, -5174, -3682),
    (70, -3815, 5330), (-6350, 1282, 1001)), 2, 5, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0178 : BasePool := (.node gPool5p29_pool29_part_0176
    gPool5p29_pool29_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0179 : BasePool := (.node gPool5p29_pool29_part_0175
    gPool5p29_pool29_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0180 : BasePool := (.leaf ⟨((-5945,
    -2750, -250), (-2350, 4727, 3886), (-1450, 3614, -5273)), 2, 5, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0181 : BasePool := (.leaf ⟨((2345, 3010,
    5330), (-5762, -841, 3010), (2066, -5762, 2345)), 3, 1, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0182 : BasePool := (.node gPool5p29_pool29_part_0180
    gPool5p29_pool29_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0183 : BasePool := (.leaf ⟨((-3449, -5482,
    -1010), (790, 695, -6470), (5518, -3526, 295)), 3, 1, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0184 : BasePool := (.leaf ⟨((2953, 5654, 1510),
    (-3446, 3047, -4670), (-4730, 1310, 4345)), 3, 1, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0185 : BasePool := (.node gPool5p29_pool29_part_0183
    gPool5p29_pool29_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0186 : BasePool := (.node gPool5p29_pool29_part_0182
    gPool5p29_pool29_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0187 : BasePool := (.node gPool5p29_pool29_part_0179
    gPool5p29_pool29_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0188 : BasePool := (.node gPool5p29_pool29_part_0172
    gPool5p29_pool29_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0189 : BasePool := (.node gPool5p29_pool29_part_0157
    gPool5p29_pool29_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0190 : BasePool := (.leaf ⟨((4999, 2882, -3110), (-4030,
    1735, -4870), (-1318, 5626, 3095)), 3, 1, 11,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0191 : BasePool := (.leaf ⟨((5159, 3262, 2390), (3730,
    -5335, -770), (1562, 1966, -6055)), 3, 1, 20, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0192 : BasePool := (.node gPool5p29_pool29_part_0190
    gPool5p29_pool29_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0193 : BasePool := (.leaf ⟨((5977, 2414, -1190), (2414,
    -3527, 4970), (1190, -4970, -4105)), 3, 4, 20, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0194 : BasePool := (.leaf ⟨((1975, 4886, 3898), (-70,
    4105,
    -5110), (-6250, 1498, 1289)), 3, 5, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0195 : BasePool := (.node gPool5p29_pool29_part_0193
    gPool5p29_pool29_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0196 : BasePool := (.node gPool5p29_pool29_part_0192
    gPool5p29_pool29_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0197 : BasePool := (.leaf ⟨((-1895, -1030, 6190), (3670,
    5063, 1966), (-5090, 4034, -887)), 3, 6, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0198 : BasePool := (.leaf ⟨((455, -6110, 2330), (6430,
    -7,
    -1274), (1190, 2374, 5993)), 3, 6, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0199 : BasePool := (.node gPool5p29_pool29_part_0197
    gPool5p29_pool29_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0200 : BasePool := (.leaf ⟨((-253, -6440, 1196), (5704,
    -805, -3128), (3220, 920, 5635)), 3, 2, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0201 : BasePool := (.leaf ⟨((1045, 5396, -3572), (-4180,
    3325, 3800), (4940, 1672, 3971)), 3, 5, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0202 : BasePool := (.node gPool5p29_pool29_part_0200
    gPool5p29_pool29_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0203 : BasePool := (.node gPool5p29_pool29_part_0199
    gPool5p29_pool29_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0204 : BasePool := (.node gPool5p29_pool29_part_0196
    gPool5p29_pool29_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0205 : BasePool := (.leaf ⟨((2085, -2808, 5544), (1080,
    -5595, -3240), (6120, 1944, -1317)), 0, 6, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0206 : BasePool := (.leaf ⟨((-1225, -4666, 4438), (6070,
    -2345, -790), (2150, 3962, 4759)), 2, 6, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0207 : BasePool := (.node gPool5p29_pool29_part_0205
    gPool5p29_pool29_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0208 : BasePool := (.leaf ⟨((1449, 1518, 6210), (3450,
    5175,
    -2070), (-5382, 3726, 345)), 0, 4, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0209 : BasePool := (.leaf ⟨((-5495, -2710, -2330),
    (-3410,
    5255, 1930), (1070, 2830, -5815)), 3, 0, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0210 : BasePool := (.node gPool5p29_pool29_part_0208
    gPool5p29_pool29_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0211 : BasePool := (.node gPool5p29_pool29_part_0207
    gPool5p29_pool29_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0212 : BasePool := (.leaf ⟨((6237, 1116, 1680), (-60,
    -5355,
    3780), (2016, -3612, -5085)), 0, 1, 7,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0213 : BasePool := (.leaf ⟨((-3645, -4380, -3240),
    (-4068,
    -405, 5124), (-3624, 4860, -2493)), 0, 3, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0214 : BasePool := (.node gPool5p29_pool29_part_0212
    gPool5p29_pool29_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0215 : BasePool := (.leaf ⟨((3197, -3404, -4600), (460,
    5405, -3680), (5704, 1472, 2875)), 3, 1, 20, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0216 : BasePool := (.leaf ⟨((-4617, -2394, -3990), (3990,
    855, -5130), (2394, -6042, 855)), 0, 4, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0217 : BasePool := (.node gPool5p29_pool29_part_0215
    gPool5p29_pool29_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0218 : BasePool := (.node gPool5p29_pool29_part_0214
    gPool5p29_pool29_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0219 : BasePool := (.node gPool5p29_pool29_part_0211
    gPool5p29_pool29_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0220 : BasePool := (.node gPool5p29_pool29_part_0204
    gPool5p29_pool29_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0221 : BasePool := (.leaf ⟨((-2855, 910, -5830), (4310,
    4745, -1370), (4030, -4430,
    -2665)), 2, 0, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0222 : BasePool := (.leaf ⟨((-5255, -1570, -3590), (470,
    -6215, 2030), (-3890, 1370,
    5095)), 3, 0, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0223 : BasePool := (.node gPool5p29_pool29_part_0221
    gPool5p29_pool29_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0224 : BasePool := (.leaf ⟨((2695, -2890, 5230), (5090,
    -1895, -3670), (3130, 5570,
    1465)), 3, 0, 20, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0225 : BasePool := (.leaf ⟨((1557, -924, 6300), (-3780,
    5085, 1680), (-5124, -4032, 675)),
    0, 1, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0226 : BasePool := (.node gPool5p29_pool29_part_0224
    gPool5p29_pool29_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0227 : BasePool := (.node gPool5p29_pool29_part_0223
    gPool5p29_pool29_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0228 : BasePool := (.leaf ⟨((1923, 6264, 180), (3240,
    -1155,
    5580), (5364, -1548,
    -3435)), 0, 1, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0229 : BasePool := (.leaf ⟨((1557, 924, -6300), (3780,
    5085,
    1680), (5124, -4032, 675)),
    0, 4, 20, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0230 : BasePool := (.node gPool5p29_pool29_part_0228
    gPool5p29_pool29_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0231 : BasePool := (.leaf ⟨((3045, 2304, -5328), (5760,
    -453, 3096), (720, -6120, -2235)),
    0, 5, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0232 : BasePool := (.leaf ⟨((-1125, -6336, 1248), (4800,
    27,
    4464), (-4320, 1680, 4635)), 0, 6, 20,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0233 : BasePool := (.node gPool5p29_pool29_part_0231
    gPool5p29_pool29_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0234 : BasePool := (.node gPool5p29_pool29_part_0230
    gPool5p29_pool29_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0235 : BasePool := (.node gPool5p29_pool29_part_0227
    gPool5p29_pool29_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0236 : BasePool := (.leaf ⟨((3367, 1606, 5390), (4906,
    2233,
    -3730), (-2750, 5950,
    -55)), 2, 1, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0237 : BasePool := (.leaf ⟨((215, 6470, 1030), (4342,
    631,
    -4870), (-4906, 842, -4265)), 2,
    1, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0238 : BasePool := (.node gPool5p29_pool29_part_0236
    gPool5p29_pool29_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0239 : BasePool := (.leaf ⟨((-455, -1190, -6430), (-6518,
    601, 350), (526, 6418, -1225)), 2,
    1, 20, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0240 : BasePool := (.leaf ⟨((6553, 70, 146), (-70, -4105,
    5110), (146, -5110, -4103)), 2, 3, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0241 : BasePool := (.node gPool5p29_pool29_part_0239
    gPool5p29_pool29_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0242 : BasePool := (.node gPool5p29_pool29_part_0238
    gPool5p29_pool29_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0243 : BasePool := (.leaf ⟨((3367, -1606, -5390), (-4906,
    2233, -3730), (2750, 5950, -55)), 3, 4,
    20, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0244 : BasePool := (.leaf ⟨((-5495, -3370, -1190),
    (-2330,
    5033, -3494), (2710, -2506, -5417)), 3, 6,
    11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0245 : BasePool := (.node gPool5p29_pool29_part_0243
    gPool5p29_pool29_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0246 : BasePool := (.leaf ⟨((-5605, -1520, -3040), (1520,
    4123, -4864), (3040, -4864, -3173)), 3,
    6, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0247 : BasePool := (.leaf ⟨((-5095, -4090, -530), (-2290,
    2105, 5770), (-3430, 4670, -3065)), 2, 0, 14,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0248 : BasePool := (.node gPool5p29_pool29_part_0246
    gPool5p29_pool29_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0249 : BasePool := (.node gPool5p29_pool29_part_0245
    gPool5p29_pool29_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0250 : BasePool := (.node gPool5p29_pool29_part_0242
    gPool5p29_pool29_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0251 : BasePool := (.node gPool5p29_pool29_part_0235
    gPool5p29_pool29_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0252 : BasePool := (.node gPool5p29_pool29_part_0220
    gPool5p29_pool29_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0253 : BasePool := (.node gPool5p29_pool29_part_0189
    gPool5p29_pool29_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0254 : BasePool := (.node gPool5p29_pool29_part_0126
    gPool5p29_pool29_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0255 : BasePool := (.leaf ⟨((-3095, 5410, 2030),
    (310, 2455, -6070), (-5770, -2770, -1415)), 2, 0, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0256 : BasePool := (.leaf ⟨((-3305, -5530, 1210),
    (-5630, 3065, -1370), (590, -1730, -6295)), 3, 0, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0257 : BasePool := (.node gPool5p29_pool29_part_0255
    gPool5p29_pool29_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0258 : BasePool := (.leaf ⟨((3555, -5364, 1248),
    (5460, 3627, 36), (-720, 1020, 6435)), 0, 5, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0259 : BasePool := (.leaf ⟨((-4437, -4716, -1020), (2220,
    -765, -6120), (4284, -4488, 2115)), 0, 1, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0260 : BasePool := (.node gPool5p29_pool29_part_0258
    gPool5p29_pool29_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0261 : BasePool := (.node gPool5p29_pool29_part_0257
    gPool5p29_pool29_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0262 : BasePool := (.leaf ⟨((2403, -5760,
    2004), (-6096, -2205, 972), (-180, -2220, -6165)), 0, 2, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0263 : BasePool := (.leaf ⟨((-3267, 4920, 2844),
    (1944, -2115, 5892), (5340, 3780, -405)), 0, 2, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0264 : BasePool := (.node gPool5p29_pool29_part_0262
    gPool5p29_pool29_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0265 : BasePool := (.leaf ⟨((-1323, -6420, 36),
    (3564, -765, -5448), (5340, -1080, 3645)), 0, 2, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0266 : BasePool := (.leaf ⟨((1917, 5580, 2856), (-1356,
    3285, -5508), (-6120, 1020, 2115)), 0, 2, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0267 : BasePool := (.node gPool5p29_pool29_part_0265
    gPool5p29_pool29_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0268 : BasePool := (.node gPool5p29_pool29_part_0264
    gPool5p29_pool29_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0269 : BasePool := (.node gPool5p29_pool29_part_0261
    gPool5p29_pool29_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0270 : BasePool := (.leaf ⟨((-4293,
    4800, -1224), (576, -1125, -6432), (-4920, -4320, 315)), 0, 2, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0271 : BasePool := (.leaf ⟨((4131, 4380,
    2592), (3780, -405, -5340), (-3408, 4860, -2781)), 0, 3, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0272 : BasePool := (.node gPool5p29_pool29_part_0270
    gPool5p29_pool29_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0273 : BasePool := (.leaf ⟨((-4293,
    -4800, 1224), (-576, -1125, -6432), (4920, -4320, 315)), 0, 3, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0274 : BasePool := (.leaf ⟨((-1323, 6300,
    -1236), (-2436, 675, 6048), (5940, 1680, 2205)), 0, 3, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0275 : BasePool := (.node gPool5p29_pool29_part_0273
    gPool5p29_pool29_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0276 : BasePool := (.node gPool5p29_pool29_part_0272
    gPool5p29_pool29_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0277 : BasePool := (.leaf ⟨((-3435, 1980, 5220), (-4356,
    2883, -3960), (-3492, -5544, -195)), 0, 4, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0278 : BasePool := (.leaf ⟨((-3435, -5220, 1980), (3204,
    -3747, -4320), (4572, -1296, 4515)), 0, 4, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0279 : BasePool := (.node gPool5p29_pool29_part_0277
    gPool5p29_pool29_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0280 : BasePool := (.leaf ⟨((-3165, -5616, 1188), (-4320,
    1437, -4716), (3780, -3060, -4395)), 0, 6, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0281 : BasePool := (.leaf ⟨((5355, 2988, 2316), (-2220,
    -765, 6120), (3060, -5784, 387)), 0, 6, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0282 : BasePool := (.node gPool5p29_pool29_part_0280
    gPool5p29_pool29_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0283 : BasePool := (.node gPool5p29_pool29_part_0279
    gPool5p29_pool29_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0284 : BasePool := (.node gPool5p29_pool29_part_0276
    gPool5p29_pool29_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0285 : BasePool := (.node gPool5p29_pool29_part_0269
    gPool5p29_pool29_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0286 : BasePool := (.leaf ⟨((-2537, 6034, 350), (-1666,
    -1063, 6250), (5810, 2330,
    1945)), 2, 1, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0287 : BasePool := (.leaf ⟨((-3143, -4274, -3850),
    (-5074,
    -7, 4150), (-2710, 4970,
    -3305)), 2, 1, 20, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0288 : BasePool := (.node gPool5p29_pool29_part_0286
    gPool5p29_pool29_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0289 : BasePool := (.leaf ⟨((-1015, -6430, -770), (6014,
    -1225, 2302), (-2402,
    -350, 6089)), 2, 2, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0290 : BasePool := (.leaf ⟨((-4985, -4130, -1030), (4046,
    -4105, -3122), (1322,
    -3010, 5671)), 2, 2, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0291 : BasePool := (.node gPool5p29_pool29_part_0289
    gPool5p29_pool29_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0292 : BasePool := (.node gPool5p29_pool29_part_0288
    gPool5p29_pool29_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0293 : BasePool := (.leaf ⟨((2855, -1030, -5810), (-2506,
    -6055,
    -158), (-5342, 2290, -3031)), 2, 2, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0294 : BasePool := (.leaf ⟨((-695, 5230, 3890), (6334,
    1465,
    -838),
    (-1538, 3670, -5209)), 2, 2, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0295 : BasePool := (.node gPool5p29_pool29_part_0293
    gPool5p29_pool29_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0296 : BasePool := (.leaf ⟨((1465, -5570, -3130), (-6386,
    -1175,
    -898), (202, 3250, -5689)), 2, 2, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0297 : BasePool := (.leaf ⟨((-4823, -4430, -286), (4270,
    -4745, 1490),
    (-1214, 910, 6377)), 2, 3, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0298 : BasePool := (.node gPool5p29_pool29_part_0296
    gPool5p29_pool29_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0299 : BasePool := (.node gPool5p29_pool29_part_0295
    gPool5p29_pool29_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0300 : BasePool := (.node gPool5p29_pool29_part_0292
    gPool5p29_pool29_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0301 : BasePool := (.leaf ⟨((-1225, -3430, -5450),
    (5354, -3625, 1078), (-3578, -4250, 3479)), 2, 3, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0302 : BasePool := (.leaf ⟨((-3305, -5522, -1246),
    (4690, -3479, 2978), (-3170, 610, 5705)), 2, 5, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0303 : BasePool := (.node gPool5p29_pool29_part_0301
    gPool5p29_pool29_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0304 : BasePool := (.leaf ⟨((-3305, 5650, 350),
    (3170, 2183, -5306), (-4690, -2506, -3833)), 2, 5, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0305 : BasePool := (.leaf ⟨((-695, 6334, 1538),
    (-5230, -1465, 3670), (3890, -838, 5209)), 2, 6, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0306 : BasePool := (.node gPool5p29_pool29_part_0304
    gPool5p29_pool29_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0307 : BasePool := (.node gPool5p29_pool29_part_0303
    gPool5p29_pool29_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0308 : BasePool := (.leaf ⟨((-6329,
    530, -1622), (1678, 3065, -5546), (310, -5770, -3095)), 3, 2, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0309 : BasePool := (.leaf ⟨((-2935, 4930,
    3170), (-194, -3625, 5458), (5858, 2350, 1769)), 3, 2, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0310 : BasePool := (.node gPool5p29_pool29_part_0308
    gPool5p29_pool29_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0311 : BasePool := (.leaf ⟨((-2857, -4730,
    -3526), (-4730, -505, 4510), (-3526, 4510, -3193)), 3, 2, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0312 : BasePool := (.leaf ⟨((4823, 4270, 1214),
    (-4430, 4745, 910), (-286, -1490, 6377)), 3, 2, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0313 : BasePool := (.node gPool5p29_pool29_part_0311
    gPool5p29_pool29_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0314 : BasePool := (.node gPool5p29_pool29_part_0310
    gPool5p29_pool29_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0315 : BasePool := (.node gPool5p29_pool29_part_0307
    gPool5p29_pool29_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0316 : BasePool := (.node gPool5p29_pool29_part_0300
    gPool5p29_pool29_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0317 : BasePool := (.node gPool5p29_pool29_part_0285
    gPool5p29_pool29_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0318 : BasePool := (.leaf ⟨((5767, -3106, 250), (194,
    -167,
    -6550), (3110, 5770, -55)), 3, 4, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0319 : BasePool := (.leaf ⟨((-505, -5654, 3278), (-4730,
    2585, 3730), (-4510, -2078, -4279)), 3, 5, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0320 : BasePool := (.node gPool5p29_pool29_part_0318
    gPool5p29_pool29_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0321 : BasePool := (.leaf ⟨((-3305, 5522, 1246), (-4690,
    -3479, 2978), (3170, 610, 5705)), 3, 5, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0322 : BasePool := (.leaf ⟨((-1225, 4666, -4438), (-6070,
    -2345, -790), (-2150, 3962, 4759)), 3, 6, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0323 : BasePool := (.node gPool5p29_pool29_part_0321
    gPool5p29_pool29_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0324 : BasePool := (.node gPool5p29_pool29_part_0320
    gPool5p29_pool29_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0325 : BasePool := (.leaf ⟨((-5255, -3394, -1958), (1570,
    -4825, 4150), (-3590, 2858, 4681)), 3, 6,
    18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0326 : BasePool := (.leaf ⟨((4985, -2402, -3514), (-4130,
    -4039, -3098), (-1030, 4570, -4585)), 3, 6, 20,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0327 : BasePool := (.node gPool5p29_pool29_part_0325
    gPool5p29_pool29_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0328 : BasePool := (.leaf ⟨((-805, -3128, -5704), (-920,
    -5635, 3220), (-6440, 1196, 253)), 3, 5, 8,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0329 : BasePool := (.leaf ⟨((-6295, -1654, 778), (-1030,
    905, -6410), (1510, -6278, -1129)), 2, 5, 12,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0330 : BasePool := (.node gPool5p29_pool29_part_0328
    gPool5p29_pool29_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0331 : BasePool := (.node gPool5p29_pool29_part_0327
    gPool5p29_pool29_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0332 : BasePool := (.node gPool5p29_pool29_part_0324
    gPool5p29_pool29_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0333 : BasePool := (.leaf ⟨((5033, 2506, -3370), (3494,
    -5417, 1190), (-2330, -2710,
    -5495)), 3, 4, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0334 : BasePool := (.leaf ⟨((-1465, -6386, -202), (5570,
    -1175, -3250), (3130, -898,
    5689)), 3, 6, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0335 : BasePool := (.node gPool5p29_pool29_part_0333
    gPool5p29_pool29_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0336 : BasePool := (.leaf ⟨((-6295, 1210, 1370), (1030,
    6407, -926), (-1510, -674,
    -6343)), 3, 6, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0337 : BasePool := (.leaf ⟨((-3305, -814, 5602), (-5570,
    1625, -3050), (-1010, -6298,
    -1511)), 3, 6, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0338 : BasePool := (.node gPool5p29_pool29_part_0336
    gPool5p29_pool29_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0339 : BasePool := (.node gPool5p29_pool29_part_0335
    gPool5p29_pool29_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0340 : BasePool := (.leaf ⟨((-6365, -1520, 380), (608,
    -931,
    6460),
    (-1444, 6308, 1045)), 2, 1, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0341 : BasePool := (.leaf ⟨((4221, 3828, 3240), (972,
    -4779,
    4380), (4920,
    -2340, -3645)), 0, 1, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0342 : BasePool := (.node gPool5p29_pool29_part_0340
    gPool5p29_pool29_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0343 : BasePool := (.leaf ⟨((2115, 72, -6204), (-5880,
    2115,
    -1980), (1980,
    6204, 747)), 0, 5, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0344 : BasePool := (.leaf ⟨((2085, 2808, -5544), (-1080,
    -5595, -3240), (-6120, 1944,
    -1317)), 0, 6, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0345 : BasePool := (.node gPool5p29_pool29_part_0343
    gPool5p29_pool29_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0346 : BasePool := (.node gPool5p29_pool29_part_0342
    gPool5p29_pool29_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0347 : BasePool := (.node gPool5p29_pool29_part_0339
    gPool5p29_pool29_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0348 : BasePool := (.node gPool5p29_pool29_part_0332
    gPool5p29_pool29_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0349 : BasePool := (.leaf ⟨((6295, 1210, 1370), (1738,
    -2441, -5830), (-566, 5962, -2665)), 2, 1, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0350 : BasePool := (.leaf ⟨((3271, 4930, 2822), (5678,
    -2935,
    -1454), (170, 3170, -5735)), 2, 3, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0351 : BasePool := (.node gPool5p29_pool29_part_0349
    gPool5p29_pool29_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0352 : BasePool := (.leaf ⟨((1801, 5482, 3110), (1030,
    2935,
    -5770), (-6218, 2074, -55)), 2, 4, 20, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0353 : BasePool := (.leaf ⟨((3575, 1826, 5182), (-4430,
    4615, 1430),
    (-3250, -4282, 3751)), 2, 6, 20, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0354 : BasePool := (.node gPool5p29_pool29_part_0352
    gPool5p29_pool29_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0355 : BasePool := (.node gPool5p29_pool29_part_0351
    gPool5p29_pool29_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0356 : BasePool := (.leaf ⟨((5735, -530, -3130), (-2638,
    -4391, -4090), (-1766, 4838, -4055)), 3, 4, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0357 : BasePool := (.leaf ⟨((-3305, -5650, -350), (-3170,
    2183, -5306), (4690, -2506, -3833)), 3, 5, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0358 : BasePool := (.node gPool5p29_pool29_part_0356
    gPool5p29_pool29_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0359 : BasePool := (.leaf ⟨((4745, -3998, 2114),
    (-1490, 1511, 6202), (-4270, -4970, 185)), 3, 6, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0360 : BasePool := (.leaf ⟨((2235, -6120, 720), (3096,
    453, -5760), (5328, 2304, 3045)), 0, 1, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0361 : BasePool := (.node gPool5p29_pool29_part_0359
    gPool5p29_pool29_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0362 : BasePool := (.node gPool5p29_pool29_part_0358
    gPool5p29_pool29_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0363 : BasePool := (.node gPool5p29_pool29_part_0355
    gPool5p29_pool29_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0364 : BasePool := (.leaf ⟨((-1155, 6264,
    -1548), (3240, 1923, 5364), (5580, 180, -3435)), 0, 5, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0365 : BasePool := (.leaf ⟨((-3575, 5182, 1826),
    (-3250, -3751, 4282), (4430, 1430, 4615)), 2, 5, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0366 : BasePool := (.node gPool5p29_pool29_part_0364
    gPool5p29_pool29_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0367 : BasePool := (.leaf ⟨((-4345, -3730,
    3190), (610, 3817, 5294), (-4870, 3806, -2183)), 2, 6, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0368 : BasePool := (.leaf ⟨((1945, -6250, -350),
    (-6230, -1897, -746), (610, 554, -6503)), 3, 5, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0369 : BasePool := (.node gPool5p29_pool29_part_0367
    gPool5p29_pool29_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0370 : BasePool := (.node gPool5p29_pool29_part_0366
    gPool5p29_pool29_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0371 : BasePool := (.leaf ⟨((3325, 4180,
    -3800), (-1900, -3325, -5320), (-5320, 3800, -475)), 1, 0, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0372 : BasePool := (.leaf ⟨((5957, 2024,
    1840), (920, -5635, 3220), (2576, -2668, -5405)), 2, 4, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0373 : BasePool := (.node gPool5p29_pool29_part_0371
    gPool5p29_pool29_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0374 : BasePool := (.leaf ⟨((4117, 3956,
    -3220), (-5060, 2645, -3220), (-644, 4508, 4715)), 4, 1, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0375 : BasePool := (.leaf ⟨((253, 6440, 1196),
    (5704, -805, 3128), (3220, 920, -5635)), 4, 3, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0376 : BasePool := (.node gPool5p29_pool29_part_0374
    gPool5p29_pool29_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0377 : BasePool := (.node gPool5p29_pool29_part_0373
    gPool5p29_pool29_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0378 : BasePool := (.node gPool5p29_pool29_part_0370
    gPool5p29_pool29_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0379 : BasePool := (.node gPool5p29_pool29_part_0363
    gPool5p29_pool29_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0380 : BasePool := (.node gPool5p29_pool29_part_0348
    gPool5p29_pool29_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0381 : BasePool := (.node gPool5p29_pool29_part_0317
    gPool5p29_pool29_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0382 : BasePool := (.leaf ⟨((-1955, -3680, -5060),
    (-5888,
    2875, 184), (2116, 4600, -4163)), 1, 3, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0383 : BasePool := (.leaf ⟨((-1219, -5980, 2392), (-5980,
    1955, 1840), (-2392, -1840, -5819)), 2, 3, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0384 : BasePool := (.node gPool5p29_pool29_part_0382
    gPool5p29_pool29_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0385 : BasePool := (.leaf ⟨((-5221, -1472, -3680),
    (-1472,
    6371, -460), (3680, 460, -5405)), 4, 4, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0386 : BasePool := (.leaf ⟨((2603, 2660, 5396), (-380,
    -5795, 3040), (6004, -1520, -2147)), 1, 3, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0387 : BasePool := (.node gPool5p29_pool29_part_0385
    gPool5p29_pool29_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0388 : BasePool := (.node gPool5p29_pool29_part_0384
    gPool5p29_pool29_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0389 : BasePool := (.leaf ⟨((-5795, -380, -3040), (-2204,
    5035, 3572), (2128, 4180, -4579)), 2, 3, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0390 : BasePool := (.leaf ⟨((5545, 3190, -1430), (-3410,
    4345, -3530), (-770, 3730, 5335)), 1, 0, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0391 : BasePool := (.node gPool5p29_pool29_part_0389
    gPool5p29_pool29_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0392 : BasePool := (.leaf ⟨((-3305, -4730, 3110), (1730,
    2585, 5770), (-5390, 3730, -55)), 2, 0, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0393 : BasePool := (.leaf ⟨((5705, 3170, 610), (3130,
    -5735,
    530), (790, -170, -6505)), 2, 0, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0394 : BasePool := (.node gPool5p29_pool29_part_0392
    gPool5p29_pool29_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0395 : BasePool := (.node gPool5p29_pool29_part_0391
    gPool5p29_pool29_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0396 : BasePool := (.node gPool5p29_pool29_part_0388
    gPool5p29_pool29_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0397 : BasePool := (.leaf ⟨((1465, -3130, -5570), (-5230,
    2695, -2890), (3670, 5090, -1895)), 3, 0, 17,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0398 : BasePool := (.leaf ⟨((-5335, -2170, -3130),
    (-1570,
    -3655, 5210), (-3470, 4990, 2455)), 1, 0, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0399 : BasePool := (.node gPool5p29_pool29_part_0397
    gPool5p29_pool29_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0400 : BasePool := (.leaf ⟨((695, -6250, 1850), (-3250,
    -1945, -5350), (5650, -350, -3305)), 1, 0, 20, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0401 : BasePool := (.leaf ⟨((-5575, -3430, -350), (-350,
    1225, -6430), (3430, -5450, -1225)), 2, 0, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0402 : BasePool := (.node gPool5p29_pool29_part_0400
    gPool5p29_pool29_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0403 : BasePool := (.node gPool5p29_pool29_part_0399
    gPool5p29_pool29_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0404 : BasePool := (.leaf ⟨((295, 6470, 1010), (-6530,
    215,
    530), (490, -1030, 6455)), 4, 0, 2,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0405 : BasePool := (.leaf ⟨((-3655, -4730, -2690), (1870,
    -4135, 4730), (-5110, 1870, 3655)), 4, 0, 18,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0406 : BasePool := (.node gPool5p29_pool29_part_0404
    gPool5p29_pool29_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0407 : BasePool := (.leaf ⟨((-5495, -3490, 770), (1190,
    -455, 6430), (-3370, 5530, 1015)), 4, 0, 18,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0408 : BasePool := (.leaf ⟨((4105, 4130, -3010), (70,
    3815,
    5330), (5110, -3370, 2345)), 4, 0, 20, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0409 : BasePool := (.node gPool5p29_pool29_part_0407
    gPool5p29_pool29_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0410 : BasePool := (.node gPool5p29_pool29_part_0406
    gPool5p29_pool29_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0411 : BasePool := (.node gPool5p29_pool29_part_0403
    gPool5p29_pool29_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0412 : BasePool := (.node gPool5p29_pool29_part_0396
    gPool5p29_pool29_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0413 : BasePool := (.leaf ⟨((6055, 2390, 770), (-2510,
    5705,
    2030), (70, -2170,
    6185)), 4, 0, 20, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0414 : BasePool := (.leaf ⟨((5691, 288, 3240), (-288,
    -6459,
    1080), (3240, -1080, -5595)),
    0, 1, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0415 : BasePool := (.node gPool5p29_pool29_part_0413
    gPool5p29_pool29_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0416 : BasePool := (.leaf ⟨((-405, -6420, -1260), (6228,
    -765, 1896), (-2004, -1080, 6147)),
    0, 3, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0417 : BasePool := (.leaf ⟨((3747, 4320, 3204), (1296,
    -4515, 4572), (5220, -1980, -3435)), 0, 3,
    11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0418 : BasePool := (.node gPool5p29_pool29_part_0416
    gPool5p29_pool29_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0419 : BasePool := (.node gPool5p29_pool29_part_0415
    gPool5p29_pool29_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0420 : BasePool := (.leaf ⟨((4293, 4320, -2424), (2976,
    315,
    5832), (3960, -4920,
    -1755)), 0, 3, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0421 : BasePool := (.leaf ⟨((-55, -5770, 3110), (3730,
    -2585, -4730), (5390, 1730,
    3305)), 1, 0, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0422 : BasePool := (.node gPool5p29_pool29_part_0420
    gPool5p29_pool29_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0423 : BasePool := (.leaf ⟨((-3095, 310, -5770), (-5410,
    -2455, 2770), (-2030,
    6070, 1415)), 2, 0, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0424 : BasePool := (.leaf ⟨((4345, -4870, -610), (-1070,
    -1735, 6230), (-4790, -4030,
    -1945)), 4, 0, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0425 : BasePool := (.node gPool5p29_pool29_part_0423
    gPool5p29_pool29_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0426 : BasePool := (.node gPool5p29_pool29_part_0422
    gPool5p29_pool29_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0427 : BasePool := (.node gPool5p29_pool29_part_0419
    gPool5p29_pool29_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0428 : BasePool := (.leaf ⟨((-6165, 180, -2220), (-2004,
    2403,
    5760), (972, 6096, -2205)), 0, 1, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0429 : BasePool := (.leaf ⟨((-789, 5580, 3348), (5580,
    -1155, 3240),
    (3348, 3240, -4611)), 0, 2, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0430 : BasePool := (.node gPool5p29_pool29_part_0428
    gPool5p29_pool29_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0431 : BasePool := (.leaf ⟨((27, -1680, -6336), (-4464,
    4635,
    -1248), (4800, 4320, -1125)), 0, 3, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0432 : BasePool := (.leaf ⟨((-1749, -2340, -5868), (6300,
    -195,
    -1800), (468, -6120, 2301)), 0, 3, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0433 : BasePool := (.node gPool5p29_pool29_part_0431
    gPool5p29_pool29_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0434 : BasePool := (.node gPool5p29_pool29_part_0430
    gPool5p29_pool29_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0435 : BasePool := (.leaf ⟨((-3165, -3780, 4320),
    (-1188, -4395, -4716), (5616, -3060, 1437)), 0, 3, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0436 : BasePool := (.leaf ⟨((-387, -3060, -5784),
    (2316, 5355, -2988), (6120, -2220, 765)), 0, 3, 19, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0437 : BasePool := (.node gPool5p29_pool29_part_0435
    gPool5p29_pool29_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0438 : BasePool := (.leaf ⟨((1317, 1944, 6120),
    (-3240, 5595, -1080), (-5544, -2808, 2085)), 0, 4, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0439 : BasePool := (.leaf ⟨((477, -3936, -5220),
    (-5040, -3555, 2220), (-4164, 3852, -3285)), 0, 4, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0440 : BasePool := (.node gPool5p29_pool29_part_0438
    gPool5p29_pool29_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0441 : BasePool := (.node gPool5p29_pool29_part_0437
    gPool5p29_pool29_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0442 : BasePool := (.node gPool5p29_pool29_part_0434
    gPool5p29_pool29_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0443 : BasePool := (.node gPool5p29_pool29_part_0427
    gPool5p29_pool29_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0444 : BasePool := (.node gPool5p29_pool29_part_0412
    gPool5p29_pool29_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0445 : BasePool := (.leaf ⟨((-4059, -3288, -3960),
    (-1512,
    -4059, 4920), (-4920, 3960, 1755)), 0, 4, 18,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0446 : BasePool := (.leaf ⟨((-405, 4068, 5124), (4380,
    -3645, 3240), (4860, 3624, -2493)), 0, 5, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0447 : BasePool := (.node gPool5p29_pool29_part_0445
    gPool5p29_pool29_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0448 : BasePool := (.leaf ⟨((-765, 4716, 4488), (-2220,
    -4437, 4284), (6120, -1020, 2115)), 0, 5, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0449 : BasePool := (.leaf ⟨((-2085, -5544, 2808), (6120,
    -1317, 1944), (-1080, 3240, 5595)), 0, 5, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0450 : BasePool := (.node gPool5p29_pool29_part_0448
    gPool5p29_pool29_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0451 : BasePool := (.node gPool5p29_pool29_part_0447
    gPool5p29_pool29_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0452 : BasePool := (.leaf ⟨((2585, 5770, -1730), (3730,
    -55,
    5390), (4730, -3110, -3305)), 4, 0, 4,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0453 : BasePool := (.leaf ⟨((2883, 5544, -1980), (3960,
    -195, 5220), (4356, -3492, -3435)), 0, 1, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0454 : BasePool := (.node gPool5p29_pool29_part_0452
    gPool5p29_pool29_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0455 : BasePool := (.leaf ⟨((387, 6516, -600), (6540,
    -405,
    -180), (-216, -588, -6525)), 0, 1, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0456 : BasePool := (.leaf ⟨((5859, 2412, 1680), (-588,
    -2709, 5940), (2880, -5460, -2205)), 0, 1, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0457 : BasePool := (.node gPool5p29_pool29_part_0455
    gPool5p29_pool29_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0458 : BasePool := (.node gPool5p29_pool29_part_0454
    gPool5p29_pool29_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0459 : BasePool := (.node gPool5p29_pool29_part_0451
    gPool5p29_pool29_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0460 : BasePool := (.leaf ⟨((-4437, -4716, 1020), (2220,
    -765, 6120), (-4284, 4488, 2115)),
    0, 1, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0461 : BasePool := (.leaf ⟨((-4635, -1680, -4320),
    (-4464,
    -27, 4800), (-1248, 6336, -1125)), 0,
    1, 19, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0462 : BasePool := (.node gPool5p29_pool29_part_0460
    gPool5p29_pool29_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0463 : BasePool := (.leaf ⟨((6165, 180, 2220), (372,
    -6525,
    -504), (2196, 600, -6147)), 0, 2,
    2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0464 : BasePool := (.leaf ⟨((-5931, -2700, 708), (-2220,
    3555, -5040), (1692, -4800, -4131)), 0, 3, 20,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0465 : BasePool := (.node gPool5p29_pool29_part_0463
    gPool5p29_pool29_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0466 : BasePool := (.node gPool5p29_pool29_part_0462
    gPool5p29_pool29_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0467 : BasePool := (.leaf ⟨((-195, -3492, -5544), (5220,
    -3435, 1980), (-3960, -4356,
    2883)), 0, 6, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0468 : BasePool := (.leaf ⟨((675, 6048, 2436), (-1680,
    -2205, 5940), (6300, -1236, 1323)),
    0, 6, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0469 : BasePool := (.node gPool5p29_pool29_part_0467
    gPool5p29_pool29_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0470 : BasePool := (.leaf ⟨((-4395, -1188, -4716),
    (-3780,
    -3165, 4320), (-3060, 5616,
    1437)), 0, 6, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0471 : BasePool := (.leaf ⟨((905, 4030, -5090), (1030,
    4985,
    4130), (6410, -1370, 55)), 4,
    0, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0472 : BasePool := (.node gPool5p29_pool29_part_0470
    gPool5p29_pool29_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0473 : BasePool := (.node gPool5p29_pool29_part_0469
    gPool5p29_pool29_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0474 : BasePool := (.node gPool5p29_pool29_part_0466
    gPool5p29_pool29_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0475 : BasePool := (.node gPool5p29_pool29_part_0459
    gPool5p29_pool29_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0476 : BasePool := (.leaf ⟨((6459, -288, 1080), (288,
    -5691,
    -3240),
    (1080, 3240, -5595)), 0, 1, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0477 : BasePool := (.leaf ⟨((-2205, -1680, -5940), (6048,
    675, -2436), (1236,
    -6300, 1323)), 0, 2, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0478 : BasePool := (.node gPool5p29_pool29_part_0476
    gPool5p29_pool29_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0479 : BasePool := (.leaf ⟨((1557, -6300, -924), (5124,
    675,
    4032), (-3780,
    -1680, 5085)), 0, 2, 19, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0480 : BasePool := (.leaf ⟨((-3627, 5460, 36), (-5364,
    -3555, -1248), (-1020, -720,
    6435)), 0, 3, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0481 : BasePool := (.node gPool5p29_pool29_part_0479
    gPool5p29_pool29_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0482 : BasePool := (.node gPool5p29_pool29_part_0478
    gPool5p29_pool29_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0483 : BasePool := (.leaf ⟨((-675, -6300, 1680), (-5124,
    1557, 3780),
    (-4032, -924, -5085)), 0, 4, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0484 : BasePool := (.leaf ⟨((-5085, -2016, -3612), (1680,
    -6237, 1116),
    (-3780, -60, 5355)), 0, 6, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0485 : BasePool := (.node gPool5p29_pool29_part_0483
    gPool5p29_pool29_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0486 : BasePool := (.leaf ⟨((-5033, -3494, -2330), (2506,
    -5417,
    2710), (-3370, 1190, 5495)), 1, 1, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0487 : BasePool := (.leaf ⟨((937, 6466, -530), (6466,
    -887,
    610),
    (530, -610, -6505)), 1, 1, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0488 : BasePool := (.node gPool5p29_pool29_part_0486
    gPool5p29_pool29_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0489 : BasePool := (.node gPool5p29_pool29_part_0485
    gPool5p29_pool29_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0490 : BasePool := (.node gPool5p29_pool29_part_0482
    gPool5p29_pool29_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0491 : BasePool := (.leaf ⟨((775, -6350, -1430),
    (-1762, -1591, 6110), (-6266, -338, -1895)), 1, 1, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0492 : BasePool := (.leaf ⟨((-6329, -1622, -530),
    (-310, 3095, -5770), (1678, -5546, -3065)), 1, 1, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0493 : BasePool := (.node gPool5p29_pool29_part_0491
    gPool5p29_pool29_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0494 : BasePool := (.leaf ⟨((2183, -2506,
    -5650), (-5306, -3833, -350), (-3170, 4690, -3305)), 1, 1, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0495 : BasePool := (.leaf ⟨((-3463, -1534,
    -5350), (-2834, -4937, 3250), (-4790, 4030, 1945)), 1, 1, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0496 : BasePool := (.node gPool5p29_pool29_part_0494
    gPool5p29_pool29_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0497 : BasePool := (.node gPool5p29_pool29_part_0493
    gPool5p29_pool29_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0498 : BasePool := (.leaf ⟨((-905, -5090, 4030), (3022,
    3271, 4810), (-5746, 2522, 1895)), 1, 1, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0499 : BasePool := (.leaf ⟨((4073,
    4514, 2450), (686, -3577, 5450), (5090, -3130, -2695)), 1, 1, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0500 : BasePool := (.node gPool5p29_pool29_part_0498
    gPool5p29_pool29_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0501 : BasePool := (.leaf ⟨((6295,
    1510, 1030), (778, 1129, -6410), (-1654, 6278, 905)), 1, 1, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0502 : BasePool := (.leaf ⟨((-2743, 5426,
    2450), (-5726, -3143, 550), (1630, -1910, 6055)), 1, 1, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0503 : BasePool := (.node gPool5p29_pool29_part_0501
    gPool5p29_pool29_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0504 : BasePool := (.node gPool5p29_pool29_part_0500
    gPool5p29_pool29_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0505 : BasePool := (.node gPool5p29_pool29_part_0497
    gPool5p29_pool29_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0506 : BasePool := (.node gPool5p29_pool29_part_0490
    gPool5p29_pool29_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0507 : BasePool := (.node gPool5p29_pool29_part_0475
    gPool5p29_pool29_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0508 : BasePool := (.node gPool5p29_pool29_part_0444
    gPool5p29_pool29_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0509 : BasePool := (.node gPool5p29_pool29_part_0381
    gPool5p29_pool29_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p29_pool29_part_0510 : BasePool := (.node gPool5p29_pool29_part_0254
    gPool5p29_pool29_part_0509)

/-- Generated certificate root. -/
noncomputable def pool29 : BasePool := gPool5p29_pool29_part_0510

theorem pool29_ok : poolValid 19 23 dirs19 dirs23 pool29 = true := by
  decide +kernel

end Sun273568.Quad.Geo5
