/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable5

/-! # Quad Geo Pool5p27 -/

@[expose] public section

namespace Sun273568.Quad.Geo5
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool27` for the quad geo pool5p27 case. -/
noncomputable abbrev gPool5p27_pool27Part0000 : BasePool := (.leaf ⟨((-3655, -2966, 4562), (4730,
    985, 4430), (-2690, 5762, 1591)), 3, 5, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0001 : BasePool := (.leaf ⟨((-1945, 4030, 4790), (3250,
    4937,
    -2834), (-5350, 1534, -3463)), 3, 5, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0002 : BasePool := (.node gPool5p27_pool27Part0000
    gPool5p27_pool27Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0003 : BasePool := (.leaf ⟨((-985, -6218, 1826), (-6470,
    1049, 82), (-370, -1790, -6295)), 3, 5, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0004 : BasePool := (.leaf ⟨((-1895, 5090, 3670), (-6190,
    -887,
    -1966), (-1030, -4034, 5063)), 3, 5, 19, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0005 : BasePool := (.node gPool5p27_pool27Part0003
    gPool5p27_pool27Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0006 : BasePool := (.node gPool5p27_pool27Part0002
    gPool5p27_pool27Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0007 : BasePool := (.leaf ⟨((-4265, 4514, 2098),
    (-2270, 695, -6110), (-4430, -4702, 1111)), 3, 6, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0008 : BasePool := (.leaf ⟨((-5161, -3698, 1630),
    (-590, 3305, 5630), (-3998, 4286, -2935)), 4, 1, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0009 : BasePool := (.node gPool5p27_pool27Part0007
    gPool5p27_pool27Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0010 : BasePool := (.leaf ⟨((887, -4034, -5090),
    (1966, 5063, -3670), (6190, -1030, 1895)), 4, 1, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0011 : BasePool := (.leaf ⟨((-1015, -770, 6430), (-2402,
    6089, 350), (-6014, -2302, -1225)), 4, 1, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0012 : BasePool := (.node gPool5p27_pool27Part0010
    gPool5p27_pool27Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0013 : BasePool := (.node gPool5p27_pool27Part0009
    gPool5p27_pool27Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0014 : BasePool := (.node gPool5p27_pool27Part0006
    gPool5p27_pool27Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0015 : BasePool := (.leaf ⟨((-569,
    4958, 4250), (-1490, 4055, -4930), (-6358, -1394, 775)), 4, 1, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0016 : BasePool := (.leaf ⟨((-4681, -1958,
    4150), (-3590, 5255, -1570), (-2858, -3394, -4825)), 4, 1, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0017 : BasePool := (.node gPool5p27_pool27Part0015
    gPool5p27_pool27Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0018 : BasePool := (.leaf ⟨((-3991,
    5062, -1190), (2710, 3305, 4970), (4438, 2534, -4105)), 4, 1, 19, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0019 : BasePool := (.leaf ⟨((-4937, 1910,
    3866), (3130, -2455, 5210), (2966, 5770, 937)), 4, 3, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0020 : BasePool := (.node gPool5p27_pool27Part0018
    gPool5p27_pool27Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0021 : BasePool := (.node gPool5p27_pool27Part0017
    gPool5p27_pool27Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0022 : BasePool := (.leaf ⟨((2473,
    5990, 986), (-6070, 2455, 310), (-86, -1030, 6473)), 4, 3, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0023 : BasePool := (.leaf ⟨((-4297, 4846,
    -1010), (446, -953, -6470), (-4930, -4310, 295)), 4, 4, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0024 : BasePool := (.node gPool5p27_pool27Part0022
    gPool5p27_pool27Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0025 : BasePool := (.leaf ⟨((-2105, 5990,
    -1630), (3338, -359, -5630), (-5234, -2638, -2935)), 4, 4, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0026 : BasePool := (.leaf ⟨((-5635, -920,
    3220), (-2024, 5957, -1840), (-2668, -2576, -5405)), 4, 4, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0027 : BasePool := (.node gPool5p27_pool27Part0025
    gPool5p27_pool27Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0028 : BasePool := (.node gPool5p27_pool27Part0024
    gPool5p27_pool27Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0029 : BasePool := (.node gPool5p27_pool27Part0021
    gPool5p27_pool27Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0030 : BasePool := (.node gPool5p27_pool27Part0014
    gPool5p27_pool27Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0031 : BasePool := (.leaf ⟨((-6165, -1980, 1020), (-180,
    3435, 5580), (-2220, 5220, -3285)), 0, 0, 15,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0032 : BasePool := (.leaf ⟨((4923, -264, 4320), (-1800,
    -6075, 1680), (3936, -2448, -4635)), 0, 4, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0033 : BasePool := (.node gPool5p27_pool27Part0031
    gPool5p27_pool27Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0034 : BasePool := (.leaf ⟨((-4515, 2268, 4176), (-3780,
    -5205, -1260), (2880, -3276, 4893)), 0, 6, 1,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0035 : BasePool := (.leaf ⟨((2205, 2640, 5580), (-5760,
    -1251, 2868), (2220, -5868, 1899)), 0, 6, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0036 : BasePool := (.node gPool5p27_pool27Part0034
    gPool5p27_pool27Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0037 : BasePool := (.node gPool5p27_pool27Part0033
    gPool5p27_pool27Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0038 : BasePool := (.leaf ⟨((1755, -216, -6312), (1560,
    6363, 216), (6120, -1560, 1755)), 0, 6, 7,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0039 : BasePool := (.leaf ⟨((-4055, 1490, 4930), (-4090,
    -4745, -1930), (3130, -4270, 3865)), 3, 0, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0040 : BasePool := (.node gPool5p27_pool27Part0038
    gPool5p27_pool27Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0041 : BasePool := (.leaf ⟨((6055, -2290, -1030), (-1910,
    -2455, -5770), (1630, 5630, -2935)), 4, 0, 18,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0042 : BasePool := (.leaf ⟨((1251, 180, -6432), (6420,
    405,
    1260), (432, -6540, -99)), 0, 2, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0043 : BasePool := (.node gPool5p27_pool27Part0041
    gPool5p27_pool27Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0044 : BasePool := (.node gPool5p27_pool27Part0040
    gPool5p27_pool27Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0045 : BasePool := (.node gPool5p27_pool27Part0037
    gPool5p27_pool27Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0046 : BasePool := (.leaf ⟨((2493, 4860, -3624), (5124,
    405,
    4068), (3240, -4380, -3645)),
    0, 3, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0047 : BasePool := (.leaf ⟨((4059, -5112, -600), (-4488,
    -3141, -3600), (2520, 2640, -5445)), 0, 4,
    15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0048 : BasePool := (.node gPool5p27_pool27Part0046
    gPool5p27_pool27Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0049 : BasePool := (.leaf ⟨((1251, 432, 6420), (6432, 99,
    -1260), (-180, 6540, -405)), 0, 4, 18,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0050 : BasePool := (.leaf ⟨((-2345, 790, -6070), (3962,
    -4759, -2150), (-4666, -4438, 1225)), 2, 1, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0051 : BasePool := (.node gPool5p27_pool27Part0049
    gPool5p27_pool27Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0052 : BasePool := (.node gPool5p27_pool27Part0048
    gPool5p27_pool27Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0053 : BasePool := (.leaf ⟨((2633, -394, -5990), (4394,
    4583, 1630), (4090, -4670, 2105)), 2, 4,
    11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0054 : BasePool := (.leaf ⟨((-1511, 3998, -4970), (1490,
    -4745, -4270), (-6202, -2114, 185)), 3, 4, 9,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0055 : BasePool := (.node gPool5p27_pool27Part0053
    gPool5p27_pool27Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0056 : BasePool := (.leaf ⟨((3065, 3430, -4670), (4298,
    -4889, -770), (-3886, -2702, -4535)), 4, 4,
    18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0057 : BasePool := (.leaf ⟨((-5767, -194, -3110), (3106,
    167, -5770), (250, -6550, -55)), 4, 4, 18,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0058 : BasePool := (.node gPool5p27_pool27Part0056
    gPool5p27_pool27Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0059 : BasePool := (.node gPool5p27_pool27Part0055
    gPool5p27_pool27Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0060 : BasePool := (.node gPool5p27_pool27Part0052
    gPool5p27_pool27Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0061 : BasePool := (.node gPool5p27_pool27Part0045
    gPool5p27_pool27Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0062 : BasePool := (.node gPool5p27_pool27Part0030
    gPool5p27_pool27Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0063 : BasePool := (.leaf ⟨((-6455, -226, 1118), (530,
    5095,
    4090),
    (-1010, 4118, -4999)), 4, 6, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0064 : BasePool := (.leaf ⟨((1895, -5990, -1870), (6190,
    2105, -470),
    (1030, -1630, 6265)), 3, 0, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0065 : BasePool := (.node gPool5p27_pool27Part0063
    gPool5p27_pool27Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0066 : BasePool := (.leaf ⟨((-4345, -1310, 4730), (-4010,
    -2695,
    -4430), (2830, -5830, 985)), 3, 0, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0067 : BasePool := (.leaf ⟨((-4345, -610, 4870), (-2018,
    6151,
    -1030), (-4474, -2182, -4265)), 2, 1, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0068 : BasePool := (.node gPool5p27_pool27Part0066
    gPool5p27_pool27Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0069 : BasePool := (.node gPool5p27_pool27Part0065
    gPool5p27_pool27Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0070 : BasePool := (.leaf ⟨((1801, -3110, -5482),
    (6218, -55, 2074), (-1030, -5770, 2935)), 2, 2, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0071 : BasePool := (.leaf ⟨((-4985, 2686, 3302), (4030,
    4615, 2330), (-1370, 3802, -5161)), 2, 6, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0072 : BasePool := (.node gPool5p27_pool27Part0070
    gPool5p27_pool27Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0073 : BasePool := (.leaf ⟨((-4669, 4508, -920), (-92,
    1219, 6440), (4600, 4600, -805)), 2, 1, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0074 : BasePool := (.leaf ⟨((805, -4600, 4600), (-6440,
    -1219,
    -92), (920, -4508, -4669)), 3, 5, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0075 : BasePool := (.node gPool5p27_pool27Part0073
    gPool5p27_pool27Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0076 : BasePool := (.node gPool5p27_pool27Part0072
    gPool5p27_pool27Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0077 : BasePool := (.node gPool5p27_pool27Part0069
    gPool5p27_pool27Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0078 : BasePool := (.leaf ⟨((4117, 3220, 3956),
    (644, 4715, -4508), (-5060, 3220, 2645)), 2, 2, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0079 : BasePool := (.leaf ⟨((4761, 3450, -2898), (-4002,
    5175, -414), (2070, 2070, 5865)), 0, 3, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0080 : BasePool := (.node gPool5p27_pool27Part0078
    gPool5p27_pool27Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0081 : BasePool := (.leaf ⟨((-4825, -4430, -250), (-4150,
    4375, 2570), (-1570, 2050, -6025)), 3, 0, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0082 : BasePool := (.leaf ⟨((-2855, -4030, -4310), (5830,
    -2665, -1370), (-910, -4430, 4745)), 3, 0, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0083 : BasePool := (.node gPool5p27_pool27Part0081
    gPool5p27_pool27Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0084 : BasePool := (.node gPool5p27_pool27Part0080
    gPool5p27_pool27Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0085 : BasePool := (.leaf ⟨((-4515, -2268,
    -4176), (3780, -5205, -1260), (-2880, -3276, 4893)), 0, 6, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0086 : BasePool := (.leaf ⟨((3285, 2220,
    -5220), (-1020, 6165, 1980), (5580, -180, 3435)), 0, 0, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0087 : BasePool := (.node gPool5p27_pool27Part0085
    gPool5p27_pool27Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0088 : BasePool := (.leaf ⟨((-2695, 5830,
    1310), (4430, 985, 4730), (4010, 2830, -4345)), 3, 0, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0089 : BasePool := (.leaf ⟨((5475, 3600, -180),
    (2016, -2787, 5580), (2988, -4716, -3435)), 0, 1, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0090 : BasePool := (.node gPool5p27_pool27Part0088
    gPool5p27_pool27Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0091 : BasePool := (.node gPool5p27_pool27Part0087
    gPool5p27_pool27Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0092 : BasePool := (.node gPool5p27_pool27Part0084
    gPool5p27_pool27Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0093 : BasePool := (.node gPool5p27_pool27Part0077
    gPool5p27_pool27Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0094 : BasePool := (.leaf ⟨((27, 1680, 6336), (4464,
    4635,
    -1248), (-4800, 4320, -1125)), 0, 2, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0095 : BasePool := (.leaf ⟨((-3051, -5220, 2532), (5340,
    -3645, -1080), (2268, 1560, 5949)), 0, 2, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0096 : BasePool := (.node gPool5p27_pool27Part0094
    gPool5p27_pool27Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0097 : BasePool := (.leaf ⟨((981, 2700, -5892), (-5460,
    3555, 720), (3492, 4800, 2781)), 0, 2, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0098 : BasePool := (.leaf ⟨((-405,
    3780, -5340), (5892, -2115, -1944), (-2844, -4920, -3267)), 0, 2, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0099 : BasePool := (.node gPool5p27_pool27Part0097
    gPool5p27_pool27Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0100 : BasePool := (.node gPool5p27_pool27Part0096
    gPool5p27_pool27Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0101 : BasePool := (.leaf ⟨((2205, -2640, -5580), (3744,
    5283, -1020), (4908, -2844, 3285)), 0, 4, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0102 : BasePool := (.leaf ⟨((4515, -4752, -36), (-4320,
    -4125, 2700), (-1980, -1836, -5973)), 0, 5, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0103 : BasePool := (.node gPool5p27_pool27Part0101
    gPool5p27_pool27Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0104 : BasePool := (.leaf ⟨((5205, 1260, -3780), (1260,
    5379, 3528), (3780, -3528, 4029)), 0, 6, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0105 : BasePool := (.leaf ⟨((-5445, -3624, 432), (-3240,
    5157, 2424), (-1680, 1800, -6075)), 0, 6, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0106 : BasePool := (.node gPool5p27_pool27Part0104
    gPool5p27_pool27Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0107 : BasePool := (.node gPool5p27_pool27Part0103
    gPool5p27_pool27Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0108 : BasePool := (.node gPool5p27_pool27Part0100
    gPool5p27_pool27Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0109 : BasePool := (.leaf ⟨((2665, 4030, 4430), (-2402,
    5161, -3250), (-5486, -302, 3575)), 2, 4,
    14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0110 : BasePool := (.leaf ⟨((1895, 338, -6266), (-6110,
    1591, -1762), (1430, 6350, 775)), 2, 5, 11,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0111 : BasePool := (.node gPool5p27_pool27Part0109
    gPool5p27_pool27Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0112 : BasePool := (.leaf ⟨((-3305, 5390, -1730), (-1918,
    -2951, -5530), (-5326, -2282, 3065)), 3,
    4, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0113 : BasePool := (.leaf ⟨((3767, 394, -5350), (-3194,
    5417, -1850), (4310, 3670, 3305)), 3, 4, 7,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0114 : BasePool := (.node gPool5p27_pool27Part0112
    gPool5p27_pool27Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0115 : BasePool := (.node gPool5p27_pool27Part0111
    gPool5p27_pool27Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0116 : BasePool := (.leaf ⟨((2759, 4138, -4270), (-2570,
    -3415, -4970), (-5362, 3766, 185)),
    3, 4, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0117 : BasePool := (.leaf ⟨((3065, -4934, 3038), (-3430,
    1225, 5450), (-4670, -4138, -2009)), 3, 5,
    2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0118 : BasePool := (.node gPool5p27_pool27Part0116
    gPool5p27_pool27Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0119 : BasePool := (.leaf ⟨((5735, 2638, 1766), (-530,
    4391,
    -4838), (-3130, 4090, 4055)), 3, 6,
    1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0120 : BasePool := (.leaf ⟨((5735, 2038, -2434), (3130,
    -2791, 5038), (530, -5570, -3415)), 3, 6, 15,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0121 : BasePool := (.node gPool5p27_pool27Part0119
    gPool5p27_pool27Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0122 : BasePool := (.node gPool5p27_pool27Part0118
    gPool5p27_pool27Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0123 : BasePool := (.node gPool5p27_pool27Part0115
    gPool5p27_pool27Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0124 : BasePool := (.node gPool5p27_pool27Part0108
    gPool5p27_pool27Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0125 : BasePool := (.node gPool5p27_pool27Part0093
    gPool5p27_pool27Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0126 : BasePool := (.node gPool5p27_pool27Part0062
    gPool5p27_pool27Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0127 : BasePool := (.leaf ⟨((-855, 3990, -5130), (6270,
    -855, -1710), (-1710, -5130, -3705)), 0, 0, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0128 : BasePool := (.leaf ⟨((-4715, -3220, 3220), (-4508,
    2645, -3956), (644, -5060, -4117)), 3, 3, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0129 : BasePool := (.node gPool5p27_pool27Part0127
    gPool5p27_pool27Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0130 : BasePool := (.leaf ⟨((-4635, 1680, -4320),
    (-1680, 5085, 3780), (4320, 3780, -3165)), 0, 0, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0131 : BasePool := (.leaf ⟨((695, -5990, 2570), (-3890,
    -2455, -4670), (5230, -1030, -3815)), 3, 0, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0132 : BasePool := (.node gPool5p27_pool27Part0130
    gPool5p27_pool27Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0133 : BasePool := (.node gPool5p27_pool27Part0129
    gPool5p27_pool27Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0134 : BasePool := (.leaf ⟨((-775, 6350,
    -1430), (6070, 1225, 2150), (2350, -1070, -6025)), 2, 0, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0135 : BasePool := (.leaf ⟨((695, 790, 6470),
    (-6110, 2345, 370), (-2270, -6070, 985)), 3, 0, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0136 : BasePool := (.node gPool5p27_pool27Part0134
    gPool5p27_pool27Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0137 : BasePool := (.leaf ⟨((5445, 3600, -600),
    (-1680, 3429, 5328), (3240, -4272, 3771)), 0, 6, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0138 : BasePool := (.leaf ⟨((-5689, -3130, 898), (202,
    1465, 6386), (-3250, 5570, -1175)), 2, 2, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0139 : BasePool := (.node gPool5p27_pool27Part0137
    gPool5p27_pool27Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0140 : BasePool := (.node gPool5p27_pool27Part0136
    gPool5p27_pool27Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0141 : BasePool := (.node gPool5p27_pool27Part0133
    gPool5p27_pool27Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0142 : BasePool := (.leaf ⟨((5447,
    -3646, 70), (3346, 5047, 2510), (-1450, -2050, 6055)), 2, 4, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0143 : BasePool := (.leaf ⟨((1703, -2854,
    5650), (-1654, 5447, 3250), (-6110, -2270, 695)), 2, 4, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0144 : BasePool := (.node gPool5p27_pool27Part0142
    gPool5p27_pool27Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0145 : BasePool := (.leaf ⟨((1063, 1666,
    -6250), (-6034, 2537, -350), (2330, 5810, 1945)), 2, 4, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0146 : BasePool := (.leaf ⟨((-5095, -2290, 3430),
    (-2878, 5879, -350), (-2954, -1778, -5575)), 2, 4, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0147 : BasePool := (.node gPool5p27_pool27Part0145
    gPool5p27_pool27Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0148 : BasePool := (.node gPool5p27_pool27Part0144
    gPool5p27_pool27Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0149 : BasePool := (.leaf ⟨((-985,
    6218, -1826), (6470, 1049, 82), (370, -1790, -6295)), 2, 5, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0150 : BasePool := (.leaf ⟨((-1513, -6230,
    -1366), (1190, -1655, 6230), (-6266, 1190, 1513)), 3, 3, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0151 : BasePool := (.node gPool5p27_pool27Part0149
    gPool5p27_pool27Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0152 : BasePool := (.leaf ⟨((5431, -58,
    3670), (-3050, 3575, 4570), (-2042, -5494, 2935)), 3, 4, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0153 : BasePool := (.leaf ⟨((5945, -1010, 2570),
    (-1202, -6439, 250), (2486, -698, -6025)), 3, 4, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0154 : BasePool := (.node gPool5p27_pool27Part0152
    gPool5p27_pool27Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0155 : BasePool := (.node gPool5p27_pool27Part0151
    gPool5p27_pool27Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0156 : BasePool := (.node gPool5p27_pool27Part0148
    gPool5p27_pool27Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0157 : BasePool := (.node gPool5p27_pool27Part0141
    gPool5p27_pool27Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0158 : BasePool := (.leaf ⟨((-2645, -460, -5980), (3220,
    5405, -1840), (5060, -3680, -1955)), 4, 0, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0159 : BasePool := (.leaf ⟨((4117, -5060, 644), (-3956,
    -2645, 4508), (-3220, -3220, -4715)), 2, 3, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0160 : BasePool := (.node gPool5p27_pool27Part0158
    gPool5p27_pool27Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0161 : BasePool := (.leaf ⟨((3197, 460, 5704), (3404,
    -5405,
    -1472), (4600, 3680, -2875)), 4, 3, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0162 : BasePool := (.leaf ⟨((-4117, -644, 5060), (-3220,
    -4715, -3220), (3956, -4508, 2645)), 3, 4, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0163 : BasePool := (.node gPool5p27_pool27Part0161
    gPool5p27_pool27Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0164 : BasePool := (.node gPool5p27_pool27Part0160
    gPool5p27_pool27Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0165 : BasePool := (.leaf ⟨((3197, 4600, 3404), (-5704,
    2875, 1472), (-460, -3680, 5405)), 3, 3, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0166 : BasePool := (.leaf ⟨((-1975, -6250, 70), (1570,
    -425,
    6350), (-6050, 1930, 1625)), 2, 0, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0167 : BasePool := (.node gPool5p27_pool27Part0165
    gPool5p27_pool27Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0168 : BasePool := (.leaf ⟨((1735, -6230, 1070), (-4030,
    -1945, -4790), (4870, 610, -4345)), 2, 0, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0169 : BasePool := (.leaf ⟨((1945, 5810, -2330), (5210,
    -2855, -2770), (-3470, -1030, -5465)), 3, 0, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0170 : BasePool := (.node gPool5p27_pool27Part0168
    gPool5p27_pool27Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0171 : BasePool := (.node gPool5p27_pool27Part0167
    gPool5p27_pool27Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0172 : BasePool := (.node gPool5p27_pool27Part0164
    gPool5p27_pool27Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0173 : BasePool := (.leaf ⟨((-2115, -4920, 3780), (-1944,
    -3267, -5340), (5892, -2844, -405)), 0,
    1, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0174 : BasePool := (.leaf ⟨((1735, 6230, -1070), (4030,
    -1945, -4790), (-4870, 610, -4345)), 3, 0, 6,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0175 : BasePool := (.node gPool5p27_pool27Part0173
    gPool5p27_pool27Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0176 : BasePool := (.leaf ⟨((-1895, 5090, -3670), (-2890,
    2695, 5230), (5570, 3130, 1465)), 4, 0, 15,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0177 : BasePool := (.leaf ⟨((189, 5352, -3780), (-6552,
    189,
    -60), (60, 3780, 5355)), 0, 1, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0178 : BasePool := (.node gPool5p27_pool27Part0176
    gPool5p27_pool27Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0179 : BasePool := (.node gPool5p27_pool27Part0175
    gPool5p27_pool27Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0180 : BasePool := (.leaf ⟨((-2205, -2640, 5580), (3744,
    -5283, -1020), (4908, 2844, 3285)), 0, 1, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0181 : BasePool := (.leaf ⟨((1251, -6432, -180), (432,
    -99,
    6540), (-6420, -1260, 405)), 0, 1, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0182 : BasePool := (.node gPool5p27_pool27Part0180
    gPool5p27_pool27Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0183 : BasePool := (.leaf ⟨((2493, -4860, 3624), (-5124,
    405, 4068), (-3240, -4380, -3645)), 0, 2, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0184 : BasePool := (.leaf ⟨((-2115, 4920, -3780), (1944,
    -3267, -5340), (-5892, -2844, -405)), 0, 4, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0185 : BasePool := (.node gPool5p27_pool27Part0183
    gPool5p27_pool27Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0186 : BasePool := (.node gPool5p27_pool27Part0182
    gPool5p27_pool27Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0187 : BasePool := (.node gPool5p27_pool27Part0179
    gPool5p27_pool27Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0188 : BasePool := (.node gPool5p27_pool27Part0172
    gPool5p27_pool27Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0189 : BasePool := (.node gPool5p27_pool27Part0157
    gPool5p27_pool27Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0190 : BasePool := (.leaf ⟨((3645, 2340, 4920), (5220,
    195,
    -3960), (-1560, 6120,
    -1755)), 0, 0, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0191 : BasePool := (.leaf ⟨((-5085, -3780, -1680), (3780,
    -3165, -4320), (1680, -4320,
    4635)), 0, 0, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0192 : BasePool := (.node gPool5p27_pool27Part0190
    gPool5p27_pool27Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0193 : BasePool := (.leaf ⟨((55, 250, -6550), (2750,
    5945,
    250), (5950, -2750,
    -55)), 2, 0, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0194 : BasePool := (.leaf ⟨((2695, -5950, 550), (5450,
    2695,
    2450), (-2450, -550, 6055)),
    3, 0, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0195 : BasePool := (.node gPool5p27_pool27Part0193
    gPool5p27_pool27Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0196 : BasePool := (.node gPool5p27_pool27Part0192
    gPool5p27_pool27Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0197 : BasePool := (.leaf ⟨((905, 1030, 6410), (-4030,
    -4985, 1370), (5090, -4130,
    -55)), 3, 0, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0198 : BasePool := (.leaf ⟨((55, 1370, 6410), (-4130,
    4985,
    -1030), (-5090, -4030, 905)), 4,
    0, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0199 : BasePool := (.node gPool5p27_pool27Part0197
    gPool5p27_pool27Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0200 : BasePool := (.leaf ⟨((1015, -3370, -5530), (770,
    -5495, 3490), (-6430, -1190, -455)),
    4, 0, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0201 : BasePool := (.leaf ⟨((-775, 2350, 6070), (-1430,
    -6025, 2150), (6350, -1070, 1225)), 4, 0,
    18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0202 : BasePool := (.node gPool5p27_pool27Part0200
    gPool5p27_pool27Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0203 : BasePool := (.node gPool5p27_pool27Part0199
    gPool5p27_pool27Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0204 : BasePool := (.node gPool5p27_pool27Part0196
    gPool5p27_pool27Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0205 : BasePool := (.leaf ⟨((1707, 3780, -5076), (-5724,
    3165, 432), (2700, 4320,
    4125)), 0, 3, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0206 : BasePool := (.leaf ⟨((-1125, 4320, -4800), (1248,
    -4635, -4464), (-6336, -1680,
    -27)), 0, 3, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0207 : BasePool := (.node gPool5p27_pool27Part0205
    gPool5p27_pool27Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0208 : BasePool := (.leaf ⟨((-1707, 5076, -3780), (-2700,
    -4125, -4320), (-5724, 432,
    3165)), 0, 4, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0209 : BasePool := (.leaf ⟨((4779, -972, 4380), (-3828,
    -4221, 3240), (2340, -4920, -3645)),
    0, 4, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0210 : BasePool := (.node gPool5p27_pool27Part0208
    gPool5p27_pool27Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0211 : BasePool := (.node gPool5p27_pool27Part0207
    gPool5p27_pool27Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0212 : BasePool := (.leaf ⟨((-453, -3096, 5760), (6120,
    -2235, -720), (2304, 5328,
    3045)), 0, 4, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0213 : BasePool := (.leaf ⟨((3747, 2304, 4860), (3600,
    -5475, -180), (3996, 2772, -4395)),
    0, 4, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0214 : BasePool := (.node gPool5p27_pool27Part0212
    gPool5p27_pool27Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0215 : BasePool := (.leaf ⟨((-1323, -1236, -6300), (5940,
    2205, -1680), (2436, -6048,
    675)), 0, 4, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0216 : BasePool := (.leaf ⟨((-195, -5220, 3960), (6300,
    939,
    1548), (-1800, 3852, 4989)), 0,
    6, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0217 : BasePool := (.node gPool5p27_pool27Part0215
    gPool5p27_pool27Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0218 : BasePool := (.node gPool5p27_pool27Part0214
    gPool5p27_pool27Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0219 : BasePool := (.node gPool5p27_pool27Part0211
    gPool5p27_pool27Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0220 : BasePool := (.node gPool5p27_pool27Part0204
    gPool5p27_pool27Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0221 : BasePool := (.leaf ⟨((3285, 4908, -2844), (5580,
    -2205, 2640),
    (1020, -3744, -5283)), 0, 6, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0222 : BasePool := (.leaf ⟨((775, 2350, -6070), (4222,
    4471,
    2270), (4954,
    -4178, -985)), 2, 1, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0223 : BasePool := (.node gPool5p27_pool27Part0221
    gPool5p27_pool27Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0224 : BasePool := (.leaf ⟨((-2455, 4670, -3890), (-4174,
    -4345, -2582),
    (-4418, 1510, 4601)), 2, 2, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0225 : BasePool := (.leaf ⟨((-1975, -70, 6250), (-4886,
    4105, -1498), (-3898,
    -5110, -1289)), 2, 2, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0226 : BasePool := (.node gPool5p27_pool27Part0224
    gPool5p27_pool27Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0227 : BasePool := (.node gPool5p27_pool27Part0223
    gPool5p27_pool27Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0228 : BasePool := (.leaf ⟨((-503, 1030, -6454), (5830,
    -2855,
    -910), (-2954, -5810, -697)), 2, 2, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0229 : BasePool := (.leaf ⟨((-3353, 5254, 2030), (-5146,
    -1897,
    -3590), (-2290, -3430, 5095)), 2, 4, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0230 : BasePool := (.node gPool5p27_pool27Part0228
    gPool5p27_pool27Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0231 : BasePool := (.leaf ⟨((4249, -4382, 2390), (4990,
    3655, -2170), (118, 3226, 5705)), 2, 4, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0232 : BasePool := (.leaf ⟨((-455, -6110, 2330), (658,
    2281,
    6110), (-6506, 658, 455)), 2, 4, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0233 : BasePool := (.node gPool5p27_pool27Part0231
    gPool5p27_pool27Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0234 : BasePool := (.node gPool5p27_pool27Part0230
    gPool5p27_pool27Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0235 : BasePool := (.node gPool5p27_pool27Part0227
    gPool5p27_pool27Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0236 : BasePool := (.leaf ⟨((2105, 3338,
    -5234), (-5990, -359, -2638), (-1630, 5630, 2935)), 2, 6, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0237 : BasePool := (.leaf ⟨((1703, 2854,
    -5650), (1654, 5447, 3250), (6110, -2270, 695)), 3, 1, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0238 : BasePool := (.node gPool5p27_pool27Part0236
    gPool5p27_pool27Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0239 : BasePool := (.leaf ⟨((-937, -2966,
    -5770), (3866, -4937, 1910), (-5210, -3130, 2455)), 3, 1, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0240 : BasePool := (.leaf ⟨((1063, -6466,
    -170), (-866, -313, 6490), (-6410, -1030, -905)), 3, 1, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0241 : BasePool := (.node gPool5p27_pool27Part0239
    gPool5p27_pool27Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0242 : BasePool := (.node gPool5p27_pool27Part0238
    gPool5p27_pool27Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0243 : BasePool := (.leaf ⟨((2519, 142, 6050), (-3470,
    -5335, 1570), (4958, -3806, -1975)), 3, 1, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0244 : BasePool := (.leaf ⟨((-3271, -5678, 170), (-4930,
    2935, 3170), (-2822, 1454, -5735)), 3, 1, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0245 : BasePool := (.node gPool5p27_pool27Part0243
    gPool5p27_pool27Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0246 : BasePool := (.leaf ⟨((-887, -6466, 610), (-6466,
    937,
    530), (-610, -530, -6505)), 3, 1, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0247 : BasePool := (.leaf ⟨((-2345, -6070, 790), (4666,
    -1225, 4438), (-3962, 2150, 4759)), 3, 2, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0248 : BasePool := (.node gPool5p27_pool27Part0246
    gPool5p27_pool27Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0249 : BasePool := (.node gPool5p27_pool27Part0245
    gPool5p27_pool27Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0250 : BasePool := (.node gPool5p27_pool27Part0242
    gPool5p27_pool27Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0251 : BasePool := (.node gPool5p27_pool27Part0235
    gPool5p27_pool27Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0252 : BasePool := (.node gPool5p27_pool27Part0220
    gPool5p27_pool27Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0253 : BasePool := (.node gPool5p27_pool27Part0189
    gPool5p27_pool27Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0254 : BasePool := (.node gPool5p27_pool27Part0126
    gPool5p27_pool27Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0255 : BasePool := (.leaf ⟨((-2743, -2450, 5426), (1630,
    -6055, -1910),
    (5726, 550, 3143)), 3, 2, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0256 : BasePool := (.leaf ⟨((-1975, 70, -6250), (4886,
    4105,
    -1498), (3898,
    -5110, -1289)), 3, 3, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0257 : BasePool := (.node gPool5p27_pool27Part0255
    gPool5p27_pool27Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0258 : BasePool := (.leaf ⟨((-4535, 770, -4670), (-2974,
    -5495, 1982),
    (-3682, 3490, 4151)), 3, 3, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0259 : BasePool := (.leaf ⟨((1895, 2890, 5570), (118,
    5801,
    -3050), (-6274,
    982, 1625)), 3, 4, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0260 : BasePool := (.node gPool5p27_pool27Part0258
    gPool5p27_pool27Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0261 : BasePool := (.node gPool5p27_pool27Part0257
    gPool5p27_pool27Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0262 : BasePool := (.leaf ⟨((-985, -6362, -1234), (4730,
    -1559, 4262),
    (-4430, -250, 4825)), 3, 6, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0263 : BasePool := (.leaf ⟨((-3305, 3110, -4730), (1850,
    -4583, -4306),
    (-5350, -3506, 1433)), 3, 6, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0264 : BasePool := (.node gPool5p27_pool27Part0262
    gPool5p27_pool27Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0265 : BasePool := (.leaf ⟨((919, -58, -6490), (790,
    -6505,
    170),
    (-6442, -806, -905)), 4, 1, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0266 : BasePool := (.leaf ⟨((-985, 2830, 5830), (6382,
    -601,
    1370), (1126,
    5882, -2665)), 4, 4, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0267 : BasePool := (.node gPool5p27_pool27Part0265
    gPool5p27_pool27Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0268 : BasePool := (.node gPool5p27_pool27Part0264
    gPool5p27_pool27Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0269 : BasePool := (.node gPool5p27_pool27Part0261
    gPool5p27_pool27Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0270 : BasePool := (.leaf ⟨((4345, 1070, 4790), (3410,
    3943,
    -3974), (-3530, 5126, 2057)), 4, 6, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0271 : BasePool := (.leaf ⟨((-3095, -310, -5770), (-4870,
    -3383,
    2794), (-3110, 5606, 1367)), 4, 6, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0272 : BasePool := (.node gPool5p27_pool27Part0270
    gPool5p27_pool27Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0273 : BasePool := (.leaf ⟨((345, 2070, -6210), (-6210,
    -1863, -966), (-2070, 5934, 1863)), 0, 6, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0274 : BasePool := (.leaf ⟨((-4163, -2116, 4600), (5060,
    -1955,
    3680), (184, 5888, 2875)), 3, 4, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0275 : BasePool := (.node gPool5p27_pool27Part0273
    gPool5p27_pool27Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0276 : BasePool := (.node gPool5p27_pool27Part0272
    gPool5p27_pool27Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0277 : BasePool := (.leaf ⟨((5795, 2660, -1520), (-2812,
    5909, -380), (1216, 988, 6365)), 2, 1, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0278 : BasePool := (.leaf ⟨((1945, -2330, 5810), (-3470,
    -5465,
    -1030), (5210, -2770, -2855)), 2, 0, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0279 : BasePool := (.node gPool5p27_pool27Part0277
    gPool5p27_pool27Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0280 : BasePool := (.leaf ⟨((-4055, -1490, -4930), (4090,
    -4745, -1930), (-3130, -4270, 3865)), 2, 0, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0281 : BasePool := (.leaf ⟨((-295, -1010, -6470), (490,
    6455,
    -1030), (6530, -530, -215)), 4, 0, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0282 : BasePool := (.node gPool5p27_pool27Part0280
    gPool5p27_pool27Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0283 : BasePool := (.node gPool5p27_pool27Part0279
    gPool5p27_pool27Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0284 : BasePool := (.node gPool5p27_pool27Part0276
    gPool5p27_pool27Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0285 : BasePool := (.node gPool5p27_pool27Part0269
    gPool5p27_pool27Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0286 : BasePool := (.leaf ⟨((-5605,
    -3344, -608), (1520, -3515, 5320), (-3040, 4408, 3781)), 4, 6, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0287 : BasePool := (.leaf ⟨((-2455, -3470,
    -4990), (-3130, 5335, -2170), (5210, 1570, -3655)), 3, 0, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0288 : BasePool := (.node gPool5p27_pool27Part0286
    gPool5p27_pool27Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0289 : BasePool := (.leaf ⟨((6055,
    -550, 2450), (-2450, -2695, 5450), (550, -5950, -2695)), 4, 0, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0290 : BasePool := (.leaf ⟨((6147, -2004,
    1080), (-1260, -405, 6420), (-1896, -6228, -765)), 0, 1, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0291 : BasePool := (.node gPool5p27_pool27Part0289
    gPool5p27_pool27Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0292 : BasePool := (.node gPool5p27_pool27Part0288
    gPool5p27_pool27Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0293 : BasePool := (.leaf ⟨((4515, -3780, 2880), (-4644,
    -2667, 3780), (-1008, -4644, -4515)), 0, 1, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0294 : BasePool := (.leaf ⟨((-405, -3780, 5340), (-5892,
    -2115, -1944), (2844, -4920, -3267)), 0, 3, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0295 : BasePool := (.node gPool5p27_pool27Part0293
    gPool5p27_pool27Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0296 : BasePool := (.leaf ⟨((1895, -2890, -5570), (-118,
    5801, -3050), (6274, 982, 1625)), 2, 1, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0297 : BasePool := (.leaf ⟨((55, -3110, -5770), (250,
    5767,
    -3106), (6550, -194, 167)), 2, 6, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0298 : BasePool := (.node gPool5p27_pool27Part0296
    gPool5p27_pool27Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0299 : BasePool := (.node gPool5p27_pool27Part0295
    gPool5p27_pool27Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0300 : BasePool := (.node gPool5p27_pool27Part0292
    gPool5p27_pool27Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0301 : BasePool := (.leaf ⟨((6265, -1214, -1498), (-1630,
    -6055, -1910), (-1030, 2198, -6089)), 2, 6, 15,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0302 : BasePool := (.leaf ⟨((2633, 394, 5990), (-4394,
    4583,
    1630), (-4090, -4670, 2105)), 3, 1, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0303 : BasePool := (.node gPool5p27_pool27Part0301
    gPool5p27_pool27Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0304 : BasePool := (.leaf ⟨((-1769, 5858, 2350), (-3170,
    -2935, 4930), (5458, 194, 3625)), 3, 1, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0305 : BasePool := (.leaf ⟨((3575, -3050, -4570), (5258,
    3481, 1790), (1594, -4642, 4345)), 3, 4, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0306 : BasePool := (.node gPool5p27_pool27Part0304
    gPool5p27_pool27Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0307 : BasePool := (.node gPool5p27_pool27Part0303
    gPool5p27_pool27Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0308 : BasePool := (.leaf ⟨((3065, 3430, 4670), (4298,
    -4889, 770), (3886, 2702, -4535)), 3, 4, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0309 : BasePool := (.leaf ⟨((-359, 3338, 5630), (5990,
    -2105, 1630), (2638, 5234, -2935)), 4, 1, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0310 : BasePool := (.node gPool5p27_pool27Part0308
    gPool5p27_pool27Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0311 : BasePool := (.leaf ⟨((5431, -58, -3670), (-3050,
    3575, -4570), (2042, 5494, 2935)), 4, 4, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0312 : BasePool := (.leaf ⟨((3051, -2268, 5340), (-2532,
    -5949, -1080), (5220, -1560, -3645)), 0, 4, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0313 : BasePool := (.node gPool5p27_pool27Part0311
    gPool5p27_pool27Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0314 : BasePool := (.node gPool5p27_pool27Part0310
    gPool5p27_pool27Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0315 : BasePool := (.node gPool5p27_pool27Part0307
    gPool5p27_pool27Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0316 : BasePool := (.node gPool5p27_pool27Part0300
    gPool5p27_pool27Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0317 : BasePool := (.node gPool5p27_pool27Part0285
    gPool5p27_pool27Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0318 : BasePool := (.leaf ⟨((-1219, -92, -6440), (-4508,
    -4669, 920), (-4600,
    4600, 805)), 4, 1, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0319 : BasePool := (.leaf ⟨((4375, 4150, 2570), (4430,
    -4825, 250), (2050, 1570,
    -6025)), 2, 0, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0320 : BasePool := (.node gPool5p27_pool27Part0318
    gPool5p27_pool27Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0321 : BasePool := (.leaf ⟨((-3285, 2220, 5220), (1020,
    6165, -1980), (-5580, -180,
    -3435)), 0, 0, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0322 : BasePool := (.leaf ⟨((-5405, 1472, 3404), (-3680,
    -2875, -4600), (460, -5704,
    3197)), 4, 6, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0323 : BasePool := (.node gPool5p27_pool27Part0321
    gPool5p27_pool27Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0324 : BasePool := (.node gPool5p27_pool27Part0320
    gPool5p27_pool27Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0325 : BasePool := (.leaf ⟨((2455, 5990, -1030), (3890,
    -695, 5230), (4670,
    -2570, -3815)), 4, 0, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0326 : BasePool := (.leaf ⟨((5095, 3890, 1370), (3590,
    -5255, 1570), (2030, -470,
    -6215)), 4, 0, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0327 : BasePool := (.node gPool5p27_pool27Part0325
    gPool5p27_pool27Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0328 : BasePool := (.leaf ⟨((-1707, -5076, 3780), (2700,
    -4125, -4320), (5724,
    432, 3165)), 0, 1, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0329 : BasePool := (.leaf ⟨((3645, 5220, 1560), (2532,
    -3285, 5076), (4824, -2220,
    -3843)), 0, 2, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0330 : BasePool := (.node gPool5p27_pool27Part0328
    gPool5p27_pool27Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0331 : BasePool := (.node gPool5p27_pool27Part0327
    gPool5p27_pool27Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0332 : BasePool := (.node gPool5p27_pool27Part0324
    gPool5p27_pool27Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0333 : BasePool := (.leaf ⟨((-5623, -2414, -2350), (3214,
    -2473,
    -5150), (1010, -5570, 3305)), 3, 1, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0334 : BasePool := (.leaf ⟨((-3481, -5042, -2330),
    (-5410,
    2455,
    2770), (-1258, 3394, -5465)), 4, 4, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0335 : BasePool := (.node gPool5p27_pool27Part0333
    gPool5p27_pool27Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0336 : BasePool := (.leaf ⟨((-5175, -2070, 3450), (-3726,
    345, -5382), (1518, -6210, -1449)), 0, 3, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0337 : BasePool := (.leaf ⟨((315, -2976, -5832), (-4320,
    4293,
    -2424), (4920, 3960, -1755)), 0, 6, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0338 : BasePool := (.node gPool5p27_pool27Part0336
    gPool5p27_pool27Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0339 : BasePool := (.node gPool5p27_pool27Part0335
    gPool5p27_pool27Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0340 : BasePool := (.leaf ⟨((6055, 2290, -1030),
    (1910, -2455, 5770), (1630, -5630, -2935)), 2, 0, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0341 : BasePool := (.leaf ⟨((-4055, -4930, -1490),
    (-3130, 3865, -4270), (4090, -1930, -4745)), 3, 0, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0342 : BasePool := (.node gPool5p27_pool27Part0340
    gPool5p27_pool27Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0343 : BasePool := (.leaf ⟨((-2665, 4030,
    4430), (-5830, -2855, -910), (1370, -4310, 4745)), 3, 0, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0344 : BasePool := (.leaf ⟨((-1323, 1236,
    6300), (-5940, 2205, -1680), (-2436, -6048, 675)), 0, 1, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0345 : BasePool := (.node gPool5p27_pool27Part0343
    gPool5p27_pool27Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0346 : BasePool := (.node gPool5p27_pool27Part0342
    gPool5p27_pool27Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0347 : BasePool := (.node gPool5p27_pool27Part0339
    gPool5p27_pool27Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0348 : BasePool := (.node gPool5p27_pool27Part0332
    gPool5p27_pool27Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0349 : BasePool := (.leaf ⟨((-4873, -1414, 4150), (-4214,
    3223, -3850), (-1210, -5530, -3305)), 2, 1, 10,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0350 : BasePool := (.leaf ⟨((5945, 1010, -2570), (1202,
    -6439, 250), (-2486, -698, -6025)), 2, 1, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0351 : BasePool := (.node gPool5p27_pool27Part0349
    gPool5p27_pool27Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0352 : BasePool := (.leaf ⟨((-1559, 4262, 4730), (250,
    -4825, 4430), (6362, 1234, 985)), 4, 4, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0353 : BasePool := (.leaf ⟨((-4617, 2394, 3990), (-3990,
    855, -5130), (-2394, -6042, 855)), 0, 1, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0354 : BasePool := (.node gPool5p27_pool27Part0352
    gPool5p27_pool27Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0355 : BasePool := (.node gPool5p27_pool27Part0351
    gPool5p27_pool27Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0356 : BasePool := (.leaf ⟨((3705, -4446, 3078), (1710,
    4503, 4446), (-5130, -1710, 3705)), 0, 6, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0357 : BasePool := (.leaf ⟨((-1755, -4920, -3960), (1560,
    3645, -5220), (6120, -2340, 195)), 0, 0, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0358 : BasePool := (.node gPool5p27_pool27Part0356
    gPool5p27_pool27Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0359 : BasePool := (.leaf ⟨((253, -6440, -1196), (-5704,
    -805, 3128), (-3220, 920, -5635)), 1, 2, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0360 : BasePool := (.leaf ⟨((4117, -3956, 3220), (5060,
    2645, -3220), (644, 4508, 4715)), 1, 4, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0361 : BasePool := (.node gPool5p27_pool27Part0359
    gPool5p27_pool27Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0362 : BasePool := (.node gPool5p27_pool27Part0358
    gPool5p27_pool27Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0363 : BasePool := (.node gPool5p27_pool27Part0355
    gPool5p27_pool27Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0364 : BasePool := (.leaf ⟨((5957, -2024, -1840), (-920,
    -5635, 3220), (-2576, -2668, -5405)), 3,
    1, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0365 : BasePool := (.leaf ⟨((-5221, 1472, 3680), (1472,
    6371, -460), (-3680, 460, -5405)), 1, 1, 13,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0366 : BasePool := (.node gPool5p27_pool27Part0364
    gPool5p27_pool27Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0367 : BasePool := (.leaf ⟨((-1219, 5980, -2392), (5980,
    1955, 1840), (2392, -1840, -5819)), 3, 2,
    14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0368 : BasePool := (.leaf ⟨((-1955, 3680, 5060), (5888,
    2875, 184), (-2116, 4600, -4163)), 4, 2, 11,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0369 : BasePool := (.node gPool5p27_pool27Part0367
    gPool5p27_pool27Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0370 : BasePool := (.node gPool5p27_pool27Part0366
    gPool5p27_pool27Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0371 : BasePool := (.leaf ⟨((-1045, 4940, -4180), (3572,
    3971, 3800), (5396, -1672, -3325)),
    1, 1, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0372 : BasePool := (.leaf ⟨((-5605, 1520, 3040), (-1520,
    4123, -4864), (-3040, -4864, -3173)), 2,
    6, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0373 : BasePool := (.node gPool5p27_pool27Part0371
    gPool5p27_pool27Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0374 : BasePool := (.leaf ⟨((-5795, 380, 3040), (2204,
    5035,
    3572), (-2128, 4180, -4579)), 3,
    2, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0375 : BasePool := (.leaf ⟨((2603, -2660, -5396), (380,
    -5795, 3040), (-6004, -1520, -2147)), 4, 2, 0,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0376 : BasePool := (.node gPool5p27_pool27Part0374
    gPool5p27_pool27Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0377 : BasePool := (.node gPool5p27_pool27Part0373
    gPool5p27_pool27Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0378 : BasePool := (.node gPool5p27_pool27Part0370
    gPool5p27_pool27Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0379 : BasePool := (.node gPool5p27_pool27Part0363
    gPool5p27_pool27Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0380 : BasePool := (.node gPool5p27_pool27Part0348
    gPool5p27_pool27Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0381 : BasePool := (.node gPool5p27_pool27Part0317
    gPool5p27_pool27Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0382 : BasePool := (.leaf ⟨((-3045, 5760, -720), (-2880,
    -2205, -5460), (-5040, -2220, 3555)), 0, 0, 20, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0383 : BasePool := (.leaf ⟨((-2261, 5548, -2660), (1900,
    3325, 5320), (5852, 1064, -2755)), 1, 4, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0384 : BasePool := (.node gPool5p27_pool27Part0382
    gPool5p27_pool27Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0385 : BasePool := (.leaf ⟨((-2115, -5880, -1980),
    (4920, -315, -4320), (3780, -2880, 4515)), 0, 0, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0386 : BasePool := (.leaf ⟨((3555, 5040, 2220), (-720,
    3045, -5760), (-5460, 2880, 2205)), 0, 0, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0387 : BasePool := (.node gPool5p27_pool27Part0385
    gPool5p27_pool27Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0388 : BasePool := (.node gPool5p27_pool27Part0384
    gPool5p27_pool27Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0389 : BasePool := (.leaf ⟨((1655, 6230,
    -1190), (4270, -185, 4970), (4690, -2030, -4105)), 2, 0, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0390 : BasePool := (.leaf ⟨((-3095, -5410,
    -2030), (-310, 2455, -6070), (5770, -2770, -1415)), 3, 0, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0391 : BasePool := (.node gPool5p27_pool27Part0389
    gPool5p27_pool27Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0392 : BasePool := (.leaf ⟨((-5495,
    3410, -1070), (-2710, -5255, -2830), (-2330, -1930, 5815)), 3, 0, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0393 : BasePool := (.leaf ⟨((1415,
    2770, 5770), (-6070, 2455, 310), (-2030, -5410, 3095)), 4, 0, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0394 : BasePool := (.node gPool5p27_pool27Part0392
    gPool5p27_pool27Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0395 : BasePool := (.node gPool5p27_pool27Part0391
    gPool5p27_pool27Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0396 : BasePool := (.node gPool5p27_pool27Part0388
    gPool5p27_pool27Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0397 : BasePool := (.leaf ⟨((-4055, -5150, 50), (-4150,
    3305, 3850), (-3050, 2350, -5305)), 2, 0, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0398 : BasePool := (.leaf ⟨((-695, 5650, -3250), (-1850,
    -3305, -5350), (-6250, 350, 1945)), 2, 0, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0399 : BasePool := (.node gPool5p27_pool27Part0397
    gPool5p27_pool27Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0400 : BasePool := (.leaf ⟨((1465, 3130, 5570), (5230,
    2695,
    -2890), (-3670, 5090, -1895)), 2, 0, 20, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0401 : BasePool := (.leaf ⟨((5705, -3170, -610), (-3130,
    -5735, 530), (-790, -170, -6505)), 3, 0, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0402 : BasePool := (.node gPool5p27_pool27Part0400
    gPool5p27_pool27Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0403 : BasePool := (.node gPool5p27_pool27Part0399
    gPool5p27_pool27Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0404 : BasePool := (.leaf ⟨((5545, -3190, 1430), (3410,
    4345, -3530), (770, 3730, 5335)), 4, 0, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0405 : BasePool := (.leaf ⟨((695, 6470, -790), (-2270,
    985,
    6070), (6110, -370, 2345)), 1, 0, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0406 : BasePool := (.node gPool5p27_pool27Part0404
    gPool5p27_pool27Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0407 : BasePool := (.leaf ⟨((295, -6470, -1010), (6530,
    215,
    530), (-490, -1030, 6455)), 1, 0, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0408 : BasePool := (.leaf ⟨((1415, -2770, -5770), (6070,
    2455, 310), (2030, -5410, 3095)), 1, 0, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0409 : BasePool := (.node gPool5p27_pool27Part0407
    gPool5p27_pool27Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0410 : BasePool := (.node gPool5p27_pool27Part0406
    gPool5p27_pool27Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0411 : BasePool := (.node gPool5p27_pool27Part0403
    gPool5p27_pool27Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0412 : BasePool := (.node gPool5p27_pool27Part0396
    gPool5p27_pool27Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0413 : BasePool := (.leaf ⟨((2695, 2890, 5230), (-5090,
    -1895, 3670), (3130, -5570, 1465)),
    1, 0, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0414 : BasePool := (.leaf ⟨((4105, -4130, 3010), (-70,
    3815,
    5330), (-5110, -3370, 2345)), 1, 0,
    17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0415 : BasePool := (.node gPool5p27_pool27Part0413
    gPool5p27_pool27Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0416 : BasePool := (.leaf ⟨((6055, -2390, -770), (2510,
    5705, 2030), (-70, -2170, 6185)), 1, 0,
    17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0417 : BasePool := (.leaf ⟨((-775, -2350, -6070), (1430,
    -6025, 2150), (-6350, -1070, 1225)), 1, 0, 19,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0418 : BasePool := (.node gPool5p27_pool27Part0416
    gPool5p27_pool27Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0419 : BasePool := (.node gPool5p27_pool27Part0415
    gPool5p27_pool27Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0420 : BasePool := (.leaf ⟨((-3655, 4730, 2690), (-1870,
    -4135, 4730), (5110, 1870, 3655)),
    1, 0, 19, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0421 : BasePool := (.leaf ⟨((-5495, 3490, -770), (-1190,
    -455, 6430), (3370, 5530, 1015)), 1, 0,
    19, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0422 : BasePool := (.node gPool5p27_pool27Part0420
    gPool5p27_pool27Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0423 : BasePool := (.leaf ⟨((2695, 5950, -550), (-5450,
    2695, 2450), (2450, -550, 6055)), 2, 0,
    8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0424 : BasePool := (.leaf ⟨((-5575, 3430, 350), (350,
    1225,
    -6430), (-3430, -5450, -1225)), 3, 0, 4,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0425 : BasePool := (.node gPool5p27_pool27Part0423
    gPool5p27_pool27Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0426 : BasePool := (.node gPool5p27_pool27Part0422
    gPool5p27_pool27Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0427 : BasePool := (.node gPool5p27_pool27Part0419
    gPool5p27_pool27Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0428 : BasePool := (.leaf ⟨((695, 6250, -1850), (3250,
    -1945, -5350), (-5650, -350,
    -3305)), 4, 0, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0429 : BasePool := (.leaf ⟨((-405, 6420, 1260), (-6228,
    -765, 1896), (2004, -1080, 6147)),
    0, 2, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0430 : BasePool := (.node gPool5p27_pool27Part0428
    gPool5p27_pool27Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0431 : BasePool := (.leaf ⟨((3747, -4320, -3204), (-1296,
    -4515, 4572), (-5220, -1980,
    -3435)), 0, 2, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0432 : BasePool := (.leaf ⟨((5691, -288, -3240), (288,
    -6459, 1080), (-3240, -1080,
    -5595)), 0, 4, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0433 : BasePool := (.node gPool5p27_pool27Part0431
    gPool5p27_pool27Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0434 : BasePool := (.node gPool5p27_pool27Part0430
    gPool5p27_pool27Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0435 : BasePool := (.leaf ⟨((3165, 5724, -432), (3780,
    -1707, 5076), (4320,
    -2700, -4125)), 0, 6, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0436 : BasePool := (.leaf ⟨((2935, 4930, -3170), (-4570,
    -295, -4690), (-3670,
    4310, 3305)), 1, 0, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0437 : BasePool := (.node gPool5p27_pool27Part0435
    gPool5p27_pool27Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0438 : BasePool := (.leaf ⟨((4345, 4870, 610), (1070,
    -1735,
    6230), (4790,
    -4030, -1945)), 1, 0, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0439 : BasePool := (.leaf ⟨((-3095, 4870, -3110), (-4430,
    -4265, -2270), (-3710,
    1030, 5305)), 1, 0, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0440 : BasePool := (.node gPool5p27_pool27Part0438
    gPool5p27_pool27Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0441 : BasePool := (.node gPool5p27_pool27Part0437
    gPool5p27_pool27Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0442 : BasePool := (.node gPool5p27_pool27Part0434
    gPool5p27_pool27Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0443 : BasePool := (.node gPool5p27_pool27Part0427
    gPool5p27_pool27Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0444 : BasePool := (.node gPool5p27_pool27Part0412
    gPool5p27_pool27Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0445 : BasePool := (.leaf ⟨((5095, -3890,
    -1370), (-3590, -5255, 1570), (-2030, -470, -6215)), 1, 0, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0446 : BasePool := (.leaf ⟨((-3095, -310,
    5770), (5410, -2455, 2770), (2030, 6070, 1415)), 3, 0, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0447 : BasePool := (.node gPool5p27_pool27Part0445
    gPool5p27_pool27Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0448 : BasePool := (.leaf ⟨((4345, -4570,
    -1790), (-4670, -4585, 370), (-1510, 1030, -6295)), 3, 0, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0449 : BasePool := (.leaf ⟨((-55, 5770, -3110),
    (-3730, -2585, -4730), (-5390, 1730, 3305)), 4, 0, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0450 : BasePool := (.node gPool5p27_pool27Part0448
    gPool5p27_pool27Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0451 : BasePool := (.node gPool5p27_pool27Part0447
    gPool5p27_pool27Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0452 : BasePool := (.leaf ⟨((1317,
    -1944, -6120), (3240, 5595, -1080), (5544, -2808, 2085)), 0, 1, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0453 : BasePool := (.leaf ⟨((-3435, -1980,
    -5220), (4356, 2883, -3960), (3492, -5544, -195)), 0, 1, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0454 : BasePool := (.node gPool5p27_pool27Part0452
    gPool5p27_pool27Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0455 : BasePool := (.leaf ⟨((3435, 5580,
    -180), (4716, -2787, 3600), (2988, -2016, -5475)), 0, 1, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0456 : BasePool := (.leaf ⟨((477, 3936, 5220),
    (5040, -3555, 2220), (4164, 3852, -3285)), 0, 1, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0457 : BasePool := (.node gPool5p27_pool27Part0455
    gPool5p27_pool27Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0458 : BasePool := (.node gPool5p27_pool27Part0454
    gPool5p27_pool27Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0459 : BasePool := (.node gPool5p27_pool27Part0451
    gPool5p27_pool27Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0460 : BasePool := (.leaf ⟨((-765, -6120, -2220), (5784,
    387, -3060), (2988, -2316, 5355)), 0, 1, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0461 : BasePool := (.leaf ⟨((-5859, 588, 2880), (-2412,
    2709, -5460), (-1680, -5940, -2205)), 0, 1, 19, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0462 : BasePool := (.node gPool5p27_pool27Part0460
    gPool5p27_pool27Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0463 : BasePool := (.leaf ⟨((-4059, 3288, 3960), (1512,
    -4059, 4920), (4920, 3960, 1755)), 0, 1, 19, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0464 : BasePool := (.leaf ⟨((4131, -4380, -2592), (-3780,
    -405, -5340), (3408, 4860, -2781)), 0, 2, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0465 : BasePool := (.node gPool5p27_pool27Part0463
    gPool5p27_pool27Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0466 : BasePool := (.node gPool5p27_pool27Part0462
    gPool5p27_pool27Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0467 : BasePool := (.leaf ⟨((405, 3780, 5340), (-5892,
    -2115, 1944), (2844, -4920, 3267)), 0, 2, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0468 : BasePool := (.leaf ⟨((-1749, 2340, 5868), (-6300,
    -195, -1800), (-468, -6120, 2301)), 0, 2, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0469 : BasePool := (.node gPool5p27_pool27Part0467
    gPool5p27_pool27Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0470 : BasePool := (.leaf ⟨((-387, 3060, 5784), (-2316,
    5355, -2988), (-6120, -2220, 765)), 0, 2, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0471 : BasePool := (.leaf ⟨((-1557, 5460, -3276), (3276,
    -2205, -5232), (-5460, -2880, -2205)), 0, 2, 20, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0472 : BasePool := (.node gPool5p27_pool27Part0470
    gPool5p27_pool27Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0473 : BasePool := (.node gPool5p27_pool27Part0469
    gPool5p27_pool27Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0474 : BasePool := (.node gPool5p27_pool27Part0466
    gPool5p27_pool27Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0475 : BasePool := (.node gPool5p27_pool27Part0459
    gPool5p27_pool27Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0476 : BasePool := (.leaf ⟨((6237, -1116, -1680), (60,
    -5355, 3780), (-2016, -3612,
    -5085)), 0, 4, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0477 : BasePool := (.leaf ⟨((4221, -3828, -3240), (-972,
    -4779, 4380), (-4920, -2340,
    -3645)), 0, 4, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0478 : BasePool := (.node gPool5p27_pool27Part0476
    gPool5p27_pool27Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0479 : BasePool := (.leaf ⟨((3435, -5580, 180), (-4716,
    -2787, 3600), (-2988,
    -2016, -5475)), 0, 4, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0480 : BasePool := (.leaf ⟨((1923, -5364, 3240), (-180,
    -3435, -5580), (6264,
    1548, -1155)), 0, 4, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0481 : BasePool := (.node gPool5p27_pool27Part0479
    gPool5p27_pool27Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0482 : BasePool := (.node gPool5p27_pool27Part0478
    gPool5p27_pool27Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0483 : BasePool := (.leaf ⟨((-405, -4068, -5124), (-4380,
    -3645,
    3240), (-4860, 3624, -2493)), 0, 5, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0484 : BasePool := (.leaf ⟨((-2085, 5544, -2808), (-6120,
    -1317,
    1944), (1080, 3240, 5595)), 0, 5, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0485 : BasePool := (.node gPool5p27_pool27Part0483
    gPool5p27_pool27Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0486 : BasePool := (.leaf ⟨((-765, -4716, -4488), (2220,
    -4437, 4284), (-6120, -1020, 2115)), 0, 5, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0487 : BasePool := (.leaf ⟨((-3285, 2532, 5076), (5220,
    3645,
    1560), (-2220, 4824, -3843)), 0, 5, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0488 : BasePool := (.node gPool5p27_pool27Part0486
    gPool5p27_pool27Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0489 : BasePool := (.node gPool5p27_pool27Part0485
    gPool5p27_pool27Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0490 : BasePool := (.node gPool5p27_pool27Part0482
    gPool5p27_pool27Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0491 : BasePool := (.leaf ⟨((2585, -5770,
    1730), (-3730, -55, 5390), (-4730, -3110, -3305)), 1, 0, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0492 : BasePool := (.leaf ⟨((-2935, -5770,
    -1030), (-5630, 2455, 2290), (-1630, 1910, -6055)), 1, 0, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0493 : BasePool := (.node gPool5p27_pool27Part0491
    gPool5p27_pool27Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0494 : BasePool := (.leaf ⟨((-5931,
    2700, -708), (2220, 3555, -5040), (-1692, -4800, -4131)), 0, 2, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0495 : BasePool := (.leaf ⟨((6165, -180,
    -2220), (-372, -6525, -504), (-2196, 600, -6147)), 0, 3, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0496 : BasePool := (.node gPool5p27_pool27Part0494
    gPool5p27_pool27Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0497 : BasePool := (.node gPool5p27_pool27Part0493
    gPool5p27_pool27Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0498 : BasePool := (.leaf ⟨((2883, -5544, 1980), (-3960,
    -195, 5220), (-4356, -3492, -3435)), 0, 4, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0499 : BasePool := (.leaf ⟨((4221, -3828, 3240), (-972,
    -4779, -4380), (4920, 2340, -3645)), 0, 4, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0500 : BasePool := (.node gPool5p27_pool27Part0498
    gPool5p27_pool27Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0501 : BasePool := (.leaf ⟨((5859, -2412, -1680), (588,
    -2709, 5940), (-2880, -5460, -2205)), 0, 4, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0502 : BasePool := (.leaf ⟨((1755, 3960, 4920), (-2424,
    -4293, 4320), (5832, -2976, 315)), 0, 4, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0503 : BasePool := (.node gPool5p27_pool27Part0501
    gPool5p27_pool27Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0504 : BasePool := (.node gPool5p27_pool27Part0500
    gPool5p27_pool27Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0505 : BasePool := (.node gPool5p27_pool27Part0497
    gPool5p27_pool27Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0506 : BasePool := (.node gPool5p27_pool27Part0490
    gPool5p27_pool27Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0507 : BasePool := (.node gPool5p27_pool27Part0475
    gPool5p27_pool27Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0508 : BasePool := (.node gPool5p27_pool27Part0444
    gPool5p27_pool27Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0509 : BasePool := (.node gPool5p27_pool27Part0381
    gPool5p27_pool27Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p27_pool27Part0510 : BasePool := (.node gPool5p27_pool27Part0254
    gPool5p27_pool27Part0509)

/-- Generated certificate root. -/
noncomputable def pool27 : BasePool := gPool5p27_pool27Part0510

theorem pool27_ok : poolValid 19 23 dirs19 dirs23 pool27 = true := by
  decide +kernel

end Sun273568.Quad.Geo5
