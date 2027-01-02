/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable5

/-! # Quad Geo Pool5p31 -/

@[expose] public section

namespace Sun273568.Quad.Geo5
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool31` for the quad geo pool5p31 case. -/
noncomputable abbrev gPool5p31_pool31Part0000 : BasePool := (.leaf ⟨((-6295, 1654, -778), (1030,
    905, -6410), (-1510, -6278, -1129)), 3, 5, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0001 : BasePool := (.leaf ⟨((-3415, 4774, 2918), (2570,
    4375,
    -4150), (-4970, -1018, -4151)), 3, 6, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0002 : BasePool := (.node gPool5p31_pool31Part0000
    gPool5p31_pool31Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0003 : BasePool := (.leaf ⟨((-805, 3128, 5704), (920,
    -5635, 3220), (6440, 1196, 253)), 2, 5, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0004 : BasePool := (.leaf ⟨((805, 920, -6440), (4600,
    -4669,
    -92),
    (-4600, -4508, -1219)), 3, 5, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0005 : BasePool := (.node gPool5p31_pool31Part0003
    gPool5p31_pool31Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0006 : BasePool := (.node gPool5p31_pool31Part0002
    gPool5p31_pool31Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0007 : BasePool := (.leaf ⟨((893, 3724, -5320), (3724,
    -4693, -2660), (-5320, -2660, -2755)), 3, 1, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0008 : BasePool := (.leaf ⟨((5175, -1518, -3726), (3450,
    -1449, 5382), (-2070, -6210, -345)), 0, 6, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0009 : BasePool := (.node gPool5p31_pool31Part0007
    gPool5p31_pool31Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0010 : BasePool := (.leaf ⟨((1895, 5990, 1870),
    (-6190, 2105, -470), (-1030, -1630, 6265)), 2, 0, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0011 : BasePool := (.leaf ⟨((-455, 6430, 1190), (5530,
    1015, -3370), (-3490, 770, -5495)), 2, 0, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0012 : BasePool := (.node gPool5p31_pool31Part0010
    gPool5p31_pool31Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0013 : BasePool := (.node gPool5p31_pool31Part0009
    gPool5p31_pool31Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0014 : BasePool := (.node gPool5p31_pool31Part0006
    gPool5p31_pool31Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0015 : BasePool := (.leaf ⟨((6525,
    600, 180), (-216, 387, 6540), (588, -6516, 405)), 0, 1, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0016 : BasePool := (.leaf ⟨((-1465, 5846, 2578),
    (-3670, -2935, 4570), (5230, -422, 3929)), 2, 5, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0017 : BasePool := (.node gPool5p31_pool31Part0015
    gPool5p31_pool31Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0018 : BasePool := (.leaf ⟨((-1303, -3050,
    5654), (-4090, -4055, -3130), (4954, -4150, -1097)), 3, 3, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0019 : BasePool := (.leaf ⟨((-1799, -2170,
    -5918), (3718, -5335, 826), (-5090, -3130, 2695)), 3, 3, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0020 : BasePool := (.node gPool5p31_pool31Part0018
    gPool5p31_pool31Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0021 : BasePool := (.node gPool5p31_pool31Part0017
    gPool5p31_pool31Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0022 : BasePool := (.leaf ⟨((-2875, 5704, 1472), (-4600,
    -3197, 3404), (3680, 460, 5405)), 3, 5, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0023 : BasePool := (.leaf ⟨((4635,
    4320, -1680), (-4320, 3165, -3780), (-1680, 3780, 5085)), 0, 0, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0024 : BasePool := (.node gPool5p31_pool31Part0022
    gPool5p31_pool31Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0025 : BasePool := (.leaf ⟨((-1655, 4690, -4270), (1190,
    -4105, -4970), (-6230, -2030, 185)), 2, 0, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0026 : BasePool := (.leaf ⟨((-1945, -610, -6230), (-4790,
    4345, 1070), (4030, 4870, -1735)), 2, 0, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0027 : BasePool := (.node gPool5p31_pool31Part0025
    gPool5p31_pool31Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0028 : BasePool := (.node gPool5p31_pool31Part0024
    gPool5p31_pool31Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0029 : BasePool := (.node gPool5p31_pool31Part0021
    gPool5p31_pool31Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0030 : BasePool := (.node gPool5p31_pool31Part0014
    gPool5p31_pool31Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0031 : BasePool := (.leaf ⟨((1465, 5570, 3130), (-3670,
    -1895, 5090), (5230, -2890, 2695)),
    3, 0, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0032 : BasePool := (.leaf ⟨((765, 2220, -6120), (-4716,
    4437, 1020), (4488, 4284, 2115)), 0, 1,
    20, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0033 : BasePool := (.node gPool5p31_pool31Part0031
    gPool5p31_pool31Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0034 : BasePool := (.leaf ⟨((-3165, 4320, 3780), (5616,
    1437, 3060), (1188, 4716, -4395)), 0, 4,
    18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0035 : BasePool := (.leaf ⟨((-2205, -5580, -2640), (2220,
    1899, -5868), (5760, -2868, 1251)), 0, 5, 4,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0036 : BasePool := (.node gPool5p31_pool31Part0034
    gPool5p31_pool31Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0037 : BasePool := (.node gPool5p31_pool31Part0033
    gPool5p31_pool31Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0038 : BasePool := (.leaf ⟨((-2205, -3744, -4908),
    (-2640,
    5283, -2844), (5580, 1020,
    -3285)), 0, 6, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0039 : BasePool := (.leaf ⟨((2633, 5294, 2830), (-5794,
    1433, 2710), (1570, -3590, 5255)),
    2, 1, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0040 : BasePool := (.node gPool5p31_pool31Part0038
    gPool5p31_pool31Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0041 : BasePool := (.leaf ⟨((-3449, 5482, 1010), (-790,
    695,
    -6470), (-5518, -3526, 295)),
    2, 4, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0042 : BasePool := (.leaf ⟨((-1769, -5858, -2350), (3170,
    -2935, 4930), (-5458, 194, 3625)), 2, 4,
    10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0043 : BasePool := (.node gPool5p31_pool31Part0041
    gPool5p31_pool31Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0044 : BasePool := (.node gPool5p31_pool31Part0040
    gPool5p31_pool31Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0045 : BasePool := (.node gPool5p31_pool31Part0037
    gPool5p31_pool31Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0046 : BasePool := (.leaf ⟨((4999, -2882, 3110), (4030,
    1735, -4870), (1318,
    5626, 3095)), 2, 4, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0047 : BasePool := (.leaf ⟨((-1511, 602, -6350), (-2170,
    -6185, -70), (-5998, 2086,
    1625)), 3, 1, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0048 : BasePool := (.node gPool5p31_pool31Part0046
    gPool5p31_pool31Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0049 : BasePool := (.leaf ⟨((4457, -4226, -2290), (-3326,
    -457, -5630), (3470,
    4990, -2455)), 3, 4, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0050 : BasePool := (.leaf ⟨((-215, -1030, -6470), (5542,
    -3481, 370), (-3494, -5458,
    985)), 3, 4, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0051 : BasePool := (.node gPool5p31_pool31Part0049
    gPool5p31_pool31Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0052 : BasePool := (.node gPool5p31_pool31Part0048
    gPool5p31_pool31Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0053 : BasePool := (.leaf ⟨((-1625, 5174, 3682), (-70,
    -3815, 5330), (6350,
    1282, 1001)), 3, 5, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0054 : BasePool := (.leaf ⟨((695, -26, 6518), (-2570,
    -6025,
    250), (5990, -2582,
    -649)), 3, 6, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0055 : BasePool := (.node gPool5p31_pool31Part0053
    gPool5p31_pool31Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0056 : BasePool := (.leaf ⟨((3065, 1730, 5530), (1370,
    -6295, 1210), (5630, 590,
    -3305)), 2, 0, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0057 : BasePool := (.leaf ⟨((5335, -1834, -3338), (2170,
    6185, 70), (3130, -1162, 5641)),
    3, 6, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0058 : BasePool := (.node gPool5p31_pool31Part0056
    gPool5p31_pool31Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0059 : BasePool := (.node gPool5p31_pool31Part0055
    gPool5p31_pool31Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0060 : BasePool := (.node gPool5p31_pool31Part0052
    gPool5p31_pool31Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0061 : BasePool := (.node gPool5p31_pool31Part0045
    gPool5p31_pool31Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0062 : BasePool := (.node gPool5p31_pool31Part0030
    gPool5p31_pool31Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0063 : BasePool := (.leaf ⟨((3197, 3404, 4600), (-460,
    5405, -3680), (-5704, 1472, 2875)), 2, 4, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0064 : BasePool := (.leaf ⟨((-6025, 2050, -1570), (-2570,
    -4375, 4150), (250, 4430, 4825)), 3, 0, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0065 : BasePool := (.node gPool5p31_pool31Part0063
    gPool5p31_pool31Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0066 : BasePool := (.leaf ⟨((1045, -5396, 3572), (4180,
    3325, 3800), (-4940, 1672, 3971)), 2, 5, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0067 : BasePool := (.leaf ⟨((-5495, 2710, 2330), (3410,
    5255,
    1930), (-1070, 2830, -5815)), 2, 0, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0068 : BasePool := (.node gPool5p31_pool31Part0066
    gPool5p31_pool31Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0069 : BasePool := (.node gPool5p31_pool31Part0065
    gPool5p31_pool31Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0070 : BasePool := (.leaf ⟨((-5255, 1570, 3590),
    (-470, -6215, 2030), (3890, 1370, 5095)), 2, 0, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0071 : BasePool := (.leaf ⟨((2695, 2890, -5230), (-5090,
    -1895, -3670), (-3130, 5570, 1465)), 2, 0, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0072 : BasePool := (.node gPool5p31_pool31Part0070
    gPool5p31_pool31Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0073 : BasePool := (.leaf ⟨((-2855, -910, 5830),
    (-4310, 4745, -1370), (-4030, -4430, -2665)), 3, 0, 19, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0074 : BasePool := (.leaf ⟨((-3645, 4380, 3240),
    (4068, -405, 5124), (3624, 4860, -2493)), 0, 2, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0075 : BasePool := (.node gPool5p31_pool31Part0073
    gPool5p31_pool31Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0076 : BasePool := (.node gPool5p31_pool31Part0072
    gPool5p31_pool31Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0077 : BasePool := (.node gPool5p31_pool31Part0069
    gPool5p31_pool31Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0078 : BasePool := (.leaf ⟨((3045, -2304, 5328), (-5760,
    -453, 3096), (-720, -6120, -2235)), 0, 5, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0079 : BasePool := (.leaf ⟨((4535, -770, 4670), (2702,
    -4889, -3430), (3886, 4298, -3065)), 3, 1, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0080 : BasePool := (.node gPool5p31_pool31Part0078
    gPool5p31_pool31Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0081 : BasePool := (.leaf ⟨((6553, -70, -146), (70,
    -4105,
    5110), (-146, -5110, -4103)), 3, 2, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0082 : BasePool := (.leaf ⟨((-2233,
    -806, 6110), (3094, -5767, 370), (5330, 3010, 2345)), 3, 4, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0083 : BasePool := (.node gPool5p31_pool31Part0081
    gPool5p31_pool31Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0084 : BasePool := (.node gPool5p31_pool31Part0080
    gPool5p31_pool31Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0085 : BasePool := (.leaf ⟨((-455, 1190, 6430), (6518,
    601,
    350), (-526, 6418, -1225)), 3, 4, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0086 : BasePool := (.leaf ⟨((215,
    -6470, -1030), (-4342, 631, -4870), (4906, 842, -4265)), 3, 4, 19, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0087 : BasePool := (.node gPool5p31_pool31Part0085
    gPool5p31_pool31Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0088 : BasePool := (.leaf ⟨((3017, -2390, 5306), (-3130,
    -5705, -790), (4906, -2170, -3767)), 3, 2, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0089 : BasePool := (.leaf ⟨((-5545, -3410, 770), (-770,
    -217, -6506), (3410, -5594, -217)), 3, 5, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0090 : BasePool := (.node gPool5p31_pool31Part0088
    gPool5p31_pool31Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0091 : BasePool := (.node gPool5p31_pool31Part0087
    gPool5p31_pool31Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0092 : BasePool := (.node gPool5p31_pool31Part0084
    gPool5p31_pool31Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0093 : BasePool := (.node gPool5p31_pool31Part0077
    gPool5p31_pool31Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0094 : BasePool := (.leaf ⟨((55, 1370, -6410), (-4130,
    4985,
    1030), (5090, 4030, 905)), 3,
    0, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0095 : BasePool := (.leaf ⟨((2667, -4644, 3780), (-3780,
    -4515, -2880), (4644, -1008, -4515)), 0, 1,
    13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0096 : BasePool := (.node gPool5p31_pool31Part0094
    gPool5p31_pool31Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0097 : BasePool := (.leaf ⟨((5949, -1080, 2532), (1560,
    -3645, -5220), (2268, 5340, -3051)), 0,
    2, 19, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0098 : BasePool := (.leaf ⟨((-1317, -3240, -5544), (1944,
    -5595, 2808), (-6120, -1080, 2085)), 0, 3,
    14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0099 : BasePool := (.node gPool5p31_pool31Part0097
    gPool5p31_pool31Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0100 : BasePool := (.node gPool5p31_pool31Part0096
    gPool5p31_pool31Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0101 : BasePool := (.leaf ⟨((-4437, -4284, -2220), (1020,
    2115, -6120), (4716, -4488,
    -765)), 0, 4, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0102 : BasePool := (.leaf ⟨((-6025, 2150, -1430), (2522,
    4121, -4430), (-554, -4622,
    -4615)), 2, 1, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0103 : BasePool := (.node gPool5p31_pool31Part0101
    gPool5p31_pool31Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0104 : BasePool := (.leaf ⟨((6343, 926, -1370), (674,
    -6407,
    -1210), (-1510, 1030,
    -6295)), 3, 4, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0105 : BasePool := (.leaf ⟨((-6505, 610, 530), (610, 887,
    6466), (530, 6466, -937)), 3, 5,
    11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0106 : BasePool := (.node gPool5p31_pool31Part0104
    gPool5p31_pool31Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0107 : BasePool := (.node gPool5p31_pool31Part0103
    gPool5p31_pool31Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0108 : BasePool := (.node gPool5p31_pool31Part0100
    gPool5p31_pool31Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0109 : BasePool := (.leaf ⟨((-505, -4730, -4510), (-4730,
    -2857, 3526), (-4510,
    3526, -3193)), 3, 6, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0110 : BasePool := (.leaf ⟨((-5161, -3998, -590), (-1630,
    2935, -5630), (3698,
    -4286, -3305)), 4, 1, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0111 : BasePool := (.node gPool5p31_pool31Part0109
    gPool5p31_pool31Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0112 : BasePool := (.leaf ⟨((4265, -1030, 4870), (-2270,
    5305, 3110),
    (-4430, -3710, 3095)), 2, 0, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0113 : BasePool := (.leaf ⟨((1155, 5580, -3240), (1548,
    -3435, -5364),
    (-6264, 180, -1923)), 0, 3, 19, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0114 : BasePool := (.node gPool5p31_pool31Part0112
    gPool5p31_pool31Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0115 : BasePool := (.node gPool5p31_pool31Part0111
    gPool5p31_pool31Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0116 : BasePool := (.leaf ⟨((-3645, 2532, 4824), (5220,
    3285, 2220), (-1560, 5076, -3843)), 0, 6, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0117 : BasePool := (.leaf ⟨((6185, -770, 2030), (1778,
    -1721,
    -6070), (1246, 6278, -1415)), 3, 1, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0118 : BasePool := (.node gPool5p31_pool31Part0116
    gPool5p31_pool31Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0119 : BasePool := (.leaf ⟨((-5591, 1238, 3190), (2150,
    6025,
    1430), (-2662, 2266, -5545)), 3, 4, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0120 : BasePool := (.leaf ⟨((5753, 3046, -770), (2954,
    -4697, 3490),
    (1070, -3410, -5495)), 4, 4, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0121 : BasePool := (.node gPool5p31_pool31Part0119
    gPool5p31_pool31Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0122 : BasePool := (.node gPool5p31_pool31Part0118
    gPool5p31_pool31Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0123 : BasePool := (.node gPool5p31_pool31Part0115
    gPool5p31_pool31Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0124 : BasePool := (.node gPool5p31_pool31Part0108
    gPool5p31_pool31Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0125 : BasePool := (.node gPool5p31_pool31Part0093
    gPool5p31_pool31Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0126 : BasePool := (.node gPool5p31_pool31Part0062
    gPool5p31_pool31Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0127 : BasePool := (.leaf ⟨((5635, 3220, -920), (1196,
    -253,
    6440), (3128, -5704, -805)), 1, 4, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0128 : BasePool := (.leaf ⟨((805,
    4600, 4600), (920, -4669, 4508), (6440, 92, -1219)), 1, 5, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0129 : BasePool := (.node gPool5p31_pool31Part0127
    gPool5p31_pool31Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0130 : BasePool := (.leaf ⟨((2261,
    5852, -1900), (-2660, 2755, 5320), (5548, -1064, 3325)), 1, 4, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0131 : BasePool := (.leaf ⟨((-2115, -3780,
    4920), (1980, 4515, 4320), (-5880, 2880, -315)), 0, 0, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0132 : BasePool := (.node gPool5p31_pool31Part0130
    gPool5p31_pool31Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0133 : BasePool := (.node gPool5p31_pool31Part0129
    gPool5p31_pool31Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0134 : BasePool := (.leaf ⟨((5035, 3572, -2204), (4180,
    -4579, 2128), (-380, -3040, -5795)), 3, 5, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0135 : BasePool := (.leaf ⟨((985,
    -2830, 5830), (-4730, -4345, -1310), (4430, -4010, -2695)), 3, 0, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0136 : BasePool := (.node gPool5p31_pool31Part0134
    gPool5p31_pool31Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0137 : BasePool := (.leaf ⟨((-357, 5040, -4176), (-4176,
    3045, 4032), (5040, 2880, 3045)), 0, 2, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0138 : BasePool := (.leaf ⟨((-2455,
    -4990, 3470), (5210, -3655, -1570), (3130, 2170, 5335)), 1, 0, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0139 : BasePool := (.node gPool5p31_pool31Part0137
    gPool5p31_pool31Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0140 : BasePool := (.node gPool5p31_pool31Part0136
    gPool5p31_pool31Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0141 : BasePool := (.node gPool5p31_pool31Part0133
    gPool5p31_pool31Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0142 : BasePool := (.leaf ⟨((1225, 1070, -6350), (-2150,
    -6025, -1430), (-6070, 2350, -775)), 3, 0, 13,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0143 : BasePool := (.leaf ⟨((-3261, -4860, 2952), (3780,
    -4395, -3060), (4248, 180, 4989)), 0, 2, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0144 : BasePool := (.node gPool5p31_pool31Part0142
    gPool5p31_pool31Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0145 : BasePool := (.leaf ⟨((1755, 1560, -6120), (216,
    -6363, -1560), (-6312, 216, -1755)), 0, 4, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0146 : BasePool := (.leaf ⟨((-4823, 286, -4430), (-1214,
    -6377, 910), (-4270, 1490, 4745)), 1, 1, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0147 : BasePool := (.node gPool5p31_pool31Part0145
    gPool5p31_pool31Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0148 : BasePool := (.node gPool5p31_pool31Part0144
    gPool5p31_pool31Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0149 : BasePool := (.leaf ⟨((-4297, -4846, 1010), (-446,
    -953, -6470), (4930, -4310, 295)), 1, 1, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0150 : BasePool := (.leaf ⟨((-1225, -6430, 350), (6014,
    -1015, 2402), (-2302, 770, 6089)), 1, 2, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0151 : BasePool := (.node gPool5p31_pool31Part0149
    gPool5p31_pool31Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0152 : BasePool := (.leaf ⟨((775, 6070, 2350), (4954,
    985,
    -4178), (-4222, 2270, -4471)), 1, 2, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0153 : BasePool := (.leaf ⟨((-5801, -3050, 118), (-982,
    1625, -6274), (2890, -5570, -1895)), 1, 3, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0154 : BasePool := (.node gPool5p31_pool31Part0152
    gPool5p31_pool31Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0155 : BasePool := (.node gPool5p31_pool31Part0151
    gPool5p31_pool31Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0156 : BasePool := (.node gPool5p31_pool31Part0148
    gPool5p31_pool31Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0157 : BasePool := (.node gPool5p31_pool31Part0141
    gPool5p31_pool31Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0158 : BasePool := (.leaf ⟨((-295, 6530, -490), (3074,
    -295,
    -5782), (-5782, -490, -3049)),
    1, 3, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0159 : BasePool := (.leaf ⟨((217, -6506, -770), (5594,
    -217,
    3410), (-3410, -770, 5545)), 1, 4, 7,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0160 : BasePool := (.node gPool5p31_pool31Part0158
    gPool5p31_pool31Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0161 : BasePool := (.leaf ⟨((1591, -5762, 2690), (4430,
    -985, -4730), (4562, 2966, 3655)), 2, 1, 1,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0162 : BasePool := (.leaf ⟨((3977, 86, -5210), (-2186,
    5977,
    -1570), (4730, 2690, 3655)), 2, 1, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0163 : BasePool := (.node gPool5p31_pool31Part0161
    gPool5p31_pool31Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0164 : BasePool := (.node gPool5p31_pool31Part0160
    gPool5p31_pool31Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0165 : BasePool := (.leaf ⟨((-5305, -1126, 3682), (1030,
    -6455, -490), (3710, 182, 5401)), 2, 5, 5,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0166 : BasePool := (.leaf ⟨((-2105, -6190, -470), (-4898,
    1961, -3890), (3814, -898, -5255)), 3, 1, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0167 : BasePool := (.node gPool5p31_pool31Part0165
    gPool5p31_pool31Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0168 : BasePool := (.leaf ⟨((-4999, 1318, -4030), (3110,
    -3095, -4870), (-2882, -5626, 1735)), 3, 1, 5,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0169 : BasePool := (.leaf ⟨((-1367, -5770, 2794), (3110,
    -3095, -4870), (5606, 310, 3383)), 3, 2, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0170 : BasePool := (.node gPool5p31_pool31Part0168
    gPool5p31_pool31Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0171 : BasePool := (.node gPool5p31_pool31Part0167
    gPool5p31_pool31Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0172 : BasePool := (.node gPool5p31_pool31Part0164
    gPool5p31_pool31Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0173 : BasePool := (.leaf ⟨((1175, 4570, 4550), (-2506,
    4585, -3958), (-5942, -1030, 2569)),
    3, 2, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0174 : BasePool := (.leaf ⟨((5671, -250, -3278), (2378,
    4825, 3746), (2270, -4430, 4265)), 3, 3, 5,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0175 : BasePool := (.node gPool5p31_pool31Part0173
    gPool5p31_pool31Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0176 : BasePool := (.leaf ⟨((2695, 4430, -4010), (4546,
    -4375, -1778), (-3878, -2050, -4871)), 3, 3,
    7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0177 : BasePool := (.leaf ⟨((-5095, -530, -4090), (-226,
    -6455, 1118), (-4118, 1010, 4999)), 3, 3, 17,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0178 : BasePool := (.node gPool5p31_pool31Part0176
    gPool5p31_pool31Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0179 : BasePool := (.node gPool5p31_pool31Part0175
    gPool5p31_pool31Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0180 : BasePool := (.leaf ⟨((-4937, -4090, 1366), (4310,
    -4745, 1370), (134, 1930, 6263)),
    3, 3, 19, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0181 : BasePool := (.leaf ⟨((5161, 302, 4030), (-3250,
    -3575, 4430), (2402, -5486, -2665)), 3, 4,
    10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0182 : BasePool := (.node gPool5p31_pool31Part0180
    gPool5p31_pool31Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0183 : BasePool := (.leaf ⟨((2681, -5858, -1210), (-3490,
    -455, -5530), (4858, 2906, -3305)), 3,
    4, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0184 : BasePool := (.leaf ⟨((-2455, -5990, -1030), (6070,
    -2473, -86), (-310, -986, 6473)), 3, 6, 5,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0185 : BasePool := (.node gPool5p31_pool31Part0183
    gPool5p31_pool31Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0186 : BasePool := (.node gPool5p31_pool31Part0182
    gPool5p31_pool31Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0187 : BasePool := (.node gPool5p31_pool31Part0179
    gPool5p31_pool31Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0188 : BasePool := (.node gPool5p31_pool31Part0172
    gPool5p31_pool31Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0189 : BasePool := (.node gPool5p31_pool31Part0157
    gPool5p31_pool31Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0190 : BasePool := (.leaf ⟨((2875, -4600, -3680), (-5704,
    -3197,
    -460), (-1472, 3404, -5405)), 3, 1, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0191 : BasePool := (.leaf ⟨((3515, -1520, -5320), (3344,
    5605, 608),
    (4408, -3040, 3781)), 3, 3, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0192 : BasePool := (.node gPool5p31_pool31Part0190
    gPool5p31_pool31Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0193 : BasePool := (.leaf ⟨((5355, 3060, 2220), (2316,
    387,
    -6120),
    (-2988, 5784, -765)), 0, 4, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0194 : BasePool := (.leaf ⟨((-6103, 2270, 754), (-2350,
    -5305, -3050), (-446,
    -3110, 5753)), 2, 3, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0195 : BasePool := (.node gPool5p31_pool31Part0193
    gPool5p31_pool31Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0196 : BasePool := (.node gPool5p31_pool31Part0192
    gPool5p31_pool31Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0197 : BasePool := (.leaf ⟨((3017, 3130, -4906), (2390,
    -5705,
    -2170), (-5306, -790, -3767)), 3, 3, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0198 : BasePool := (.leaf ⟨((4715, 3220, -3220), (-3220,
    5635, 920),
    (3220, 920, 5635)), 3, 0, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0199 : BasePool := (.node gPool5p31_pool31Part0197
    gPool5p31_pool31Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0200 : BasePool := (.leaf ⟨((905, 5090, 4030), (-6410,
    55,
    1370),
    (1030, -4130, 4985)), 2, 0, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0201 : BasePool := (.leaf ⟨((-1175, -4550, -4570),
    (-5570,
    -1625, 3050),
    (-3250, 4430, -3575)), 2, 0, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0202 : BasePool := (.node gPool5p31_pool31Part0200
    gPool5p31_pool31Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0203 : BasePool := (.node gPool5p31_pool31Part0199
    gPool5p31_pool31Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0204 : BasePool := (.node gPool5p31_pool31Part0196
    gPool5p31_pool31Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0205 : BasePool := (.leaf ⟨((-4105, -4690, -2030),
    (3262, -4409, 3590), (-3934, 1238, 5095)), 2, 1, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0206 : BasePool := (.leaf ⟨((1755, -2424, 5832),
    (-3960, 4293, 2976), (-4920, -4320, -315)), 0, 6, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0207 : BasePool := (.node gPool5p31_pool31Part0205
    gPool5p31_pool31Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0208 : BasePool := (.leaf ⟨((-5819, -2392,
    1840), (-2392, 1219, -5980), (1840, -5980, -1955)), 3, 1, 19, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0209 : BasePool := (.leaf ⟨((-3325, 3800,
    -4180), (-1672, 3971, 4940), (5396, 3572, -1045)), 1, 4, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0210 : BasePool := (.node gPool5p31_pool31Part0208
    gPool5p31_pool31Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0211 : BasePool := (.node gPool5p31_pool31Part0207
    gPool5p31_pool31Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0212 : BasePool := (.leaf ⟨((323, -6536, 380), (1064,
    -323,
    -6460), (6460, 380, 1045)), 3, 1, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0213 : BasePool := (.leaf ⟨((-1155,
    3240, -5580), (2520, 5445, 2640), (5940, -1680, -2205)), 0, 0, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0214 : BasePool := (.node gPool5p31_pool31Part0212
    gPool5p31_pool31Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0215 : BasePool := (.leaf ⟨((1945, -350, -6250), (5350,
    -3305, 1850), (-3250, -5650, -695)), 2, 0, 20, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0216 : BasePool := (.leaf ⟨((-775, 6070, -2350), (6350,
    1225, 1070), (1430, -2150, -6025)), 3, 0, 20, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0217 : BasePool := (.node gPool5p31_pool31Part0215
    gPool5p31_pool31Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0218 : BasePool := (.node gPool5p31_pool31Part0214
    gPool5p31_pool31Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0219 : BasePool := (.node gPool5p31_pool31Part0211
    gPool5p31_pool31Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0220 : BasePool := (.node gPool5p31_pool31Part0204
    gPool5p31_pool31Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0221 : BasePool := (.leaf ⟨((295, 6530, 490), (6470,
    -215,
    -1030), (-1010, 530, -6455)), 3,
    0, 20, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0222 : BasePool := (.leaf ⟨((3865, 3130, -4270), (4930,
    -4055, 1490), (-1930, -4090, -4745)), 2, 0,
    11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0223 : BasePool := (.node gPool5p31_pool31Part0221
    gPool5p31_pool31Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0224 : BasePool := (.leaf ⟨((6295, 1510, -1030), (-1790,
    4345, -4570), (-370, 4670, 4585)), 2, 0,
    19, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0225 : BasePool := (.leaf ⟨((1225, 5450, 3430), (-6430,
    1225, 350), (-350, -3430, 5575)), 3, 0, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0226 : BasePool := (.node gPool5p31_pool31Part0224
    gPool5p31_pool31Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0227 : BasePool := (.node gPool5p31_pool31Part0223
    gPool5p31_pool31Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0228 : BasePool := (.leaf ⟨((-2455, 5410, -2770), (-310,
    -3095, -5770), (-6070, -2030, 1415)), 3,
    0, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0229 : BasePool := (.leaf ⟨((1625, -6050, -1930), (70,
    -1975, 6250), (-6350, -1570, -425)), 3, 0, 10,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0230 : BasePool := (.node gPool5p31_pool31Part0228
    gPool5p31_pool31Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0231 : BasePool := (.leaf ⟨((-5815, -2330, -1930),
    (-1070,
    5495, -3410), (2830, -2710, -5255)), 3,
    0, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0232 : BasePool := (.leaf ⟨((-6265, -1870, 470), (-1030,
    1895, -6190), (1630, -5990, -2105)), 1, 0,
    6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0233 : BasePool := (.node gPool5p31_pool31Part0231
    gPool5p31_pool31Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0234 : BasePool := (.node gPool5p31_pool31Part0230
    gPool5p31_pool31Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0235 : BasePool := (.node gPool5p31_pool31Part0227
    gPool5p31_pool31Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0236 : BasePool := (.leaf ⟨((4105, 5110, 70), (-3010,
    2345,
    5330), (4130, -3370,
    3815)), 1, 0, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0237 : BasePool := (.leaf ⟨((-1945, 6230, -610), (-4030,
    -1735, -4870), (-4790, -1070,
    4345)), 1, 0, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0238 : BasePool := (.node gPool5p31_pool31Part0236
    gPool5p31_pool31Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0239 : BasePool := (.leaf ⟨((-1175, -4550, 4570), (-5570,
    -1625, -3050), (3250,
    -4430, -3575)), 1, 0, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0240 : BasePool := (.leaf ⟨((2455, 2290, -5630), (1910,
    -6055, -1630), (-5770,
    -1030, -2935)), 1, 0, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0241 : BasePool := (.node gPool5p31_pool31Part0239
    gPool5p31_pool31Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0242 : BasePool := (.node gPool5p31_pool31Part0238
    gPool5p31_pool31Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0243 : BasePool := (.leaf ⟨((-5305, -2350, 3050), (-3850,
    3305,
    -4150), (-50, -5150, -4055)), 1, 0, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0244 : BasePool := (.leaf ⟨((-905, 6490, -170), (-4510,
    -505, 4730),
    (4670, 770, 4535)), 1, 0, 20, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0245 : BasePool := (.node gPool5p31_pool31Part0243
    gPool5p31_pool31Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0246 : BasePool := (.leaf ⟨((3625, -2350, 4930), (-3430,
    3625, 4250),
    (-4250, -4930, 775)), 3, 0, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0247 : BasePool := (.leaf ⟨((-4635, -1680, 4320), (-4464,
    -27, -4800),
    (1248, -6336, -1125)), 0, 1, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0248 : BasePool := (.node gPool5p31_pool31Part0246
    gPool5p31_pool31Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0249 : BasePool := (.node gPool5p31_pool31Part0245
    gPool5p31_pool31Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0250 : BasePool := (.node gPool5p31_pool31Part0242
    gPool5p31_pool31Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0251 : BasePool := (.node gPool5p31_pool31Part0235
    gPool5p31_pool31Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0252 : BasePool := (.node gPool5p31_pool31Part0220
    gPool5p31_pool31Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0253 : BasePool := (.node gPool5p31_pool31Part0189
    gPool5p31_pool31Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0254 : BasePool := (.node gPool5p31_pool31Part0126
    gPool5p31_pool31Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0255 : BasePool := (.leaf ⟨((-3285, 5220, -2220), (-4164,
    -477, 5040), (3852, 3936, 3555)), 0, 1, 20, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0256 : BasePool := (.leaf ⟨((1251, -2868, 5760), (-5868,
    1899, 2220), (-2640, -5580, -2205)), 0, 4, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0257 : BasePool := (.node gPool5p31_pool31Part0255
    gPool5p31_pool31Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0258 : BasePool := (.leaf ⟨((-2493, -1476, 5880), (-1020,
    -6165, -1980), (5976, -1668, 2115)), 0, 4, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0259 : BasePool := (.leaf ⟨((1015, 5530, 3370), (6430,
    -455,
    -1190), (-770, 3490, -5495)), 1, 0, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0260 : BasePool := (.node gPool5p31_pool31Part0258
    gPool5p31_pool31Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0261 : BasePool := (.node gPool5p31_pool31Part0257
    gPool5p31_pool31Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0262 : BasePool := (.leaf ⟨((3415, -530, -5570), (2570,
    5945, 1010), (4970, -2710, 3305)), 1, 0,
    19, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0263 : BasePool := (.leaf ⟨((985, 4730, -4430), (2830,
    -4345, -4010), (-5830, -1310, -2695)), 3, 0, 3,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0264 : BasePool := (.node gPool5p31_pool31Part0262
    gPool5p31_pool31Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0265 : BasePool := (.leaf ⟨((-5283, -2844, 2640), (-1020,
    -3285, -5580), (3744, -4908, 2205)), 0, 1,
    3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0266 : BasePool := (.leaf ⟨((-4293, 576, 4920), (4800,
    -1125, 4320), (1224, 6432, 315)), 0, 1, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0267 : BasePool := (.node gPool5p31_pool31Part0265
    gPool5p31_pool31Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0268 : BasePool := (.node gPool5p31_pool31Part0264
    gPool5p31_pool31Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0269 : BasePool := (.node gPool5p31_pool31Part0261
    gPool5p31_pool31Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0270 : BasePool := (.leaf ⟨((2787, 4716, 3600), (5580,
    -3435, 180), (2016, 2988, -5475)), 0,
    1, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0271 : BasePool := (.leaf ⟨((-2115, 5880, -1980), (5976,
    2493, 1020), (1668, -1476, -6165)), 0, 1,
    18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0272 : BasePool := (.node gPool5p31_pool31Part0270
    gPool5p31_pool31Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0273 : BasePool := (.leaf ⟨((-1251, 2640, -5868), (-5760,
    2205, 2220), (2868, 5580, 1899)), 0,
    2, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0274 : BasePool := (.leaf ⟨((3435, 1980, -5220), (4572,
    -4515, 1296), (-3204, -4320, -3747)), 0, 2, 7,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0275 : BasePool := (.node gPool5p31_pool31Part0273
    gPool5p31_pool31Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0276 : BasePool := (.node gPool5p31_pool31Part0272
    gPool5p31_pool31Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0277 : BasePool := (.leaf ⟨((-1323, 5940, 2436), (1236,
    -2205, 6048), (6300, 1680, -675)),
    0, 2, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0278 : BasePool := (.leaf ⟨((3267, 5340, 1944), (-2844,
    -405, 5892), (4920, -3780, 2115)), 0, 3, 7,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0279 : BasePool := (.node gPool5p31_pool31Part0277
    gPool5p31_pool31Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0280 : BasePool := (.leaf ⟨((-789, -3348, 5580), (-3348,
    -4611, -3240), (5580, -3240, -1155)), 0, 4,
    14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0281 : BasePool := (.leaf ⟨((-1755, -216, 6312), (-1560,
    6363, -216), (-6120, -1560, -1755)), 0, 5, 1,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0282 : BasePool := (.node gPool5p31_pool31Part0280
    gPool5p31_pool31Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0283 : BasePool := (.node gPool5p31_pool31Part0279
    gPool5p31_pool31Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0284 : BasePool := (.node gPool5p31_pool31Part0276
    gPool5p31_pool31Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0285 : BasePool := (.node gPool5p31_pool31Part0269
    gPool5p31_pool31Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0286 : BasePool := (.leaf ⟨((-2085, -4248, -4536),
    (-6120,
    2235, 720), (1080,
    4464, -4677)), 0, 6, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0287 : BasePool := (.leaf ⟨((-3645, 4920, 2340), (3240,
    4221, -3828), (-4380, -972,
    -4779)), 0, 6, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0288 : BasePool := (.node gPool5p31_pool31Part0286
    gPool5p31_pool31Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0289 : BasePool := (.leaf ⟨((-2205, 5232, -3276), (-2880,
    2205, 5460), (5460,
    3276, 1557)), 0, 6, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0290 : BasePool := (.leaf ⟨((675, 5124, -4032), (-6300,
    1557, 924), (1680, 3780,
    5085)), 0, 6, 20, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0291 : BasePool := (.node gPool5p31_pool31Part0289
    gPool5p31_pool31Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0292 : BasePool := (.node gPool5p31_pool31Part0288
    gPool5p31_pool31Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0293 : BasePool := (.leaf ⟨((4345, 1510, -4670), (-1790,
    6295, 370),
    (4570, 1030, 4585)), 1, 0, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0294 : BasePool := (.leaf ⟨((-3141, 2640, -5112), (-3600,
    -5445, -600),
    (-4488, 2520, 4059)), 0, 3, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0295 : BasePool := (.node gPool5p31_pool31Part0293
    gPool5p31_pool31Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0296 : BasePool := (.leaf ⟨((-315, -4320, 4920), (6432,
    -1125,
    -576), (1224, 4800, 4293)), 0, 3, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0297 : BasePool := (.leaf ⟨((4395, 180, -4860), (2772,
    -5475, 2304),
    (-3996, -3600, -3747)), 0, 3, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0298 : BasePool := (.node gPool5p31_pool31Part0296
    gPool5p31_pool31Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0299 : BasePool := (.node gPool5p31_pool31Part0295
    gPool5p31_pool31Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0300 : BasePool := (.node gPool5p31_pool31Part0292
    gPool5p31_pool31Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0301 : BasePool := (.leaf ⟨((477, -5220, -3936),
    (-4164, -3285, 3852), (-5040, 2220, -3555)), 0, 3, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0302 : BasePool := (.leaf ⟨((-1989, -1248, 6120),
    (-6048, 1989, -1560), (-1560, -6120, -1755)), 0, 4, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0303 : BasePool := (.node gPool5p31_pool31Part0301
    gPool5p31_pool31Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0304 : BasePool := (.leaf ⟨((-6165, -1884,
    1188), (-1980, 6237, -384), (-1020, -720, -6435)), 0, 5, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0305 : BasePool := (.leaf ⟨((2115, 1668, -5976),
    (-1980, 6165, 1020), (5880, 1476, 2493)), 0, 5, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0306 : BasePool := (.node gPool5p31_pool31Part0304
    gPool5p31_pool31Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0307 : BasePool := (.node gPool5p31_pool31Part0303
    gPool5p31_pool31Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0308 : BasePool := (.leaf ⟨((-1511, 4702,
    -4310), (5630, 3065, 1370), (2998, -3386, -4745)), 1, 1, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0309 : BasePool := (.leaf ⟨((599, 6482, 770),
    (5390, -55, -3730), (-3682, 974, -5335)), 1, 1, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0310 : BasePool := (.node gPool5p31_pool31Part0308
    gPool5p31_pool31Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0311 : BasePool := (.leaf ⟨((2039, -5398, 3110),
    (6070, 985, -2270), (1402, 3586, 5305)), 1, 1, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0312 : BasePool := (.leaf ⟨((2951, -5782, -910), (4550,
    1625, 4430), (-3682, -2626, 4745)), 1, 1, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0313 : BasePool := (.node gPool5p31_pool31Part0311
    gPool5p31_pool31Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0314 : BasePool := (.node gPool5p31_pool31Part0310
    gPool5p31_pool31Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0315 : BasePool := (.node gPool5p31_pool31Part0307
    gPool5p31_pool31Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0316 : BasePool := (.node gPool5p31_pool31Part0300
    gPool5p31_pool31Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0317 : BasePool := (.node gPool5p31_pool31Part0285
    gPool5p31_pool31Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0318 : BasePool := (.leaf ⟨((455, -4810, 4430), (-1802,
    -4361, -4550), (6286, -902, -1625)), 1, 1, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0319 : BasePool := (.leaf ⟨((985, -6470, 370), (6218,
    1049,
    1790), (-1826, 82, 6295)), 1, 1, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0320 : BasePool := (.node gPool5p31_pool31Part0318
    gPool5p31_pool31Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0321 : BasePool := (.leaf ⟨((-1625, -6350, 70), (-5998,
    1511, -2170), (2086, -602, -6185)), 1, 1, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0322 : BasePool := (.leaf ⟨((-4265, 1030, 4870), (-2182,
    -6151, -610), (4474, -2018, 4345)), 1, 1, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0323 : BasePool := (.node gPool5p31_pool31Part0321
    gPool5p31_pool31Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0324 : BasePool := (.node gPool5p31_pool31Part0320
    gPool5p31_pool31Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0325 : BasePool := (.leaf ⟨((-2473, 5150, -3214), (-5570,
    -3305, -1010), (-2414, 2350, 5623)), 1, 2, 5,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0326 : BasePool := (.leaf ⟨((1289, -6250, -1498), (3898,
    1975, -4886), (5110, 70, 4105)), 1, 2, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0327 : BasePool := (.node gPool5p31_pool31Part0325
    gPool5p31_pool31Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0328 : BasePool := (.leaf ⟨((-1655, -6230, -1190),
    (-6314,
    1735, -302), (602, 1070, -6439)), 1, 2, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0329 : BasePool := (.leaf ⟨((1111, -6110, 2098), (4702,
    -695, -4514), (4430, 2270, 4265)), 1, 2, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0330 : BasePool := (.node gPool5p31_pool31Part0328
    gPool5p31_pool31Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0331 : BasePool := (.node gPool5p31_pool31Part0327
    gPool5p31_pool31Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0332 : BasePool := (.node gPool5p31_pool31Part0324
    gPool5p31_pool31Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0333 : BasePool := (.leaf ⟨((-2233, 6110, 806), (-5330,
    -2345, 3010), (3094, 370, 5767)), 1,
    2, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0334 : BasePool := (.leaf ⟨((919, 2050, -6158), (1342,
    6025,
    2206), (6350, -1570, 425)), 1, 2, 12,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0335 : BasePool := (.node gPool5p31_pool31Part0333
    gPool5p31_pool31Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0336 : BasePool := (.leaf ⟨((5591, 2150, -2662), (-1238,
    6025, 2266), (3190, -1430, 5545)), 1, 2, 16,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0337 : BasePool := (.leaf ⟨((-5417, -3194, -1850), (-394,
    3767, -5350), (3670, -4310, -3305)), 1, 4, 1,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0338 : BasePool := (.node gPool5p31_pool31Part0336
    gPool5p31_pool31Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0339 : BasePool := (.node gPool5p31_pool31Part0335
    gPool5p31_pool31Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0340 : BasePool := (.leaf ⟨((-985, 4430, 4730), (-5762,
    1591, -2690), (-2966, -4562, 3655)),
    1, 4, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0341 : BasePool := (.leaf ⟨((-2455, 5990, -1030), (-1402,
    -1639, -6190), (-5914, -2098, 1895)), 1,
    4, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0342 : BasePool := (.node gPool5p31_pool31Part0340
    gPool5p31_pool31Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0343 : BasePool := (.leaf ⟨((-1303, 5654, 3050), (4954,
    -1097, 4150), (4090, 3130, -4055)), 1,
    4, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0344 : BasePool := (.leaf ⟨((1415, -6070, 2030), (6278,
    1721, 770), (-1246, 1778, 6185)), 1, 4, 8,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0345 : BasePool := (.node gPool5p31_pool31Part0343
    gPool5p31_pool31Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0346 : BasePool := (.node gPool5p31_pool31Part0342
    gPool5p31_pool31Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0347 : BasePool := (.node gPool5p31_pool31Part0339
    gPool5p31_pool31Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0348 : BasePool := (.node gPool5p31_pool31Part0332
    gPool5p31_pool31Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0349 : BasePool := (.leaf ⟨((-5417, -3494, -1190),
    (-2506,
    5033, -3370),
    (2710, -2330, -5495)), 1, 4, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0350 : BasePool := (.leaf ⟨((2183, 3806, -4870), (-5294,
    3817, 610), (3190,
    3730, 4345)), 1, 4, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0351 : BasePool := (.node gPool5p31_pool31Part0349
    gPool5p31_pool31Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0352 : BasePool := (.leaf ⟨((4375, 2050, -4430), (-1778,
    -4871, -4010),
    (-4546, 3878, -2695)), 1, 4, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0353 : BasePool := (.leaf ⟨((-2665, 5486, 2402), (4430,
    3575, -3250),
    (-4030, 302, -5161)), 1, 6, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0354 : BasePool := (.node gPool5p31_pool31Part0352
    gPool5p31_pool31Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0355 : BasePool := (.node gPool5p31_pool31Part0351
    gPool5p31_pool31Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0356 : BasePool := (.leaf ⟨((505, 6490, -770), (-6490,
    407,
    -826), (-770, 826, 6457)), 1, 6, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0357 : BasePool := (.leaf ⟨((-3625, -5458, 194), (-2350,
    1769, 5858),
    (-4930, 3170, -2935)), 1, 6, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0358 : BasePool := (.node gPool5p31_pool31Part0356
    gPool5p31_pool31Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0359 : BasePool := (.leaf ⟨((1975, 5782, 2374), (-6250,
    1799, 818),
    (70, -2510, 6055)), 1, 6, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0360 : BasePool := (.leaf ⟨((4055, -4930, 1490), (5150,
    3863, -1234), (50,
    1934, 6263)), 1, 6, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0361 : BasePool := (.node gPool5p31_pool31Part0359
    gPool5p31_pool31Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0362 : BasePool := (.node gPool5p31_pool31Part0358
    gPool5p31_pool31Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0363 : BasePool := (.node gPool5p31_pool31Part0355
    gPool5p31_pool31Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0364 : BasePool := (.leaf ⟨((5495, 3254, 1478), (-3370,
    3815,
    4130), (1190, -4222, 4871)), 1, 6, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0365 : BasePool := (.leaf ⟨((215, 4706, -4558), (6530,
    215,
    530), (530,
    -4558, -4681)), 1, 6, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0366 : BasePool := (.node gPool5p31_pool31Part0364
    gPool5p31_pool31Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0367 : BasePool := (.leaf ⟨((-1225, 2954, -5722), (6070,
    -1415, -2030),
    (-2150, -5678, -2471)), 1, 6, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0368 : BasePool := (.leaf ⟨((-2585, 4846, -3578), (3730,
    4345, 3190),
    (4730, -778, -4471)), 1, 6, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0369 : BasePool := (.node gPool5p31_pool31Part0367
    gPool5p31_pool31Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0370 : BasePool := (.node gPool5p31_pool31Part0366
    gPool5p31_pool31Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0371 : BasePool := (.leaf ⟨((-2345, 3010, -5330), (370,
    5767,
    3094), (6110, 806, -2233)), 1, 6, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0372 : BasePool := (.leaf ⟨((-1895, 6190, 1030), (-5090,
    -887, -4034),
    (-3670, -1966, 5063)), 1, 6, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0373 : BasePool := (.node gPool5p31_pool31Part0371
    gPool5p31_pool31Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0374 : BasePool := (.leaf ⟨((-1225, -4438, -4666),
    (-2150,
    4759,
    -3962), (6070, 790, -2345)), 1, 6, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0375 : BasePool := (.leaf ⟨((2855, -5830, -910), (-1030,
    503, -6454),
    (5810, 2954, -697)), 1, 6, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0376 : BasePool := (.node gPool5p31_pool31Part0374
    gPool5p31_pool31Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0377 : BasePool := (.node gPool5p31_pool31Part0373
    gPool5p31_pool31Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0378 : BasePool := (.node gPool5p31_pool31Part0370
    gPool5p31_pool31Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0379 : BasePool := (.node gPool5p31_pool31Part0363
    gPool5p31_pool31Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0380 : BasePool := (.node gPool5p31_pool31Part0348
    gPool5p31_pool31Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0381 : BasePool := (.node gPool5p31_pool31Part0317
    gPool5p31_pool31Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0382 : BasePool := (.leaf ⟨((-1625, 5998, 2086), (6350,
    1511, 602), (70, 2170, -6185)), 1, 6, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0383 : BasePool := (.leaf ⟨((-1225,
    5354, 3578), (-3430, -3625, 4250), (5450, -1078, 3479)), 1, 6, 19, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0384 : BasePool := (.node gPool5p31_pool31Part0382
    gPool5p31_pool31Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0385 : BasePool := (.leaf ⟨((3367,
    4906, 2750), (-1606, -2233, 5950), (5390, -3730, 55)), 2, 1, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0386 : BasePool := (.leaf ⟨((1673, 6314,
    550), (2486, -1177, 5950), (5830, -1310, -2695)), 2, 1, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0387 : BasePool := (.node gPool5p31_pool31Part0385
    gPool5p31_pool31Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0388 : BasePool := (.node gPool5p31_pool31Part0384
    gPool5p31_pool31Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0389 : BasePool := (.leaf ⟨((-569, 3058, -5770), (6530,
    215,
    -530), (-58, -5794, -3065)), 2, 1, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0390 : BasePool := (.leaf ⟨((2743,
    -5726, -1630), (5426, 3143, -1910), (2450, -550, 6055)), 2, 1, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0391 : BasePool := (.node gPool5p31_pool31Part0389
    gPool5p31_pool31Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0392 : BasePool := (.leaf ⟨((3095,
    3110, 4870), (-1318, -4999, 4030), (5626, -2882, -1735)), 2, 1, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0393 : BasePool := (.leaf ⟨((-3977,
    -2186, 4730), (86, -5977, -2690), (5210, -1570, 3655)), 2, 1, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0394 : BasePool := (.node gPool5p31_pool31Part0392
    gPool5p31_pool31Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0395 : BasePool := (.node gPool5p31_pool31Part0391
    gPool5p31_pool31Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0396 : BasePool := (.node gPool5p31_pool31Part0388
    gPool5p31_pool31Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0397 : BasePool := (.leaf ⟨((1927, -4814, 4010), (-4286,
    -4073, -2830), (4570, -1790, -4345)), 2, 1, 19, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0398 : BasePool := (.leaf ⟨((-5063, -4034, -1030), (1966,
    -887, -6190), (3670, -5090, 1895)), 2, 1, 20, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0399 : BasePool := (.node gPool5p31_pool31Part0397
    gPool5p31_pool31Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0400 : BasePool := (.leaf ⟨((3223, 1414, -5530), (4214,
    -4873, 1210), (-3850, -4150, -3305)), 2, 1, 20,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0401 : BasePool := (.leaf ⟨((-3049, -5782, 490), (-490,
    -295, -6530), (5782, -3074, -295)), 2, 1, 20, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0402 : BasePool := (.node gPool5p31_pool31Part0400
    gPool5p31_pool31Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0403 : BasePool := (.node gPool5p31_pool31Part0399
    gPool5p31_pool31Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0404 : BasePool := (.leaf ⟨((313, 2134, -6190), (6134,
    -2263, -470), (-2290, -5770, -2105)), 2, 1,
    20, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0405 : BasePool := (.leaf ⟨((-4345, -3730, 3190), (-4846,
    2585, -3578), (778, -4730, -4471)), 2, 2, 8,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0406 : BasePool := (.node gPool5p31_pool31Part0404
    gPool5p31_pool31Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0407 : BasePool := (.leaf ⟨((-1673, 5830, 2486), (-550,
    -2695, 5950), (6314, 1310, 1177)), 2, 2, 9,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0408 : BasePool := (.leaf ⟨((-3017, 5650, 1394), (-5390,
    -3305, 1730), (2194, -350, 6167)), 2, 2, 12,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0409 : BasePool := (.node gPool5p31_pool31Part0407
    gPool5p31_pool31Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0410 : BasePool := (.node gPool5p31_pool31Part0406
    gPool5p31_pool31Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0411 : BasePool := (.node gPool5p31_pool31Part0403
    gPool5p31_pool31Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0412 : BasePool := (.node gPool5p31_pool31Part0396
    gPool5p31_pool31Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0413 : BasePool := (.leaf ⟨((-5753, -3110, 446), (-3050,
    5305, -2350), (754,
    -2270, -6103)), 2, 2, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0414 : BasePool := (.leaf ⟨((2137, 2350, -5734), (2350,
    5305, 3050), (5734, -3050,
    887)), 2, 2, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0415 : BasePool := (.node gPool5p31_pool31Part0413
    gPool5p31_pool31Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0416 : BasePool := (.leaf ⟨((-7, 6110, 2374), (-6430,
    455,
    -1190), (-1274, -2330,
    5993)), 2, 2, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0417 : BasePool := (.leaf ⟨((3481, 370, -5542), (-5458,
    -985, -3494), (-1030, 6470, -215)),
    2, 2, 20, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0418 : BasePool := (.node gPool5p31_pool31Part0416
    gPool5p31_pool31Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0419 : BasePool := (.node gPool5p31_pool31Part0415
    gPool5p31_pool31Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0420 : BasePool := (.leaf ⟨((695, 6470, 790), (-3526,
    -295,
    5518), (5482, -1010,
    3449)), 2, 3, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0421 : BasePool := (.leaf ⟨((3479, -610, -5522), (2978,
    5705, 1246), (4690, -3170, 3305)),
    2, 3, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0422 : BasePool := (.node gPool5p31_pool31Part0420
    gPool5p31_pool31Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0423 : BasePool := (.leaf ⟨((-1895, -1430, 6110), (-6266,
    775, -1762), (-338, -6350,
    -1591)), 2, 3, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0424 : BasePool := (.leaf ⟨((887, -6250, -1766), (6470,
    695,
    790), (-566, -1850, 6263)), 2,
    3, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0425 : BasePool := (.node gPool5p31_pool31Part0423
    gPool5p31_pool31Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0426 : BasePool := (.node gPool5p31_pool31Part0422
    gPool5p31_pool31Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0427 : BasePool := (.node gPool5p31_pool31Part0419
    gPool5p31_pool31Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0428 : BasePool := (.leaf ⟨((-1111, 6110, 2098), (4702,
    -695, 4514), (4430,
    2270, -4265)), 2, 3, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0429 : BasePool := (.leaf ⟨((-887, -6470, 566), (-6250,
    695,
    -1850), (1766, -790,
    -6263)), 2, 3, 19, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0430 : BasePool := (.node gPool5p31_pool31Part0428
    gPool5p31_pool31Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0431 : BasePool := (.leaf ⟨((-4583, 394, 4670), (-4394,
    -2633, -4090), (1630,
    -5990, 2105)), 2, 4, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0432 : BasePool := (.leaf ⟨((3415, -4970, 2570), (2918,
    4151, 4150), (-4774, -1018,
    4375)), 2, 4, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0433 : BasePool := (.node gPool5p31_pool31Part0431
    gPool5p31_pool31Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0434 : BasePool := (.node gPool5p31_pool31Part0430
    gPool5p31_pool31Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0435 : BasePool := (.leaf ⟨((-905, -6410, -1030), (6278,
    -1129, 1510),
    (-1654, -778, 6295)), 2, 4, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0436 : BasePool := (.leaf ⟨((3865, 1930, -4930), (-58,
    6119,
    2350), (5294,
    -1342, 3625)), 2, 4, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0437 : BasePool := (.node gPool5p31_pool31Part0435
    gPool5p31_pool31Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0438 : BasePool := (.leaf ⟨((2935, 4570, -3670), (422,
    3929,
    5230), (5846,
    -2578, 1465)), 2, 4, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0439 : BasePool := (.leaf ⟨((-4073, -686, 5090), (4514,
    -3577, 3130), (2450, 5450,
    2695)), 2, 4, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0440 : BasePool := (.node gPool5p31_pool31Part0438
    gPool5p31_pool31Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0441 : BasePool := (.node gPool5p31_pool31Part0437
    gPool5p31_pool31Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0442 : BasePool := (.node gPool5p31_pool31Part0434
    gPool5p31_pool31Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0443 : BasePool := (.node gPool5p31_pool31Part0427
    gPool5p31_pool31Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0444 : BasePool := (.node gPool5p31_pool31Part0412
    gPool5p31_pool31Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0445 : BasePool := (.leaf ⟨((5401, 3682, -490),
    (3710, -5305, 1030), (182, -1126, -6455)), 2, 4, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0446 : BasePool := (.leaf ⟨((-2681, 4858, -3490),
    (-1210, 3305, 5530), (5858, 2906, -455)), 2, 4, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0447 : BasePool := (.node gPool5p31_pool31Part0445
    gPool5p31_pool31Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0448 : BasePool := (.leaf ⟨((-2407, -574, 6070),
    (-3326, 5593, -790), (-5110, -3370, -2345)), 2, 4, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0449 : BasePool := (.leaf ⟨((-4249, 4682, -1730),
    (-3370, -1015, 5530), (3682, 4474, 3065)), 2, 4, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0450 : BasePool := (.node gPool5p31_pool31Part0448
    gPool5p31_pool31Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0451 : BasePool := (.node gPool5p31_pool31Part0447
    gPool5p31_pool31Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0452 : BasePool := (.leaf ⟨((3143,
    5726, 550), (-5426, 2743, 2450), (1910, -1630, 6055)), 2, 4, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0453 : BasePool := (.leaf ⟨((295, 6406,
    1358), (-4570, 1175, -4550), (-4690, -742, 4519)), 2, 5, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0454 : BasePool := (.node gPool5p31_pool31Part0452
    gPool5p31_pool31Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0455 : BasePool := (.leaf ⟨((-3305, -590,
    5630), (5150, 2393, 3274), (-2350, 6074, -743)), 2, 5, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0456 : BasePool := (.leaf ⟨((-55, 5090, -4130),
    (-2750, -3767, -4606), (-5950, 1694, 2167)), 2, 5, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0457 : BasePool := (.node gPool5p31_pool31Part0455
    gPool5p31_pool31Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0458 : BasePool := (.node gPool5p31_pool31Part0454
    gPool5p31_pool31Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0459 : BasePool := (.node gPool5p31_pool31Part0451
    gPool5p31_pool31Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0460 : BasePool := (.leaf ⟨((-5255, -470, 3890), (-1930,
    -5353, -3254), (3410, -3754, 4153)), 2, 5, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0461 : BasePool := (.leaf ⟨((2855, -5830, 910), (-1030,
    503,
    6454), (-5810, -2954, -697)), 2, 5, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0462 : BasePool := (.node gPool5p31_pool31Part0460
    gPool5p31_pool31Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0463 : BasePool := (.leaf ⟨((-1895, 4030, -4810), (-4030,
    -4633, -2294), (-4810, 2294, 3817)), 2, 5, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0464 : BasePool := (.leaf ⟨((455, 2906, -5858), (-5530,
    3305, 1210), (3490, 4858, 2681)), 2, 6, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0465 : BasePool := (.node gPool5p31_pool31Part0463
    gPool5p31_pool31Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0466 : BasePool := (.node gPool5p31_pool31Part0462
    gPool5p31_pool31Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0467 : BasePool := (.leaf ⟨((2855, 4226, -4118), (4030,
    1945, 4790), (4310, -4618, -1751)), 2, 6, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0468 : BasePool := (.leaf ⟨((-1225, -5722, -2954),
    (-2150,
    -2471, 5678), (-6070, 2030, -1415)), 2, 6, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0469 : BasePool := (.node gPool5p31_pool31Part0467
    gPool5p31_pool31Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0470 : BasePool := (.leaf ⟨((-2695, 5450, -2450), (-3130,
    -3577, -4514), (-5090, -686, 4073)), 2, 6, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0471 : BasePool := (.leaf ⟨((-2105, 2290, -5770), (-6190,
    -313, 2134), (470, 6134, 2263)), 2, 6, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0472 : BasePool := (.node gPool5p31_pool31Part0470
    gPool5p31_pool31Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0473 : BasePool := (.node gPool5p31_pool31Part0469
    gPool5p31_pool31Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0474 : BasePool := (.node gPool5p31_pool31Part0466
    gPool5p31_pool31Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0475 : BasePool := (.node gPool5p31_pool31Part0459
    gPool5p31_pool31Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0476 : BasePool := (.leaf ⟨((1399, 4382, -4670), (-6110,
    2345, 370), (1918, 4274,
    4585)), 3, 1, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0477 : BasePool := (.leaf ⟨((4697, 4546, -490), (146,
    553,
    6530), (4570, -4690, 295)), 3,
    1, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0478 : BasePool := (.node gPool5p31_pool31Part0476
    gPool5p31_pool31Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0479 : BasePool := (.leaf ⟨((775, 6350, -1430), (-5522,
    -121, -3530), (-3446, 1622, 5335)), 3,
    1, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0480 : BasePool := (.leaf ⟨((-55, -1370, 6410), (1594,
    6215,
    1342), (-6358, 1570, 281)), 3, 2, 7,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0481 : BasePool := (.node gPool5p31_pool31Part0479
    gPool5p31_pool31Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0482 : BasePool := (.node gPool5p31_pool31Part0478
    gPool5p31_pool31Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0483 : BasePool := (.leaf ⟨((2407, -2350, 5626), (-530,
    5945, 2710), (-6074, -1450, 1993)),
    3, 2, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0484 : BasePool := (.leaf ⟨((-2263, 5770, -2134), (470,
    -2105, -6190), (-6134, -2290, 313)), 3, 2,
    9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0485 : BasePool := (.node gPool5p31_pool31Part0483
    gPool5p31_pool31Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0486 : BasePool := (.leaf ⟨((3929, 4990, 1622), (-622,
    2455,
    -6046), (-5210, 3470, 1945)), 3, 2,
    11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0487 : BasePool := (.leaf ⟨((7, 4970, -4274), (-4150,
    -3305,
    -3850), (-5074, 2710, 3143)), 3, 2, 20,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0488 : BasePool := (.node gPool5p31_pool31Part0486
    gPool5p31_pool31Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0489 : BasePool := (.node gPool5p31_pool31Part0485
    gPool5p31_pool31Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0490 : BasePool := (.node gPool5p31_pool31Part0482
    gPool5p31_pool31Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0491 : BasePool := (.leaf ⟨((2935, -5770, 1030), (-2074,
    55,
    6218), (-5482, -3110,
    -1801)), 3, 2, 20, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0492 : BasePool := (.leaf ⟨((-5767, -3110, 194), (-250,
    55,
    -6550), (3106, -5770, -167)),
    3, 2, 20, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0493 : BasePool := (.node gPool5p31_pool31Part0491
    gPool5p31_pool31Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0494 : BasePool := (.leaf ⟨((-3001, 5770, 818), (-4682,
    -2935, 3526), (3470, 1030, 5465)),
    3, 3, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0495 : BasePool := (.leaf ⟨((4249, 2390, -4382), (118,
    5705,
    3226), (4990, -2170, 3655)), 3, 3, 6,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0496 : BasePool := (.node gPool5p31_pool31Part0494
    gPool5p31_pool31Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0497 : BasePool := (.node gPool5p31_pool31Part0493
    gPool5p31_pool31Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0498 : BasePool := (.leaf ⟨((-407, -6490, 826), (6490,
    -505,
    -770), (826, 770, 6457)), 3, 3,
    8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0499 : BasePool := (.leaf ⟨((743, -5630, -3274), (-2350,
    -3305, 5150), (-6074, 590, -2393)), 3, 3, 12,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0500 : BasePool := (.node gPool5p31_pool31Part0498
    gPool5p31_pool31Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0501 : BasePool := (.leaf ⟨((-5735, 530, 3130), (2434,
    -3415, 5038), (2038, 5570, 2791)), 3, 3, 16,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0502 : BasePool := (.leaf ⟨((-41, 6230, 2038), (-6538,
    -185,
    434), (470, -2030, 6215)), 3, 3, 20,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0503 : BasePool := (.node gPool5p31_pool31Part0501
    gPool5p31_pool31Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0504 : BasePool := (.node gPool5p31_pool31Part0500
    gPool5p31_pool31Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0505 : BasePool := (.node gPool5p31_pool31Part0497
    gPool5p31_pool31Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0506 : BasePool := (.node gPool5p31_pool31Part0490
    gPool5p31_pool31Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0507 : BasePool := (.node gPool5p31_pool31Part0475
    gPool5p31_pool31Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0508 : BasePool := (.node gPool5p31_pool31Part0444
    gPool5p31_pool31Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0509 : BasePool := (.node gPool5p31_pool31Part0381
    gPool5p31_pool31Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p31_pool31Part0510 : BasePool := (.node gPool5p31_pool31Part0254
    gPool5p31_pool31Part0509)

/-- Generated certificate root. -/
noncomputable def pool31 : BasePool := gPool5p31_pool31Part0510

theorem pool31_ok : poolValid 19 23 dirs19 dirs23 pool31 = true := by
  decide +kernel

end Sun273568.Quad.Geo5
