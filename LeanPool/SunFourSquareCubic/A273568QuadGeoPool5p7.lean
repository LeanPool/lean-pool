/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable5

/-! # Quad Geo Pool5p7 -/

@[expose] public section

namespace Sun273568.Quad.Geo5
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool7` for the quad geo pool5p7 case. -/
noncomputable abbrev gPool5p7_pool7_part_0000 : BasePool := (.leaf ⟨((3555, -2220, 5040), (3852,
    -3285, -4164), (3936, 5220, -477)), 0, 2, 19, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0001 : BasePool := (.leaf ⟨((-6237, 1680, 1116), (-2016,
    -5085,
    -3612), (-60, -3780, 5355)), 0, 3, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0002 : BasePool := (.node gPool5p7_pool7_part_0000
    gPool5p7_pool7_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0003 : BasePool := (.leaf ⟨((3051, 5340, -2268), (5220,
    -3645,
    -1560), (-2532, -1080, -5949)), 0, 3, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0004 : BasePool := (.leaf ⟨((-315, 4320, 4920), (-6432,
    -1125,
    576), (1224, -4800, 4293)), 0, 3, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0005 : BasePool := (.node gPool5p7_pool7_part_0003
    gPool5p7_pool7_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0006 : BasePool := (.node gPool5p7_pool7_part_0002
    gPool5p7_pool7_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0007 : BasePool := (.leaf ⟨((2205, -2880, 5460),
    (5232, -2205, -3276), (3276, 5460, 1557)), 0, 3, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0008 : BasePool := (.leaf ⟨((3909, -1512, -5040),
    (1512, -5691, 2880), (-5040, -2880, -3045)), 0, 4, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0009 : BasePool := (.node gPool5p7_pool7_part_0007
    gPool5p7_pool7_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0010 : BasePool := (.leaf ⟨((-2085, -6120,
    1080), (-5544, 1317, -3240), (2808, -1944, -5595)), 0, 4, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0011 : BasePool := (.leaf ⟨((-453, 2304,
    6120), (5760, 3045, -720), (-3096, 5328, -2235)), 0, 4, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0012 : BasePool := (.node gPool5p7_pool7_part_0010
    gPool5p7_pool7_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0013 : BasePool := (.node gPool5p7_pool7_part_0009
    gPool5p7_pool7_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0014 : BasePool := (.node gPool5p7_pool7_part_0006
    gPool5p7_pool7_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0015 : BasePool := (.leaf ⟨((-2205, -1236, -6048), (-5940,
    -1323, 2436), (-1680, 6300, -675)), 0, 5, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0016 : BasePool := (.leaf ⟨((315, 6432, -1224), (-4320,
    1125,
    4800), (4920, 576, 4293)), 0, 5, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0017 : BasePool := (.node gPool5p7_pool7_part_0015
    gPool5p7_pool7_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0018 : BasePool := (.leaf ⟨((-195, -1800, 6300), (6120,
    -2301,
    -468), (2340, 5868, 1749)), 0, 5, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0019 : BasePool := (.leaf ⟨((-315, 6408, 1344), (5880,
    -315,
    2880), (2880, 1344, -5733)), 0, 5, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0020 : BasePool := (.node gPool5p7_pool7_part_0018
    gPool5p7_pool7_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0021 : BasePool := (.node gPool5p7_pool7_part_0017
    gPool5p7_pool7_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0022 : BasePool := (.leaf ⟨((195, -6300, -1800), (-5220,
    939,
    -3852), (3960, 1548, -4989)), 0, 6, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0023 : BasePool := (.leaf ⟨((315, -6432, -1224), (4320,
    1125,
    -4800), (4920, -576, 4293)), 0, 6, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0024 : BasePool := (.node gPool5p7_pool7_part_0022
    gPool5p7_pool7_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0025 : BasePool := (.leaf ⟨((5205, -2268, -3276), (3780,
    4515,
    2880), (1260, -4176, 4893)), 0, 6, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0026 : BasePool := (.leaf ⟨((3555, 3936, 3852), (-5040,
    477,
    4164), (2220, -5220, 3285)), 0, 6, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0027 : BasePool := (.node gPool5p7_pool7_part_0025
    gPool5p7_pool7_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0028 : BasePool := (.node gPool5p7_pool7_part_0024
    gPool5p7_pool7_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0029 : BasePool := (.node gPool5p7_pool7_part_0021
    gPool5p7_pool7_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0030 : BasePool := (.node gPool5p7_pool7_part_0014
    gPool5p7_pool7_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0031 : BasePool := (.leaf ⟨((4055, 1490, -4930), (-4958,
    -569,
    -4250), (-1394, 6358, 775)),
    1, 1, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0032 : BasePool := (.leaf ⟨((5705, -610, 3170), (2978,
    3479,
    -4690), (-1246, 5522, 3305)), 1, 1,
    15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0033 : BasePool := (.node gPool5p7_pool7_part_0031
    gPool5p7_pool7_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0034 : BasePool := (.leaf ⟨((3223, 5530, 1414), (-3850,
    3305,
    -4150), (-4214, 1210, 4873)), 1, 2,
    18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0035 : BasePool := (.leaf ⟨((-1799, -818, 6250), (-2510,
    6055,
    70), (-5782, -2374, -1975)), 1, 4, 9,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0036 : BasePool := (.node gPool5p7_pool7_part_0034
    gPool5p7_pool7_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0037 : BasePool := (.node gPool5p7_pool7_part_0033
    gPool5p7_pool7_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0038 : BasePool := (.leaf ⟨((-3095, 1318, 5626), (3110,
    -4999,
    2882), (4870, 4030, 1735)), 1,
    6, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0039 : BasePool := (.leaf ⟨((1625, -2626, -5782), (4430,
    4745,
    -910), (4550, -3682, 2951)), 1, 6, 15,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0040 : BasePool := (.node gPool5p7_pool7_part_0038
    gPool5p7_pool7_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0041 : BasePool := (.leaf ⟨((-4327, -4486, -2030), (4886,
    -3577, -2510), (610, -3170, 5705)), 2, 1,
    19, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0042 : BasePool := (.leaf ⟨((-569, 5770, -3058), (-58,
    3065,
    5794), (6530, 530, -215)), 2, 3, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0043 : BasePool := (.node gPool5p7_pool7_part_0041
    gPool5p7_pool7_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0044 : BasePool := (.node gPool5p7_pool7_part_0040
    gPool5p7_pool7_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0045 : BasePool := (.node gPool5p7_pool7_part_0037
    gPool5p7_pool7_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0046 : BasePool := (.leaf ⟨((-6377, 1030, -1114), (550,
    6055,
    2450), (1414, 2290, -5977)),
    2, 3, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0047 : BasePool := (.leaf ⟨((6361, 1030, 1202), (202,
    -5465,
    3614), (1570, -3470, -5335)), 2, 3, 7,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0048 : BasePool := (.node gPool5p7_pool7_part_0046
    gPool5p7_pool7_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0049 : BasePool := (.leaf ⟨((-1303, 5654, -3050), (4954,
    -1097, -4150), (-4090, -3130, -4055)), 2,
    4, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0050 : BasePool := (.leaf ⟨((5641, 1162, -3130), (-70,
    6185,
    2170), (3338, -1834, 5335)), 2, 4, 18,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0051 : BasePool := (.node gPool5p7_pool7_part_0049
    gPool5p7_pool7_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0052 : BasePool := (.node gPool5p7_pool7_part_0048
    gPool5p7_pool7_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0053 : BasePool := (.leaf ⟨((-4345, -3190, 3730), (4870,
    -2183, 3806), (-610, 5294, 3817)),
    2, 5, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0054 : BasePool := (.leaf ⟨((2695, 550, -5950), (-5830,
    1673,
    -2486), (1310, 6314, 1177)), 2, 5, 3,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0055 : BasePool := (.node gPool5p7_pool7_part_0053
    gPool5p7_pool7_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0056 : BasePool := (.leaf ⟨((425, 5066, 4138), (1930, 3865,
    -4930), (-6250, 1538, -1241)), 2, 5, 7,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0057 : BasePool := (.leaf ⟨((-1625, 3682, 5174), (6350,
    1001,
    1282), (-70, 5330, -3815)), 2, 6, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0058 : BasePool := (.node gPool5p7_pool7_part_0056
    gPool5p7_pool7_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0059 : BasePool := (.node gPool5p7_pool7_part_0055
    gPool5p7_pool7_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0060 : BasePool := (.node gPool5p7_pool7_part_0052
    gPool5p7_pool7_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0061 : BasePool := (.node gPool5p7_pool7_part_0045
    gPool5p7_pool7_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0062 : BasePool := (.node gPool5p7_pool7_part_0030
    gPool5p7_pool7_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0063 : BasePool := (.leaf ⟨((55, 250, -6550), (3110, -5767,
    -194), (-5770,
    -3106, -167)), 2, 6, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0064 : BasePool := (.leaf ⟨((-953, 446, -6470), (4846,
    -4297,
    -1010), (-4310,
    -4930, 295)), 3, 1, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0065 : BasePool := (.node gPool5p7_pool7_part_0063
    gPool5p7_pool7_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0066 : BasePool := (.leaf ⟨((2519, -4958, 3470), (6050,
    1975,
    -1570), (142,
    3806, 5335)), 3, 1, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0067 : BasePool := (.leaf ⟨((-3415, -2570, 4970), (4774,
    -4375, 1018), (2918, 4150,
    4151)), 3, 3, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0068 : BasePool := (.node gPool5p7_pool7_part_0066
    gPool5p7_pool7_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0069 : BasePool := (.node gPool5p7_pool7_part_0065
    gPool5p7_pool7_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0070 : BasePool := (.leaf ⟨((3305, 1210, -5530), (-4858,
    -2681, -3490),
    (-2906, 5858, -455)), 3, 4, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0071 : BasePool := (.leaf ⟨((-121, -5522, 3530), (6350,
    775,
    1430), (-1622,
    3446, 5335)), 3, 4, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0072 : BasePool := (.node gPool5p7_pool7_part_0070
    gPool5p7_pool7_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0073 : BasePool := (.leaf ⟨((-2471, 5678, -2150), (-2030,
    1415, 6070), (5722,
    2954, 1225)), 3, 4, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0074 : BasePool := (.leaf ⟨((-5545, 3058, 1694), (-3410,
    -5431, -1358), (770, -2030,
    6185)), 3, 5, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0075 : BasePool := (.node gPool5p7_pool7_part_0073
    gPool5p7_pool7_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0076 : BasePool := (.node gPool5p7_pool7_part_0072
    gPool5p7_pool7_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0077 : BasePool := (.node gPool5p7_pool7_part_0069
    gPool5p7_pool7_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0078 : BasePool := (.leaf ⟨((-5815, 3022, 146), (2830,
    5321,
    2578),
    (1070, 2350, -6025)), 3, 5, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0079 : BasePool := (.leaf ⟨((-2695, 826, 5918), (3130,
    -5335,
    2170), (5090,
    3718, 1799)), 3, 5, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0080 : BasePool := (.node gPool5p7_pool7_part_0078
    gPool5p7_pool7_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0081 : BasePool := (.leaf ⟨((-5945, 530, 2710), (2350,
    -2407,
    5626), (1450,
    6074, 1993)), 3, 6, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0082 : BasePool := (.leaf ⟨((-4345, -4262, -2434), (4790,
    -4391, -862), (-1070,
    -2350, 6025)), 3, 6, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0083 : BasePool := (.node gPool5p7_pool7_part_0081
    gPool5p7_pool7_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0084 : BasePool := (.node gPool5p7_pool7_part_0080
    gPool5p7_pool7_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0085 : BasePool := (.leaf ⟨((2455, 3470, 4990), (2290,
    4457,
    -4226),
    (-5630, 3326, 457)), 3, 6, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0086 : BasePool := (.leaf ⟨((4345, 4010, -2830), (-2998,
    5161,
    2710), (3886,
    -502, 5255)), 4, 1, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0087 : BasePool := (.node gPool5p7_pool7_part_0085
    gPool5p7_pool7_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0088 : BasePool := (.leaf ⟨((1225, 350, -6430), (6418,
    -601,
    1190), (-526,
    -6518, -455)), 4, 1, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0089 : BasePool := (.leaf ⟨((1687, -6334, 50), (-5134,
    -1337,
    3850), (-3710, -1030,
    -5305)), 4, 1, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0090 : BasePool := (.node gPool5p7_pool7_part_0088
    gPool5p7_pool7_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0091 : BasePool := (.node gPool5p7_pool7_part_0087
    gPool5p7_pool7_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0092 : BasePool := (.node gPool5p7_pool7_part_0084
    gPool5p7_pool7_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0093 : BasePool := (.node gPool5p7_pool7_part_0077
    gPool5p7_pool7_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0094 : BasePool := (.leaf ⟨((-5335, -1430, -3530),
    (-3446, -775, 5522), (-1622, 6350, -121)), 4, 2, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0095 : BasePool := (.leaf ⟨((4249, -4990, -118), (4382,
    3655, 3226), (-2390, -2170, 5705)), 4, 2, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0096 : BasePool := (.node gPool5p7_pool7_part_0094
    gPool5p7_pool7_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0097 : BasePool := (.leaf ⟨((-6215, 1370, -1570),
    (-1594, 55, 6358), (1342, 6410, 281)), 4, 2, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0098 : BasePool := (.leaf ⟨((1687, 50, -6334), (-3710,
    -5305, -1030), (-5134, 3850, -1337)), 4, 2, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0099 : BasePool := (.node gPool5p7_pool7_part_0097
    gPool5p7_pool7_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0100 : BasePool := (.node gPool5p7_pool7_part_0096
    gPool5p7_pool7_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0101 : BasePool := (.leaf ⟨((-7, 4150,
    5074), (4970, -3305, 2710), (4274, 3850, -3143)), 4, 2, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0102 : BasePool := (.leaf ⟨((2345, 370, -6110),
    (-4274, -4585, -1918), (-4382, 4670, -1399)), 4, 3, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0103 : BasePool := (.node gPool5p7_pool7_part_0101
    gPool5p7_pool7_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0104 : BasePool := (.leaf ⟨((2455, 1934,
    5762), (5630, -3065, -1370), (2290, 5462, -2809)), 4, 5, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0105 : BasePool := (.leaf ⟨((-3065, -4474,
    -3682), (5530, -1015, -3370), (1730, -4682, 4249)), 4, 5, 19, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0106 : BasePool := (.node gPool5p7_pool7_part_0104
    gPool5p7_pool7_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0107 : BasePool := (.node gPool5p7_pool7_part_0103
    gPool5p7_pool7_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0108 : BasePool := (.node gPool5p7_pool7_part_0100
    gPool5p7_pool7_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0109 : BasePool := (.leaf ⟨((4265, 2182, 4474), (1030,
    -6151,
    2018), (4870, -610, -4345)), 4, 6, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0110 : BasePool := (.leaf ⟨((-4825, -2378, -3746), (250,
    -5671, 3278), (-4430, 2270, 4265)), 4, 6, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0111 : BasePool := (.node gPool5p7_pool7_part_0109
    gPool5p7_pool7_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0112 : BasePool := (.leaf ⟨((4105, 4970, 1190), (-4970,
    3527,
    2414), (1190, -2414, 5977)), 4, 6, 19, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0113 : BasePool := (.leaf ⟨((805, -6440, 920), (-920, 805,
    6440), (-6440, -920, -805)), 2, 0, 19, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0114 : BasePool := (.node gPool5p7_pool7_part_0112
    gPool5p7_pool7_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0115 : BasePool := (.node gPool5p7_pool7_part_0111
    gPool5p7_pool7_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0116 : BasePool := (.leaf ⟨((-5175, 2070, 3450), (414,
    5865,
    -2898), (-4002, -2070, -4761)), 0, 2, 19, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0117 : BasePool := (.leaf ⟨((-3591, 1938, 5130), (3762,
    -3591,
    3990), (3990, 5130, 855)), 0, 4, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0118 : BasePool := (.node gPool5p7_pool7_part_0116
    gPool5p7_pool7_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0119 : BasePool := (.leaf ⟨((-475, -5320, 3800), (-3800,
    3325,
    4180), (-5320, -1900, -3325)), 1, 0, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0120 : BasePool := (.leaf ⟨((-1881, -342, 6270), (6042,
    -1881,
    1710), (1710, 6270, 855)), 0, 4, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0121 : BasePool := (.node gPool5p7_pool7_part_0119
    gPool5p7_pool7_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0122 : BasePool := (.node gPool5p7_pool7_part_0118
    gPool5p7_pool7_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0123 : BasePool := (.node gPool5p7_pool7_part_0115
    gPool5p7_pool7_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0124 : BasePool := (.node gPool5p7_pool7_part_0108
    gPool5p7_pool7_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0125 : BasePool := (.node gPool5p7_pool7_part_0093
    gPool5p7_pool7_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0126 : BasePool := (.node gPool5p7_pool7_part_0062
    gPool5p7_pool7_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0127 : BasePool := (.leaf ⟨((-5175, -2070, -3450), (-3726,
    345, 5382), (-1518,
    6210, -1449)), 0, 2, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0128 : BasePool := (.leaf ⟨((1125, 4800, -4320), (4800,
    -3555,
    -2700), (-4320,
    -2700, -4125)), 0, 0, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0129 : BasePool := (.node gPool5p7_pool7_part_0127
    gPool5p7_pool7_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0130 : BasePool := (.leaf ⟨((-4617, 3990, 2394), (-2394,
    855,
    -6042),
    (-3990, -5130, 855)), 0, 2, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0131 : BasePool := (.leaf ⟨((765, 6420, 1080), (2220, 765,
    -6120), (-6120,
    1080, -2085)), 0, 0, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0132 : BasePool := (.node gPool5p7_pool7_part_0130
    gPool5p7_pool7_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0133 : BasePool := (.node gPool5p7_pool7_part_0129
    gPool5p7_pool7_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0134 : BasePool := (.leaf ⟨((-299, 2668, -5980), (6532,
    -299,
    -460), (-460, -5980, -2645)), 2, 1, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0135 : BasePool := (.leaf ⟨((-3515, 4408, -3344), (5320,
    3781,
    -608),
    (1520, -3040, -5605)), 1, 6, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0136 : BasePool := (.node gPool5p7_pool7_part_0134
    gPool5p7_pool7_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0137 : BasePool := (.leaf ⟨((-2875, 5888, 184), (3680,
    1955,
    -5060),
    (-4600, -2116, -4163)), 2, 5, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0138 : BasePool := (.leaf ⟨((-3325, -4180, 3800), (-3116,
    5035, 2812),
    (-4712, -380, -4541)), 1, 2, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0139 : BasePool := (.node gPool5p7_pool7_part_0137
    gPool5p7_pool7_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0140 : BasePool := (.node gPool5p7_pool7_part_0136
    gPool5p7_pool7_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0141 : BasePool := (.node gPool5p7_pool7_part_0133
    gPool5p7_pool7_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0142 : BasePool := (.leaf ⟨((-1955, 5060, 3680),
    (-2116, -4163, 4600), (5888, 184, 2875)), 4, 1, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0143 : BasePool := (.leaf ⟨((3971, -4940, -1672), (3572,
    1045, 5396), (-3800, -4180, 3325)), 3, 2, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0144 : BasePool := (.node gPool5p7_pool7_part_0142
    gPool5p7_pool7_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0145 : BasePool := (.leaf ⟨((-2855, -2770, 5210),
    (-1030, -5465, -3470), (5810, -2330, 1945)), 4, 0, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0146 : BasePool := (.leaf ⟨((6055, 770, 2390), (70,
    6185, -2170), (-2510, 2030, 5705)), 4, 0, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0147 : BasePool := (.node gPool5p7_pool7_part_0145
    gPool5p7_pool7_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0148 : BasePool := (.node gPool5p7_pool7_part_0144
    gPool5p7_pool7_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0149 : BasePool := (.leaf ⟨((6075, -1680,
    1800), (2448, 4635, -3936), (-264, 4320, 4923)), 0, 2, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0150 : BasePool := (.leaf ⟨((-6165, -1980, -1020),
    (1884, -6237, 720), (-1188, 384, 6435)), 0, 4, 19, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0151 : BasePool := (.node gPool5p7_pool7_part_0149
    gPool5p7_pool7_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0152 : BasePool := (.leaf ⟨((-6165, -1188, 1884),
    (-1020, 6435, 720), (-1980, 384, -6237)), 0, 6, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0153 : BasePool := (.leaf ⟨((195, 1800, -6300), (1800,
    -6075, -1680), (-6300, -1680, -675)), 0, 0, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0154 : BasePool := (.node gPool5p7_pool7_part_0152
    gPool5p7_pool7_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0155 : BasePool := (.node gPool5p7_pool7_part_0151
    gPool5p7_pool7_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0156 : BasePool := (.node gPool5p7_pool7_part_0148
    gPool5p7_pool7_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0157 : BasePool := (.node gPool5p7_pool7_part_0141
    gPool5p7_pool7_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0158 : BasePool := (.leaf ⟨((-3325, -1900, -5320), (532,
    -6251, 1900), (-5624, 532, 3325)), 1, 4, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0159 : BasePool := (.leaf ⟨((-5795, -1520, 2660), (-3040,
    2147, -5396), (380, -6004, -2603)), 2, 6, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0160 : BasePool := (.node gPool5p7_pool7_part_0158
    gPool5p7_pool7_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0161 : BasePool := (.leaf ⟨((3305, -4970, 2710), (5570,
    3415,
    -530), (-1010, 2570, 5945)), 4, 0, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0162 : BasePool := (.leaf ⟨((3627, 36, 5460), (1020, 6435,
    -720), (-5364, 1248, 3555)), 0, 1, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0163 : BasePool := (.node gPool5p7_pool7_part_0161
    gPool5p7_pool7_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0164 : BasePool := (.node gPool5p7_pool7_part_0160
    gPool5p7_pool7_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0165 : BasePool := (.leaf ⟨((4515, 4320, -1980), (-4752,
    4125,
    -1836), (36, 2700, 5973)), 0, 2, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0166 : BasePool := (.leaf ⟨((-6147, -2004, -1080), (1260,
    -405, -6420), (1896, -6228, 765)), 0, 4, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0167 : BasePool := (.node gPool5p7_pool7_part_0165
    gPool5p7_pool7_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0168 : BasePool := (.leaf ⟨((-4395, -4716, -1188), (3060,
    -1437, -5616), (3780, -4320, 3165)), 0, 5, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0169 : BasePool := (.leaf ⟨((-3415, 530, 5570), (5518,
    1399,
    3250), (-926, 6382, -1175)), 1, 1, 19, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0170 : BasePool := (.node gPool5p7_pool7_part_0168
    gPool5p7_pool7_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0171 : BasePool := (.node gPool5p7_pool7_part_0167
    gPool5p7_pool7_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0172 : BasePool := (.node gPool5p7_pool7_part_0164
    gPool5p7_pool7_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0173 : BasePool := (.leaf ⟨((-4361, -902, 4810), (-4550,
    -1625, -4430), (1802, -6286, 455)), 1, 4,
    7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0174 : BasePool := (.leaf ⟨((4391, 530, -4838), (-2638,
    5735,
    -1766), (4090, 3130, 4055)), 2, 3, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0175 : BasePool := (.node gPool5p7_pool7_part_0173
    gPool5p7_pool7_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0176 : BasePool := (.leaf ⟨((6551, -70, -218), (-218,
    -3815,
    -5326), (-70, 5330, -3815)), 2, 3, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0177 : BasePool := (.leaf ⟨((-6263, 1790, -734), (-1730,
    -6295, -590), (-866, -370, 6487)), 3, 2, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0178 : BasePool := (.node gPool5p7_pool7_part_0176
    gPool5p7_pool7_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0179 : BasePool := (.node gPool5p7_pool7_part_0175
    gPool5p7_pool7_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0180 : BasePool := (.leaf ⟨((-1063, 6250, -1666), (-2330,
    -1945, -5810), (-6034, -350, 2537)), 3, 3, 8,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0181 : BasePool := (.leaf ⟨((-2455, -4670, 3890), (-5410,
    -233, -3694), (2770, -4594, -3767)), 3, 5, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0182 : BasePool := (.node gPool5p7_pool7_part_0180
    gPool5p7_pool7_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0183 : BasePool := (.leaf ⟨((631, -4342, -4870), (-6470,
    215,
    -1030), (842, 4906, -4265)), 4, 1, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0184 : BasePool := (.leaf ⟨((-457, -5630, -3326), (4990,
    -2455, 3470), (-4226, -2290, 4457)), 4, 2, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0185 : BasePool := (.node gPool5p7_pool7_part_0183
    gPool5p7_pool7_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0186 : BasePool := (.node gPool5p7_pool7_part_0182
    gPool5p7_pool7_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0187 : BasePool := (.node gPool5p7_pool7_part_0179
    gPool5p7_pool7_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0188 : BasePool := (.node gPool5p7_pool7_part_0172
    gPool5p7_pool7_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0189 : BasePool := (.node gPool5p7_pool7_part_0157
    gPool5p7_pool7_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0190 : BasePool := (.leaf ⟨((-4345, -3530, -3410), (-314,
    -4345, 4898),
    (-4898, 3410, 2711)), 4, 2, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0191 : BasePool := (.leaf ⟨((-4105, 70, 5110), (-70, 6553,
    -146), (-5110,
    -146, -4103)), 4, 5, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0192 : BasePool := (.node gPool5p7_pool7_part_0190
    gPool5p7_pool7_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0193 : BasePool := (.leaf ⟨((-4807, -4370, -874), (874,
    -2185,
    6118), (-4370,
    4370, 2185)), 3, 3, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0194 : BasePool := (.leaf ⟨((-5795, 2660, -1520), (-2660,
    -2755, 5320), (1520, 5320,
    3515)), 3, 0, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0195 : BasePool := (.node gPool5p7_pool7_part_0193
    gPool5p7_pool7_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0196 : BasePool := (.node gPool5p7_pool7_part_0192
    gPool5p7_pool7_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0197 : BasePool := (.leaf ⟨((4761, 2898, 3450), (-2070,
    5865,
    -2070),
    (-4002, 414, 5175)), 0, 1, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0198 : BasePool := (.leaf ⟨((855, -6270, 1710), (1710,
    1881,
    6042), (-6270,
    -342, 1881)), 0, 6, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0199 : BasePool := (.node gPool5p7_pool7_part_0197
    gPool5p7_pool7_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0200 : BasePool := (.leaf ⟨((-3325, -5320, -1900), (3800,
    -475, -5320),
    (4180, -3800, 3325)), 1, 0, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0201 : BasePool := (.leaf ⟨((3815, 70, 5330), (4130, 4105,
    -3010), (-3370,
    5110, 2345)), 3, 0, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0202 : BasePool := (.node gPool5p7_pool7_part_0200
    gPool5p7_pool7_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0203 : BasePool := (.node gPool5p7_pool7_part_0199
    gPool5p7_pool7_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0204 : BasePool := (.node gPool5p7_pool7_part_0196
    gPool5p7_pool7_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0205 : BasePool := (.leaf ⟨((-3325, -1900, -5320), (4180,
    3325, -3800), (3800, -5320, -475)), 1, 0, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0206 : BasePool := (.leaf ⟨((3705, -4446, -3078), (1710,
    4503,
    -4446), (5130, 1710, 3705)), 0, 5, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0207 : BasePool := (.node gPool5p7_pool7_part_0205
    gPool5p7_pool7_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0208 : BasePool := (.leaf ⟨((253, -3220, 5704), (-1196,
    -5635,
    -3128), (6440, -920, -805)), 3, 2, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0209 : BasePool := (.leaf ⟨((2645, 2116, 5612), (460,
    -6187,
    2116),
    (5980, -460, -2645)), 3, 6, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0210 : BasePool := (.node gPool5p7_pool7_part_0208
    gPool5p7_pool7_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0211 : BasePool := (.node gPool5p7_pool7_part_0207
    gPool5p7_pool7_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0212 : BasePool := (.leaf ⟨((345, -5382, -3726), (6210,
    1449,
    -1518), (2070, -3450, 5175)), 0, 5, 19, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0213 : BasePool := (.leaf ⟨((1045, 6460, -380), (-6308,
    931,
    -1520),
    (-1444, 608, 6365)), 1, 1, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0214 : BasePool := (.node gPool5p7_pool7_part_0212
    gPool5p7_pool7_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0215 : BasePool := (.leaf ⟨((2755, 5852, -1064), (-2660,
    2261,
    5548),
    (5320, -1900, 3325)), 3, 5, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0216 : BasePool := (.leaf ⟨((-4893, 4176, 1260), (-2880,
    -4515, 3780), (3276,
    2268, 5205)), 0, 1, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0217 : BasePool := (.node gPool5p7_pool7_part_0215
    gPool5p7_pool7_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0218 : BasePool := (.node gPool5p7_pool7_part_0214
    gPool5p7_pool7_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0219 : BasePool := (.node gPool5p7_pool7_part_0211
    gPool5p7_pool7_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0220 : BasePool := (.node gPool5p7_pool7_part_0204
    gPool5p7_pool7_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0221 : BasePool := (.leaf ⟨((5661, 3060, 1248),
    (-2220, 5355, -3060), (-2448, 2220, 5661)), 0, 2, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0222 : BasePool := (.leaf ⟨((-1899, -5868, -2220),
    (-2868, -1251, 5760), (-5580, 2640, -2205)), 0, 4, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0223 : BasePool := (.node gPool5p7_pool7_part_0221
    gPool5p7_pool7_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0224 : BasePool := (.leaf ⟨((3645, 3240, 4380),
    (3624, 2493, -4860), (-4068, 5124, -405)), 0, 4, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0225 : BasePool := (.leaf ⟨((-6237, 2016, 60), (-1680,
    -5085, -3780), (-1116, -3612, 5355)), 0, 4, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0226 : BasePool := (.node gPool5p7_pool7_part_0224
    gPool5p7_pool7_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0227 : BasePool := (.node gPool5p7_pool7_part_0223
    gPool5p7_pool7_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0228 : BasePool := (.leaf ⟨((1155, 5940,
    2520), (-5580, 2205, -2640), (-3240, -1680, 5445)), 0, 0, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0229 : BasePool := (.leaf ⟨((3781, 4408,
    3040), (-5320, 3515, 1520), (-608, -3344, 5605)), 1, 1, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0230 : BasePool := (.node gPool5p7_pool7_part_0228
    gPool5p7_pool7_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0231 : BasePool := (.leaf ⟨((2755, 5320,
    2660), (1064, -3325, 5548), (5852, -1900, -2261)), 2, 3, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0232 : BasePool := (.leaf ⟨((-2717, -4180,
    -4256), (4940, 1045, -4180), (3344, -4940, 2717)), 3, 2, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0233 : BasePool := (.node gPool5p7_pool7_part_0231
    gPool5p7_pool7_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0234 : BasePool := (.node gPool5p7_pool7_part_0230
    gPool5p7_pool7_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0235 : BasePool := (.node gPool5p7_pool7_part_0227
    gPool5p7_pool7_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0236 : BasePool := (.leaf ⟨((-3305, -1730, -5390), (-4730,
    -2585, 3730), (-3110, 5770, 55)), 1, 0, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0237 : BasePool := (.leaf ⟨((3065, -1370, 5630), (-1730,
    -6295, -590), (5530, -1210, -3305)), 3, 0, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0238 : BasePool := (.node gPool5p7_pool7_part_0236
    gPool5p7_pool7_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0239 : BasePool := (.leaf ⟨((-2493, 1020, 5976), (1476,
    -6165,
    1668), (5880, 1980, 2115)), 0, 2, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0240 : BasePool := (.leaf ⟨((-5475, -2016, -2988), (-3600,
    2787, 4716), (-180, 5580, -3435)), 0, 5, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0241 : BasePool := (.node gPool5p7_pool7_part_0239
    gPool5p7_pool7_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0242 : BasePool := (.node gPool5p7_pool7_part_0238
    gPool5p7_pool7_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0243 : BasePool := (.leaf ⟨((-6089, -1910, 1498), (2198,
    -6055, 1214), (1030, 1630, 6265)), 1, 2, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0244 : BasePool := (.leaf ⟨((1177, -6314, 1310), (-2486,
    -1673, -5830), (5950, 550, -2695)), 2, 1, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0245 : BasePool := (.node gPool5p7_pool7_part_0243
    gPool5p7_pool7_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0246 : BasePool := (.leaf ⟨((4391, 4838, -530), (4090,
    -4055,
    -3130), (-2638, 1766, -5735)), 2, 1, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0247 : BasePool := (.leaf ⟨((2855, -910, 5830), (638,
    -6391,
    -1310), (5866, 1138, -2695)), 2, 1, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0248 : BasePool := (.node gPool5p7_pool7_part_0246
    gPool5p7_pool7_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0249 : BasePool := (.node gPool5p7_pool7_part_0245
    gPool5p7_pool7_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0250 : BasePool := (.node gPool5p7_pool7_part_0242
    gPool5p7_pool7_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0251 : BasePool := (.node gPool5p7_pool7_part_0235
    gPool5p7_pool7_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0252 : BasePool := (.node gPool5p7_pool7_part_0220
    gPool5p7_pool7_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0253 : BasePool := (.node gPool5p7_pool7_part_0189
    gPool5p7_pool7_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0254 : BasePool := (.node gPool5p7_pool7_part_0126
    gPool5p7_pool7_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0255 : BasePool := (.leaf ⟨((-905, 6490, 170), (1030, 313,
    -6466),
    (-6410, -866, -1063)), 2, 5, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0256 : BasePool := (.leaf ⟨((-3031, -5342, -2290), (-5810,
    2855, 1030),
    (158, 2506, -6055)), 3, 4, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0257 : BasePool := (.node gPool5p7_pool7_part_0255
    gPool5p7_pool7_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0258 : BasePool := (.leaf ⟨((-3815, 4670, -2570), (4802,
    1639,
    -4150),
    (-2314, -4298, -4375)), 3, 4, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0259 : BasePool := (.leaf ⟨((-2935, -422, 5846), (-4570,
    -3929, -2578),
    (3670, -5230, 1465)), 3, 6, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0260 : BasePool := (.node gPool5p7_pool7_part_0258
    gPool5p7_pool7_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0261 : BasePool := (.node gPool5p7_pool7_part_0257
    gPool5p7_pool7_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0262 : BasePool := (.leaf ⟨((-1955, -1840, 5980), (-6256,
    667, -1840), (-92, -6256, -1955)), 3, 1, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0263 : BasePool := (.leaf ⟨((1125, -4320, 4800), (-4320,
    -4125,
    -2700), (4800, -2700, -3555)), 0, 0, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0264 : BasePool := (.node gPool5p7_pool7_part_0262
    gPool5p7_pool7_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0265 : BasePool := (.leaf ⟨((5605, -3040, -1520), (3040,
    5795, -380), (1520, -380, 6365)), 3, 0, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0266 : BasePool := (.leaf ⟨((1895, 2890, 5570), (-5090,
    -2695,
    3130), (3670, -5230, 1465)), 3, 0, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0267 : BasePool := (.node gPool5p7_pool7_part_0265
    gPool5p7_pool7_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0268 : BasePool := (.node gPool5p7_pool7_part_0264
    gPool5p7_pool7_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0269 : BasePool := (.node gPool5p7_pool7_part_0261
    gPool5p7_pool7_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0270 : BasePool := (.leaf ⟨((4123, 4864,
    -1520), (-4864, 3173, -3040), (-1520, 3040, 5605)), 1, 1, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0271 : BasePool := (.leaf ⟨((-3555, -720, 5460),
    (-1248, 6435, 36), (-5364, -1020, -3627)), 0, 2, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0272 : BasePool := (.node gPool5p7_pool7_part_0270
    gPool5p7_pool7_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0273 : BasePool := (.leaf ⟨((-425, 6250, 1930),
    (-1570, -1975, 6050), (6350, -70, 1625)), 1, 0, 19, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0274 : BasePool := (.leaf ⟨((2585, 5770, 1730), (3730,
    -55, -5390), (-4730, 3110, -3305)), 3, 0, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0275 : BasePool := (.node gPool5p7_pool7_part_0273
    gPool5p7_pool7_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0276 : BasePool := (.node gPool5p7_pool7_part_0272
    gPool5p7_pool7_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0277 : BasePool := (.leaf ⟨((3261, -2952,
    4860), (4248, 4989, 180), (-3780, 3060, 4395)), 0, 1, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0278 : BasePool := (.leaf ⟨((-6501, 720, 432), (720,
    3045, 5760), (432, 5760, -3099)), 0, 2, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0279 : BasePool := (.node gPool5p7_pool7_part_0277
    gPool5p7_pool7_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0280 : BasePool := (.leaf ⟨((-3435, -1980, -5220),
    (-4572, 4515, 1296), (3204, 4320, -3747)), 0, 3, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0281 : BasePool := (.leaf ⟨((1437, 4320, -4716), (5616,
    -3165, -1188), (-3060, -3780, -4395)), 0, 3, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0282 : BasePool := (.node gPool5p7_pool7_part_0280
    gPool5p7_pool7_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0283 : BasePool := (.node gPool5p7_pool7_part_0279
    gPool5p7_pool7_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0284 : BasePool := (.node gPool5p7_pool7_part_0276
    gPool5p7_pool7_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0285 : BasePool := (.node gPool5p7_pool7_part_0269
    gPool5p7_pool7_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0286 : BasePool := (.leaf ⟨((4515, 3780, 2880), (4644,
    -2667,
    -3780), (-1008, 4644, -4515)), 0, 4, 19, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0287 : BasePool := (.leaf ⟨((1755, 5832, 2424), (4920, 315,
    -4320), (-3960, 2976, -4293)), 0, 6, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0288 : BasePool := (.node gPool5p7_pool7_part_0286
    gPool5p7_pool7_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0289 : BasePool := (.leaf ⟨((55, -5090, -4130), (4942,
    -2681,
    3370), (-4306, -3142, 3815)), 1, 4, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0290 : BasePool := (.leaf ⟨((5735, 1454, -2822), (3170,
    -2935,
    4930), (-170, -5678, -3271)), 2, 6, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0291 : BasePool := (.node gPool5p7_pool7_part_0289
    gPool5p7_pool7_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0292 : BasePool := (.node gPool5p7_pool7_part_0288
    gPool5p7_pool7_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0293 : BasePool := (.leaf ⟨((-2695, -4010, 4430), (3878,
    -4871, -2050), (4546, 1778, 4375)), 3, 1, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0294 : BasePool := (.leaf ⟨((4345, -2830, -4010), (3886,
    5255,
    502), (2998, -2710, 5161)), 3, 3, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0295 : BasePool := (.node gPool5p7_pool7_part_0293
    gPool5p7_pool7_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0296 : BasePool := (.leaf ⟨((-2441, 638, -6050), (3410,
    -5255,
    -1930), (-5038, -3866, 1625)), 3, 4, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0297 : BasePool := (.leaf ⟨((-4249, -4682, -1730), (3370,
    -1015, -5530), (3682, -4474, 3065)), 4, 1, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0298 : BasePool := (.node gPool5p7_pool7_part_0296
    gPool5p7_pool7_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0299 : BasePool := (.node gPool5p7_pool7_part_0295
    gPool5p7_pool7_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0300 : BasePool := (.node gPool5p7_pool7_part_0292
    gPool5p7_pool7_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0301 : BasePool := (.leaf ⟨((-3655, -2966, -4562), (4730,
    985,
    -4430), (2690, -5762, 1591)), 4, 6,
    9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0302 : BasePool := (.leaf ⟨((-345, 2070, 6210), (2070,
    -5865,
    2070), (6210, 2070, -345)), 0, 0, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0303 : BasePool := (.node gPool5p7_pool7_part_0301
    gPool5p7_pool7_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0304 : BasePool := (.leaf ⟨((-855, -6270, 1710), (-3990,
    -855,
    -5130), (5130, -1710, -3705)), 0, 0, 0,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0305 : BasePool := (.leaf ⟨((855, -2394, 6042), (3990,
    -4617,
    -2394), (5130, 3990, 855)), 0, 6, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0306 : BasePool := (.node gPool5p7_pool7_part_0304
    gPool5p7_pool7_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0307 : BasePool := (.node gPool5p7_pool7_part_0303
    gPool5p7_pool7_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0308 : BasePool := (.leaf ⟨((315, 4320, -4920), (-2880,
    4515,
    3780), (5880, 1980, 2115)), 0, 0, 15,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0309 : BasePool := (.leaf ⟨((-3591, 5130, -1938), (3990,
    855,
    -5130), (-3762, -3990, -3591)), 0, 2, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0310 : BasePool := (.node gPool5p7_pool7_part_0308
    gPool5p7_pool7_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0311 : BasePool := (.leaf ⟨((-4693, 3724, 2660), (3724,
    893,
    5320), (2660, 5320, -2755)), 3, 4, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0312 : BasePool := (.leaf ⟨((185, -4270, 4970), (6230,
    1655,
    1190), (-2030, 4690, 4105)), 1, 0, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0313 : BasePool := (.node gPool5p7_pool7_part_0311
    gPool5p7_pool7_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0314 : BasePool := (.node gPool5p7_pool7_part_0310
    gPool5p7_pool7_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0315 : BasePool := (.node gPool5p7_pool7_part_0307
    gPool5p7_pool7_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0316 : BasePool := (.node gPool5p7_pool7_part_0300
    gPool5p7_pool7_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0317 : BasePool := (.node gPool5p7_pool7_part_0285
    gPool5p7_pool7_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0318 : BasePool := (.leaf ⟨((5705, 2390, 2170), (2510,
    -6055,
    70), (2030, 770,
    -6185)), 2, 0, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0319 : BasePool := (.leaf ⟨((-1955, -5060, 3680), (2116,
    -4163, -4600), (5888, -184,
    2875)), 2, 4, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0320 : BasePool := (.node gPool5p7_pool7_part_0318
    gPool5p7_pool7_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0321 : BasePool := (.leaf ⟨((-5255, 1570, -3590), (-3394,
    -4825, 2858), (-1958,
    4150, 4681)), 1, 2, 19, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0322 : BasePool := (.leaf ⟨((2665, 5882, 1126), (1370, 601,
    -6382), (-5830, 2830,
    -985)), 3, 5, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0323 : BasePool := (.node gPool5p7_pool7_part_0321
    gPool5p7_pool7_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0324 : BasePool := (.node gPool5p7_pool7_part_0320
    gPool5p7_pool7_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0325 : BasePool := (.leaf ⟨((3655, -5110, 1870), (-2170,
    697,
    6146), (-4990,
    -4046, -1303)), 3, 5, 19, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0326 : BasePool := (.leaf ⟨((4105, -3934, 3262), (2030,
    5095,
    3590), (-4690, -1238,
    4409)), 3, 6, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0327 : BasePool := (.node gPool5p7_pool7_part_0325
    gPool5p7_pool7_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0328 : BasePool := (.leaf ⟨((1045, 4180, 4940), (380,
    -5035,
    4180), (6460, -380,
    -1045)), 2, 0, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0329 : BasePool := (.leaf ⟨((2645, 5060, -3220), (-3956,
    4117,
    3220), (4508, 644, 4715)),
    1, 1, 19, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0330 : BasePool := (.node gPool5p7_pool7_part_0328
    gPool5p7_pool7_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0331 : BasePool := (.node gPool5p7_pool7_part_0327
    gPool5p7_pool7_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0332 : BasePool := (.node gPool5p7_pool7_part_0324
    gPool5p7_pool7_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0333 : BasePool := (.leaf ⟨((-2645, 3956, 4508), (5060,
    4117,
    -644),
    (-3220, 3220, -4715)), 4, 5, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0334 : BasePool := (.leaf ⟨((-1881, 342, -6270), (-6042,
    -1881, 1710),
    (-1710, 6270, 855)), 0, 1, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0335 : BasePool := (.node gPool5p7_pool7_part_0333
    gPool5p7_pool7_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0336 : BasePool := (.leaf ⟨((5475, 3600, -180), (-3600,
    5445,
    -600),
    (-180, 600, 6525)), 0, 0, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0337 : BasePool := (.leaf ⟨((475, -1976, 6232), (5320,
    -3515,
    -1520), (3800,
    5168, 1349)), 1, 5, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0338 : BasePool := (.node gPool5p7_pool7_part_0336
    gPool5p7_pool7_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0339 : BasePool := (.node gPool5p7_pool7_part_0335
    gPool5p7_pool7_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0340 : BasePool := (.leaf ⟨((-3325, 5548, 1064), (-1900,
    -2261, 5852),
    (5320, 2660, 2755)), 3, 5, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0341 : BasePool := (.leaf ⟨((253, 1196, -6440), (-3220,
    5635,
    920), (5704,
    3128, 805)), 3, 4, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0342 : BasePool := (.node gPool5p7_pool7_part_0340
    gPool5p7_pool7_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0343 : BasePool := (.leaf ⟨((-1045, 380, -6460), (6460,
    -323,
    -1064), (-380,
    -6536, -323)), 1, 5, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0344 : BasePool := (.leaf ⟨((-3515, 5168, 1976), (-1520,
    1349,
    -6232), (-5320,
    -3800, 475)), 4, 6, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0345 : BasePool := (.node gPool5p7_pool7_part_0343
    gPool5p7_pool7_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0346 : BasePool := (.node gPool5p7_pool7_part_0342
    gPool5p7_pool7_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0347 : BasePool := (.node gPool5p7_pool7_part_0339
    gPool5p7_pool7_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0348 : BasePool := (.node gPool5p7_pool7_part_0332
    gPool5p7_pool7_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0349 : BasePool := (.leaf ⟨((195, 2340, 6120),
    (-5220, -3645, 1560), (3960, -4920, 1755)), 0, 0, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0350 : BasePool := (.leaf ⟨((-6365, -1520, -380),
    (608, -931, -6460), (1444, -6308, 1045)), 1, 1, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0351 : BasePool := (.node gPool5p7_pool7_part_0349
    gPool5p7_pool7_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0352 : BasePool := (.leaf ⟨((-1349, 3800, -5168),
    (6232, -475, -1976), (-1520, -5320, -3515)), 3, 3, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0353 : BasePool := (.leaf ⟨((2603, 6004, -380),
    (-5396, 2147, -3040), (-2660, 1520, 5795)), 4, 1, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0354 : BasePool := (.node gPool5p7_pool7_part_0352
    gPool5p7_pool7_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0355 : BasePool := (.node gPool5p7_pool7_part_0351
    gPool5p7_pool7_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0356 : BasePool := (.leaf ⟨((931, 1520,
    -6308), (-608, 6365, 1444), (6460, 380, 1045)), 3, 3, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0357 : BasePool := (.leaf ⟨((-2695, 4010, 4430),
    (1310, -4345, 4730), (5830, 2830, 985)), 1, 0, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0358 : BasePool := (.node gPool5p7_pool7_part_0356
    gPool5p7_pool7_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0359 : BasePool := (.leaf ⟨((-2205, -3276, -5232),
    (-5460, -1557, 3276), (-2880, 5460, -2205)), 0, 6, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0360 : BasePool := (.leaf ⟨((-1045, -1444, 6308),
    (-380, -6365, -1520), (6460, -608, 931)), 1, 5, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0361 : BasePool := (.node gPool5p7_pool7_part_0359
    gPool5p7_pool7_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0362 : BasePool := (.node gPool5p7_pool7_part_0358
    gPool5p7_pool7_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0363 : BasePool := (.node gPool5p7_pool7_part_0355
    gPool5p7_pool7_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0364 : BasePool := (.leaf ⟨((1045, 380, -6460), (-1444,
    -6365,
    -608), (-6308, 1520, -931)), 4, 3, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0365 : BasePool := (.leaf ⟨((6295, 1210, -1370), (-590,
    -3305,
    -5630), (-1730, 5530, -3065)), 1, 0, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0366 : BasePool := (.node gPool5p7_pool7_part_0364
    gPool5p7_pool7_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0367 : BasePool := (.leaf ⟨((-5973, -2700, 36), (-1836,
    4125,
    4752), (-1980, 4320, -4515)), 0, 2, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0368 : BasePool := (.leaf ⟨((-315, 2880, -5880), (6528,
    -315,
    -504), (-504, -5880, -2853)), 0, 3, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0369 : BasePool := (.node gPool5p7_pool7_part_0367
    gPool5p7_pool7_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0370 : BasePool := (.node gPool5p7_pool7_part_0366
    gPool5p7_pool7_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0371 : BasePool := (.leaf ⟨((-2781, -3492, 4800), (5892,
    -981,
    2700), (-720, 5460, 3555)), 0, 4, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0372 : BasePool := (.leaf ⟨((-2883, -4356, 3960), (-1980,
    -3435, -5220), (5544, -3492, 195)), 0, 4, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0373 : BasePool := (.node gPool5p7_pool7_part_0371
    gPool5p7_pool7_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0374 : BasePool := (.leaf ⟨((4779, 3828, 2340), (972,
    -4221,
    4920), (4380, -3240, -3645)), 0, 4, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0375 : BasePool := (.leaf ⟨((27, 4464, -4800), (1680, 4635,
    4320), (6336, -1248, -1125)), 0, 4, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0376 : BasePool := (.node gPool5p7_pool7_part_0374
    gPool5p7_pool7_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0377 : BasePool := (.node gPool5p7_pool7_part_0373
    gPool5p7_pool7_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0378 : BasePool := (.node gPool5p7_pool7_part_0370
    gPool5p7_pool7_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0379 : BasePool := (.node gPool5p7_pool7_part_0363
    gPool5p7_pool7_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0380 : BasePool := (.node gPool5p7_pool7_part_0348
    gPool5p7_pool7_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0381 : BasePool := (.node gPool5p7_pool7_part_0317
    gPool5p7_pool7_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0382 : BasePool := (.leaf ⟨((477, 4164, -5040), (-5220,
    3285,
    2220),
    (3936, 3852, 3555)), 0, 4, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0383 : BasePool := (.leaf ⟨((3645, 4380, 3240), (2340,
    -4779,
    3828), (4920,
    -972, -4221)), 0, 5, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0384 : BasePool := (.node gPool5p7_pool7_part_0382
    gPool5p7_pool7_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0385 : BasePool := (.leaf ⟨((-1155, -5580, -3240), (-5580,
    -789, 3348),
    (-3240, 3348, -4611)), 0, 5, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0386 : BasePool := (.leaf ⟨((-6525, 588, -216), (-180, 405,
    6540), (600,
    6516, -387)), 0, 5, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0387 : BasePool := (.node gPool5p7_pool7_part_0385
    gPool5p7_pool7_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0388 : BasePool := (.node gPool5p7_pool7_part_0384
    gPool5p7_pool7_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0389 : BasePool := (.leaf ⟨((2115, 1668, 5976), (-1980,
    6165,
    -1020),
    (-5880, -1476, 2493)), 0, 6, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0390 : BasePool := (.leaf ⟨((3095, 5770, -310), (-2030,
    1415,
    6070), (5410,
    -2770, 2455)), 3, 0, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0391 : BasePool := (.node gPool5p7_pool7_part_0389
    gPool5p7_pool7_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0392 : BasePool := (.leaf ⟨((5815, -1930, -2330), (-2830,
    -5255, -2710),
    (-1070, 3410, -5495)), 3, 0, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0393 : BasePool := (.leaf ⟨((1175, 3250, -5570), (4570,
    3575,
    3050), (4550,
    -4430, -1625)), 4, 0, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0394 : BasePool := (.node gPool5p7_pool7_part_0392
    gPool5p7_pool7_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0395 : BasePool := (.node gPool5p7_pool7_part_0391
    gPool5p7_pool7_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0396 : BasePool := (.node gPool5p7_pool7_part_0388
    gPool5p7_pool7_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0397 : BasePool := (.leaf ⟨((-453, -2304, 6120), (-5760,
    3045, 720), (-3096, -5328, -2235)), 0, 1, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0398 : BasePool := (.leaf ⟨((-1749, -2340, 5868), (6300,
    -195,
    1800), (-468, 6120, 2301)), 0, 2, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0399 : BasePool := (.node gPool5p7_pool7_part_0397
    gPool5p7_pool7_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0400 : BasePool := (.leaf ⟨((477, 5040, -4164), (-3936,
    3555,
    3852), (5220, 2220, 3285)), 0, 2, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0401 : BasePool := (.leaf ⟨((-453, -5760, -3096), (-2304,
    3045,
    -5328), (6120, 720, -2235)), 0, 3, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0402 : BasePool := (.node gPool5p7_pool7_part_0400
    gPool5p7_pool7_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0403 : BasePool := (.node gPool5p7_pool7_part_0399
    gPool5p7_pool7_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0404 : BasePool := (.leaf ⟨((-4293, 4920, -576),
    (1224, 315, -6432), (-4800, -4320, -1125)), 0, 3, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0405 : BasePool := (.leaf ⟨((-195, -5220, -3960),
    (6300, 939, -1548), (1800, -3852, 4989)), 0, 5, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0406 : BasePool := (.node gPool5p7_pool7_part_0404
    gPool5p7_pool7_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0407 : BasePool := (.leaf ⟨((1755, 3960, 4920),
    (-4920, 4059, -1512), (-3960, -3288, 4059)), 0, 6, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0408 : BasePool := (.leaf ⟨((-6553, -154, 50), (-154,
    5303, -3850), (50, -3850, -5305)), 1, 1, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0409 : BasePool := (.node gPool5p7_pool7_part_0407
    gPool5p7_pool7_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0410 : BasePool := (.node gPool5p7_pool7_part_0406
    gPool5p7_pool7_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0411 : BasePool := (.node gPool5p7_pool7_part_0403
    gPool5p7_pool7_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0412 : BasePool := (.node gPool5p7_pool7_part_0396
    gPool5p7_pool7_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0413 : BasePool := (.leaf ⟨((3929, 422, -5230), (4570,
    2935,
    3670), (2578, -5846, 1465)), 1, 1, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0414 : BasePool := (.leaf ⟨((-1895,
    -5990, 1870), (-4538, -41, -4730), (4334, -2662, -4135)), 1, 4, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0415 : BasePool := (.node gPool5p7_pool7_part_0413
    gPool5p7_pool7_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0416 : BasePool := (.leaf ⟨((5495, 1190, -3370), (1478,
    4871,
    4130), (3254, -4222, 3815)), 1, 4, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0417 : BasePool := (.leaf ⟨((3095,
    -310, -5770), (-1622, -6329, -530), (-5546, 1678, -3065)), 1, 4, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0418 : BasePool := (.node gPool5p7_pool7_part_0416
    gPool5p7_pool7_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0419 : BasePool := (.node gPool5p7_pool7_part_0415
    gPool5p7_pool7_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0420 : BasePool := (.leaf ⟨((5945, 530, -2710), (2350,
    2407,
    5626), (1450, -6074, 1993)), 1, 5, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0421 : BasePool := (.leaf ⟨((-6295, -370, 1790), (590,
    -6487,
    734), (1730, 866, 6263)), 1, 5, 19, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0422 : BasePool := (.node gPool5p7_pool7_part_0420
    gPool5p7_pool7_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0423 : BasePool := (.leaf ⟨((2455, -5762, -1934), (-2290,
    -2809, 5462), (-5630, -1370, -3065)), 1, 6, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0424 : BasePool := (.leaf ⟨((-4345, -4642, -1594), (1790,
    -3481, 5258), (-4570, 3050, 3575)), 1, 6, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0425 : BasePool := (.node gPool5p7_pool7_part_0423
    gPool5p7_pool7_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0426 : BasePool := (.node gPool5p7_pool7_part_0422
    gPool5p7_pool7_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0427 : BasePool := (.node gPool5p7_pool7_part_0419
    gPool5p7_pool7_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0428 : BasePool := (.leaf ⟨((-41, -4538, 4730), (-5990,
    -1895,
    -1870), (2662, -4334, -4135)), 2, 1,
    7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0429 : BasePool := (.leaf ⟨((5495, -3490, -770), (-1982,
    -4151, 4670), (-2974, -3682, -4535)), 2, 1, 15,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0430 : BasePool := (.node gPool5p7_pool7_part_0428
    gPool5p7_pool7_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0431 : BasePool := (.leaf ⟨((-5689, -202, 3250), (3130,
    1465,
    5570), (-898, 6386, -1175)), 2, 1, 15,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0432 : BasePool := (.leaf ⟨((-6295, 1790, 370), (-82, 1049,
    -6470), (-1826, -6218, -985)), 2, 1, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0433 : BasePool := (.node gPool5p7_pool7_part_0431
    gPool5p7_pool7_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0434 : BasePool := (.node gPool5p7_pool7_part_0430
    gPool5p7_pool7_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0435 : BasePool := (.leaf ⟨((2455, 3130, 5210), (6074,
    -1465,
    -1982), (218, 5570, -3449)), 2, 3, 3,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0436 : BasePool := (.leaf ⟨((-2329, -5878, -1730), (-1910,
    2455, -5770), (5822, -1546, -2585)), 2, 4, 15,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0437 : BasePool := (.node gPool5p7_pool7_part_0435
    gPool5p7_pool7_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0438 : BasePool := (.leaf ⟨((-4345, 1310, -4730), (-4670,
    -3047, 3446), (-1510, 5654, 2953)), 2, 6,
    10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0439 : BasePool := (.leaf ⟨((-5335, -826, 3718), (-3130,
    -2695, -5090), (2170, -5918, 1799)), 2, 6, 17,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0440 : BasePool := (.node gPool5p7_pool7_part_0438
    gPool5p7_pool7_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0441 : BasePool := (.node gPool5p7_pool7_part_0437
    gPool5p7_pool7_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0442 : BasePool := (.node gPool5p7_pool7_part_0434
    gPool5p7_pool7_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0443 : BasePool := (.node gPool5p7_pool7_part_0427
    gPool5p7_pool7_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0444 : BasePool := (.node gPool5p7_pool7_part_0412
    gPool5p7_pool7_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0445 : BasePool := (.leaf ⟨((-889, 2710, -5902), (-2902,
    -5495,
    -2086), (-5810, 2330, 1945)), 3, 2, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0446 : BasePool := (.leaf ⟨((-5159, -3730, -1562), (3262,
    -5335,
    1966), (-2390, 770, 6055)), 3, 2, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0447 : BasePool := (.node gPool5p7_pool7_part_0445
    gPool5p7_pool7_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0448 : BasePool := (.leaf ⟨((-6487, -590, 734), (370,
    -6295,
    -1790), (866, -1730, 6263)), 3, 2, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0449 : BasePool := (.leaf ⟨((-1111, -4430, -4702), (2098,
    4265,
    -4514), (6110, -2270, 695)), 3, 3, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0450 : BasePool := (.node gPool5p7_pool7_part_0448
    gPool5p7_pool7_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0451 : BasePool := (.node gPool5p7_pool7_part_0447
    gPool5p7_pool7_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0452 : BasePool := (.leaf ⟨((-2329, -1910, 5822),
    (-5878, 2455, -1546), (-1730, -5770, -2585)), 3, 3, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0453 : BasePool := (.leaf ⟨((-5143, 4030, -526),
    (-2770, -2855, 5210), (2974, 4310, 3943)), 3, 3, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0454 : BasePool := (.node gPool5p7_pool7_part_0452
    gPool5p7_pool7_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0455 : BasePool := (.leaf ⟨((1961, 6190, -898),
    (4898, -2105, -3814), (-3890, 470, -5255)), 3, 3, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0456 : BasePool := (.leaf ⟨((4535, -4730, 170), (3274,
    3305, 4618), (-3418, -3110, 4649)), 3, 3, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0457 : BasePool := (.node gPool5p7_pool7_part_0455
    gPool5p7_pool7_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0458 : BasePool := (.node gPool5p7_pool7_part_0454
    gPool5p7_pool7_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0459 : BasePool := (.node gPool5p7_pool7_part_0451
    gPool5p7_pool7_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0460 : BasePool := (.leaf ⟨((-1895,
    -3670, -5090), (5654, -3305, 278), (-2722, -4310, 4121)), 3, 3, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0461 : BasePool := (.leaf ⟨((-599, 6482,
    -770), (5390, 55, -3730), (-3682, -974, -5335)), 3, 4, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0462 : BasePool := (.node gPool5p7_pool7_part_0460
    gPool5p7_pool7_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0463 : BasePool := (.leaf ⟨((-4937, 3866,
    -1910), (-2966, -937, 5770), (3130, 5210, 2455)), 3, 4, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0464 : BasePool := (.leaf ⟨((1895, 5914, -2098),
    (1030, -2455, -5990), (-6190, 1402, -1639)), 3, 5, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0465 : BasePool := (.node gPool5p7_pool7_part_0463
    gPool5p7_pool7_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0466 : BasePool := (.node gPool5p7_pool7_part_0462
    gPool5p7_pool7_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0467 : BasePool := (.leaf ⟨((-1945,
    -350, -6250), (5810, -2537, -1666), (-2330, -6034, 1063)), 3, 5, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0468 : BasePool := (.leaf ⟨((55, 1370,
    -6410), (6550, 233, 106), (250, -6406, -1367)), 3, 6, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0469 : BasePool := (.node gPool5p7_pool7_part_0467
    gPool5p7_pool7_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0470 : BasePool := (.leaf ⟨((3305, 4618,
    -3274), (-3110, 4649, 3418), (4730, -170, 4535)), 3, 6, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0471 : BasePool := (.leaf ⟨((-455, -6286, -1802),
    (4430, -1625, 4550), (-4810, -902, 4361)), 3, 6, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0472 : BasePool := (.node gPool5p7_pool7_part_0470
    gPool5p7_pool7_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0473 : BasePool := (.node gPool5p7_pool7_part_0469
    gPool5p7_pool7_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0474 : BasePool := (.node gPool5p7_pool7_part_0466
    gPool5p7_pool7_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0475 : BasePool := (.node gPool5p7_pool7_part_0459
    gPool5p7_pool7_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0476 : BasePool := (.leaf ⟨((2137, -5734, -2350), (5734,
    887,
    3050), (-2350, -3050, 5305)), 4, 1, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0477 : BasePool := (.leaf ⟨((-4535, 4670, 770), (3682,
    4151,
    -3490), (-2974, -1982, -5495)), 4, 1, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0478 : BasePool := (.node gPool5p7_pool7_part_0476
    gPool5p7_pool7_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0479 : BasePool := (.leaf ⟨((5705, -2510, -2030), (-302,
    3689,
    -5410), (3214, 4802, 3095)), 4, 1, 19, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0480 : BasePool := (.leaf ⟨((1433, 5350, -3506), (4730,
    -3305,
    -3110), (-4306, -1850, -4583)), 4, 2, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0481 : BasePool := (.node gPool5p7_pool7_part_0479
    gPool5p7_pool7_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0482 : BasePool := (.node gPool5p7_pool7_part_0478
    gPool5p7_pool7_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0483 : BasePool := (.leaf ⟨((-103, -50, -6554), (-5150,
    4055,
    50), (4054, 5150, -103)), 4, 2, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0484 : BasePool := (.leaf ⟨((2233, 5330, -3094), (6110,
    -2345,
    370), (-806, -3010, -5767)), 4, 3, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0485 : BasePool := (.node gPool5p7_pool7_part_0483
    gPool5p7_pool7_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0486 : BasePool := (.leaf ⟨((6407, 1030, -926), (1210,
    -6295,
    1370), (-674, -1510, -6343)), 4, 3, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0487 : BasePool := (.leaf ⟨((5879, -350, 2878), (-1778,
    -5575,
    2954), (2290, -3430, -5095)), 4, 3, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0488 : BasePool := (.node gPool5p7_pool7_part_0486
    gPool5p7_pool7_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0489 : BasePool := (.node gPool5p7_pool7_part_0485
    gPool5p7_pool7_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0490 : BasePool := (.node gPool5p7_pool7_part_0482
    gPool5p7_pool7_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0491 : BasePool := (.leaf ⟨((-4327, -2030, 4486), (-610,
    -5705, -3170), (4886, -2510, 3577)), 4, 3,
    17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0492 : BasePool := (.leaf ⟨((3767, -5306, 790), (-4906,
    -3017,
    3130), (-2170, -2390, -5705)), 4, 4, 8,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0493 : BasePool := (.node gPool5p7_pool7_part_0491
    gPool5p7_pool7_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0494 : BasePool := (.leaf ⟨((6025, -2350, 1070), (2578,
    5321,
    -2830), (146, 3022, 5815)), 4, 4, 9,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0495 : BasePool := (.leaf ⟨((5993, -1274, -2330), (2374,
    -7,
    6110), (-1190, -6430, 455)), 4, 4, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0496 : BasePool := (.node gPool5p7_pool7_part_0494
    gPool5p7_pool7_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0497 : BasePool := (.node gPool5p7_pool7_part_0493
    gPool5p7_pool7_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0498 : BasePool := (.leaf ⟨((425, 2554, 6022), (-1930,
    5815,
    -2330), (-6250, -1622, 1129)), 4, 5,
    17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0499 : BasePool := (.leaf ⟨((-2455, 5878, 1546), (1910,
    2329,
    -5822), (-5770, -1730, -2585)), 4, 6, 9,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0500 : BasePool := (.node gPool5p7_pool7_part_0498
    gPool5p7_pool7_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0501 : BasePool := (.leaf ⟨((-2105, 3242, 5294), (-4090,
    3481,
    -3758), (-4670, -4510, 905)), 4, 6, 9,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0502 : BasePool := (.leaf ⟨((-2185, 4370, -4370), (4370,
    -2185, -4370), (-4370, -4370, -2185)), 2, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0503 : BasePool := (.node gPool5p7_pool7_part_0501
    gPool5p7_pool7_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0504 : BasePool := (.node gPool5p7_pool7_part_0500
    gPool5p7_pool7_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0505 : BasePool := (.node gPool5p7_pool7_part_0497
    gPool5p7_pool7_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0506 : BasePool := (.node gPool5p7_pool7_part_0490
    gPool5p7_pool7_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0507 : BasePool := (.node gPool5p7_pool7_part_0475
    gPool5p7_pool7_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0508 : BasePool := (.node gPool5p7_pool7_part_0444
    gPool5p7_pool7_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0509 : BasePool := (.node gPool5p7_pool7_part_0381
    gPool5p7_pool7_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p7_pool7_part_0510 : BasePool := (.node gPool5p7_pool7_part_0254
    gPool5p7_pool7_part_0509)

/-- Generated certificate root. -/
noncomputable def pool7 : BasePool := gPool5p7_pool7_part_0510

theorem pool7_ok : poolValid 19 23 dirs19 dirs23 pool7 = true := by
  decide +kernel

end Sun273568.Quad.Geo5
