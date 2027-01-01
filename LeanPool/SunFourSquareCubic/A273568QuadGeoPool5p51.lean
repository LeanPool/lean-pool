/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable5

/-! # Quad Geo Pool5p51 -/

@[expose] public section

namespace Sun273568.Quad.Geo5
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool51` for the quad geo pool5p51 case. -/
noncomputable abbrev gPool5p51_pool51_part_0000 : BasePool := (.leaf ⟨((6025, -862, 2434), (-2350,
    -4391, 4262), (1070, -4790, -4345)), 3, 5, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0001 : BasePool := (.leaf ⟨((5305, 3710, 1030), (-50,
    -1687,
    6334), (3850, -5134, -1337)), 3, 5, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0002 : BasePool := (.node gPool5p51_pool51_part_0000
    gPool5p51_pool51_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0003 : BasePool := (.leaf ⟨((6055, -2050, 1450), (-770,
    2087,
    6166), (-2390, -5866, 1687)), 3, 5, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0004 : BasePool := (.leaf ⟨((1175, 6406, -742), (-4570,
    295,
    -4690),
    (-4550, 1358, 4519)), 3, 5, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0005 : BasePool := (.node gPool5p51_pool51_part_0003
    gPool5p51_pool51_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0006 : BasePool := (.node gPool5p51_pool51_part_0002
    gPool5p51_pool51_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0007 : BasePool := (.leaf ⟨((-3655, -4382, -3226), (4990,
    -4249, 118), (-2170, -2390, 5705)), 3, 5, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0008 : BasePool := (.leaf ⟨((2855, 2770, 5210), (-4030,
    5143,
    -526), (-4310, -2974, 3943)), 3, 5, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0009 : BasePool := (.node gPool5p51_pool51_part_0007
    gPool5p51_pool51_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0010 : BasePool := (.leaf ⟨((-5095, 2290, -3430), (-2030,
    3353, 5254), (3590, 5146, -1897)), 3, 5, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0011 : BasePool := (.leaf ⟨((4345, 4730, -1310), (1510,
    -2953,
    -5654), (-4670, 3446, -3047)), 3, 5, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0012 : BasePool := (.node gPool5p51_pool51_part_0010
    gPool5p51_pool51_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0013 : BasePool := (.node gPool5p51_pool51_part_0009
    gPool5p51_pool51_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0014 : BasePool := (.node gPool5p51_pool51_part_0006
    gPool5p51_pool51_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0015 : BasePool := (.leaf ⟨((3815, 5326,
    218), (5330, -3815, -70), (70, 218, -6551)), 3, 5, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0016 : BasePool := (.leaf ⟨((-55, -2750, -5950),
    (5090, -3767, 1694), (-4130, -4606, 2167)), 3, 5, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0017 : BasePool := (.node gPool5p51_pool51_part_0015
    gPool5p51_pool51_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0018 : BasePool := (.leaf ⟨((4055, 4150,
    3050), (3050, -5063, 2834), (4150, -334, -5063)), 3, 6, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0019 : BasePool := (.leaf ⟨((4345, 4790, -1070),
    (-3530, 2057, -5126), (-3410, 3974, 3943)), 3, 6, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0020 : BasePool := (.node gPool5p51_pool51_part_0018
    gPool5p51_pool51_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0021 : BasePool := (.node gPool5p51_pool51_part_0017
    gPool5p51_pool51_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0022 : BasePool := (.leaf ⟨((-295,
    -1358, -6406), (4690, -4519, 742), (-4570, -4550, 1175)), 3, 6, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0023 : BasePool := (.leaf ⟨((1175, 2506,
    5942), (-4570, 4585, -1030), (-4550, -3958, 2569)), 3, 6, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0024 : BasePool := (.node gPool5p51_pool51_part_0022
    gPool5p51_pool51_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0025 : BasePool := (.leaf ⟨((6455,
    -1010, 530), (530, 5353, 3746), (-1010, -3646, 5353)), 3, 6, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0026 : BasePool := (.leaf ⟨((-4985, 1322,
    -4046), (1030, -5671, -3122), (-4130, -3010, 4105)), 3, 6, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0027 : BasePool := (.node gPool5p51_pool51_part_0025
    gPool5p51_pool51_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0028 : BasePool := (.node gPool5p51_pool51_part_0024
    gPool5p51_pool51_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0029 : BasePool := (.node gPool5p51_pool51_part_0021
    gPool5p51_pool51_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0030 : BasePool := (.node gPool5p51_pool51_part_0014
    gPool5p51_pool51_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0031 : BasePool := (.leaf ⟨((-2455, -3890, -4670),
    (-4418,
    4601, -1510), (4174, 2582, -4345)), 4, 1, 4,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0032 : BasePool := (.leaf ⟨((-4759, -3962, -2150), (-790,
    -2345, 6070), (-4438, 4666, 1225)), 4, 1, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0033 : BasePool := (.node gPool5p51_pool51_part_0031
    gPool5p51_pool51_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0034 : BasePool := (.leaf ⟨((-4409, 1238, -4690), (3590,
    5095, -2030), (3262, -3934, -4105)), 4, 1, 12,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0035 : BasePool := (.leaf ⟨((455, -6110, -2330), (-658,
    2281, -6110), (6506, 658, -455)), 4, 1, 19, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0036 : BasePool := (.node gPool5p51_pool51_part_0034
    gPool5p51_pool51_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0037 : BasePool := (.node gPool5p51_pool51_part_0033
    gPool5p51_pool51_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0038 : BasePool := (.leaf ⟨((-4759, -2150, -3962),
    (-4438,
    1225, 4666), (-790, 6070, -2345)), 4, 2,
    4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0039 : BasePool := (.leaf ⟨((3065, 5770, -530), (-5546,
    3095, 1622), (1678, -310, 6329)), 4, 2, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0040 : BasePool := (.node gPool5p51_pool51_part_0038
    gPool5p51_pool51_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0041 : BasePool := (.leaf ⟨((2455, 4670, 3890), (-4174,
    4345, -2582), (-4418, -1510, 4601)), 4, 2, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0042 : BasePool := (.leaf ⟨((-4409, -4690, 1238), (3262,
    -4105, -3934), (3590, -2030, 5095)), 4, 2, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0043 : BasePool := (.node gPool5p51_pool51_part_0041
    gPool5p51_pool51_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0044 : BasePool := (.node gPool5p51_pool51_part_0040
    gPool5p51_pool51_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0045 : BasePool := (.node gPool5p51_pool51_part_0037
    gPool5p51_pool51_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0046 : BasePool := (.leaf ⟨((2855, 4030, -4310), (-4226,
    -1945, -4618), (-4118, 4790,
    1751)), 4, 2, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0047 : BasePool := (.leaf ⟨((-455, 2330, 6110), (-6506,
    455,
    -658), (-658, -6110, 2281)),
    4, 2, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0048 : BasePool := (.node gPool5p51_pool51_part_0046
    gPool5p51_pool51_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0049 : BasePool := (.leaf ⟨((-1415, -5770, -2770),
    (-6074,
    2105, -1282), (2018, 2290,
    -5801)), 4, 2, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0050 : BasePool := (.leaf ⟨((5959, -2710, 338), (-2662,
    -5945, -734), (610, 530, -6505)),
    4, 3, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0051 : BasePool := (.node gPool5p51_pool51_part_0049
    gPool5p51_pool51_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0052 : BasePool := (.node gPool5p51_pool51_part_0048
    gPool5p51_pool51_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0053 : BasePool := (.leaf ⟨((1927, 2570, 5714), (-1850,
    5945, -2050), (-5986, -1010,
    2473)), 4, 3, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0054 : BasePool := (.leaf ⟨((4919, -4250, -842), (442,
    -775,
    6494), (-4310, -4930, -295)),
    4, 3, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0055 : BasePool := (.node gPool5p51_pool51_part_0053
    gPool5p51_pool51_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0056 : BasePool := (.leaf ⟨((-5465, -1030, 3470), (202,
    -6361, -1570), (3614, -1202,
    5335)), 4, 4, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0057 : BasePool := (.leaf ⟨((-4649, -3418, 3110), (170,
    -4535, -4730), (4618, -3274, 3305)),
    4, 4, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0058 : BasePool := (.node gPool5p51_pool51_part_0056
    gPool5p51_pool51_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0059 : BasePool := (.node gPool5p51_pool51_part_0055
    gPool5p51_pool51_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0060 : BasePool := (.node gPool5p51_pool51_part_0052
    gPool5p51_pool51_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0061 : BasePool := (.node gPool5p51_pool51_part_0045
    gPool5p51_pool51_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0062 : BasePool := (.node gPool5p51_pool51_part_0030
    gPool5p51_pool51_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0063 : BasePool := (.leaf ⟨((5959, 338, -2710), (-610,
    6505, -530), (2662, 734, 5945)), 4, 4, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0064 : BasePool := (.leaf ⟨((4919, -842, -4250), (4310,
    295,
    4930), (-442, -6494, 775)), 4, 4, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0065 : BasePool := (.node gPool5p51_pool51_part_0063
    gPool5p51_pool51_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0066 : BasePool := (.leaf ⟨((1927, 5714, 2570), (5986,
    -2473,
    1010), (1850, 2050, -5945)), 4, 4, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0067 : BasePool := (.leaf ⟨((-6025, 250, -2570), (2582,
    649,
    -5990),
    (26, -6518, -695)), 4, 4, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0068 : BasePool := (.node gPool5p51_pool51_part_0066
    gPool5p51_pool51_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0069 : BasePool := (.node gPool5p51_pool51_part_0065
    gPool5p51_pool51_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0070 : BasePool := (.leaf ⟨((-2857, 3526, -4730), (-3526,
    3193, 4510), (4730, 4510, 505)), 4, 4, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0071 : BasePool := (.leaf ⟨((-5273, 3614, -1450), (-3886,
    -4727,
    2350), (250, 2750, 5945)), 4, 4, 19, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0072 : BasePool := (.node gPool5p51_pool51_part_0070
    gPool5p51_pool51_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0073 : BasePool := (.leaf ⟨((3943, 5126, 1070), (-3974,
    2057,
    4790), (3410, -3530, 4345)), 4, 4, 19, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0074 : BasePool := (.leaf ⟨((425, -5294, -3842), (-1570,
    3655,
    -5210), (6350, 1258, -1031)), 4, 5, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0075 : BasePool := (.node gPool5p51_pool51_part_0073
    gPool5p51_pool51_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0076 : BasePool := (.node gPool5p51_pool51_part_0072
    gPool5p51_pool51_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0077 : BasePool := (.node gPool5p51_pool51_part_0069
    gPool5p51_pool51_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0078 : BasePool := (.leaf ⟨((-4985, -2686,
    3302), (-4030, 4615, -2330), (-1370, -3802, -5161)), 4, 5, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0079 : BasePool := (.leaf ⟨((5945, -1850,
    2050), (2570, 1927, -5714), (1010, 5986, 2473)), 4, 5, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0080 : BasePool := (.node gPool5p51_pool51_part_0078
    gPool5p51_pool51_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0081 : BasePool := (.leaf ⟨((6025, -1342,
    -2206), (-2050, 919, -6158), (1570, 6350, 425)), 4, 5, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0082 : BasePool := (.leaf ⟨((2935, 5678, 1454),
    (-4930, 3271, -2822), (-3170, 170, 5735)), 4, 5, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0083 : BasePool := (.node gPool5p51_pool51_part_0081
    gPool5p51_pool51_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0084 : BasePool := (.node gPool5p51_pool51_part_0080
    gPool5p51_pool51_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0085 : BasePool := (.leaf ⟨((-185,
    -5362, -3766), (4270, 2759, -4138), (4970, -2570, 3415)), 4, 5, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0086 : BasePool := (.leaf ⟨((-3095,
    -5770, -310), (-3110, 1367, 5606), (-4870, 2794, -3383)), 4, 5, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0087 : BasePool := (.node gPool5p51_pool51_part_0085
    gPool5p51_pool51_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0088 : BasePool := (.leaf ⟨((5335, -826, -3718), (-3130,
    2695, -5090), (2170, 5918, 1799)), 4, 5, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0089 : BasePool := (.leaf ⟨((5575, 2534, -2338), (-3430,
    3625, -4250), (-350, 4838, 4409)), 4, 5, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0090 : BasePool := (.node gPool5p51_pool51_part_0088
    gPool5p51_pool51_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0091 : BasePool := (.node gPool5p51_pool51_part_0087
    gPool5p51_pool51_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0092 : BasePool := (.node gPool5p51_pool51_part_0084
    gPool5p51_pool51_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0093 : BasePool := (.node gPool5p51_pool51_part_0077
    gPool5p51_pool51_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0094 : BasePool := (.leaf ⟨((6055, -1966, 1562), (-770,
    -5335, -3730), (2390, 3262, -5159)),
    4, 5, 19, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0095 : BasePool := (.leaf ⟨((425, -3842, -5294), (6350,
    -1031, 1258), (-1570, -5210, 3655)), 4, 6,
    3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0096 : BasePool := (.node gPool5p51_pool51_part_0094
    gPool5p51_pool51_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0097 : BasePool := (.leaf ⟨((3305, 3274, 4618), (-4730,
    4535, 170), (-3110, -3418, 4649)), 4, 6,
    4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0098 : BasePool := (.leaf ⟨((-6025, 2206, 1342), (1570,
    425,
    6350), (2050, 6158, -919)), 4, 6, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0099 : BasePool := (.node gPool5p51_pool51_part_0097
    gPool5p51_pool51_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0100 : BasePool := (.node gPool5p51_pool51_part_0096
    gPool5p51_pool51_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0101 : BasePool := (.leaf ⟨((-2935, -1454, -5678),
    (-3170,
    5735, 170), (4930, 2822, -3271)), 4, 6,
    8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0102 : BasePool := (.leaf ⟨((-185, -3766, -5362), (4970,
    3415, -2570), (4270, -4138, 2759)), 4, 6, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0103 : BasePool := (.node gPool5p51_pool51_part_0101
    gPool5p51_pool51_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0104 : BasePool := (.leaf ⟨((6055, 1562, -1966), (2390,
    -5159, 3262), (-770, -3730, -5335)), 4, 6, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0105 : BasePool := (.leaf ⟨((-5635, -920, -3220), (-2024,
    5957, 1840), (2668, 2576, -5405)), 3, 4, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0106 : BasePool := (.node gPool5p51_pool51_part_0104
    gPool5p51_pool51_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0107 : BasePool := (.node gPool5p51_pool51_part_0103
    gPool5p51_pool51_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0108 : BasePool := (.node gPool5p51_pool51_part_0100
    gPool5p51_pool51_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0109 : BasePool := (.leaf ⟨((-5605, -3040, -1520), (3040,
    -3173, -4864), (1520, -4864,
    4123)), 2, 5, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0110 : BasePool := (.leaf ⟨((3325, 5320, -1900), (-1064,
    2755, 5852), (5548, -2660, 2261)),
    2, 3, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0111 : BasePool := (.node gPool5p51_pool51_part_0109
    gPool5p51_pool51_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0112 : BasePool := (.leaf ⟨((-6365, 380, -1520), (1444,
    -1045, -6308), (-608, -6460, 931)),
    3, 2, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0113 : BasePool := (.leaf ⟨((-4635, -4320, -1680),
    (-1248,
    -1125, 6336), (-4464, 4800, -27)), 0, 2,
    16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0114 : BasePool := (.node gPool5p51_pool51_part_0112
    gPool5p51_pool51_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0115 : BasePool := (.node gPool5p51_pool51_part_0111
    gPool5p51_pool51_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0116 : BasePool := (.leaf ⟨((-3655, 2690, -4730), (5110,
    3655, -1870), (1870, -4730,
    -4135)), 2, 0, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0117 : BasePool := (.leaf ⟨((3625, -3430, -4250), (-2350,
    3625, -4930), (4930, 4250,
    775)), 3, 0, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0118 : BasePool := (.node gPool5p51_pool51_part_0116
    gPool5p51_pool51_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0119 : BasePool := (.leaf ⟨((-4131, -708, -5040), (-1692,
    -5931, 2220), (-4800,
    2700, 3555)), 0, 1, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0120 : BasePool := (.leaf ⟨((-4131, -5040, -708), (-4800,
    3555, 2700), (-1692, 2220,
    -5931)), 0, 2, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0121 : BasePool := (.node gPool5p51_pool51_part_0119
    gPool5p51_pool51_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0122 : BasePool := (.node gPool5p51_pool51_part_0118
    gPool5p51_pool51_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0123 : BasePool := (.node gPool5p51_pool51_part_0115
    gPool5p51_pool51_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0124 : BasePool := (.node gPool5p51_pool51_part_0108
    gPool5p51_pool51_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0125 : BasePool := (.node gPool5p51_pool51_part_0093
    gPool5p51_pool51_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0126 : BasePool := (.node gPool5p51_pool51_part_0062
    gPool5p51_pool51_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0127 : BasePool := (.leaf ⟨((-2883, 1980,
    -5544), (4356, -3435, -3492), (-3960, -5220, 195)), 0, 2, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0128 : BasePool := (.leaf ⟨((-4395, 2772,
    3996), (-180, -5475, 3600), (4860, 2304, 3747)), 0, 5, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0129 : BasePool := (.node gPool5p51_pool51_part_0127
    gPool5p51_pool51_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0130 : BasePool := (.leaf ⟨((765, 1896,
    6228), (-1080, -6147, 2004), (6420, -1260, -405)), 0, 5, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0131 : BasePool := (.leaf ⟨((405, -588, -6516),
    (180, -6525, 600), (-6540, -216, -387)), 0, 6, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0132 : BasePool := (.node gPool5p51_pool51_part_0130
    gPool5p51_pool51_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0133 : BasePool := (.node gPool5p51_pool51_part_0129
    gPool5p51_pool51_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0134 : BasePool := (.leaf ⟨((4585, 4670,
    370), (-4570, 4345, 1790), (1030, -1510, 6295)), 3, 0, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0135 : BasePool := (.leaf ⟨((-4125, -4320, -2700),
    (4752, -4515, -36), (-1836, -1980, 5973)), 0, 3, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0136 : BasePool := (.node gPool5p51_pool51_part_0134
    gPool5p51_pool51_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0137 : BasePool := (.leaf ⟨((-405, -588, 6516),
    (180, 6525, 600), (-6540, 216, -387)), 0, 5, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0138 : BasePool := (.leaf ⟨((2115, 5976, 1668), (5880,
    -2493, 1476), (1980, 1020, -6165)), 0, 5, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0139 : BasePool := (.node gPool5p51_pool51_part_0137
    gPool5p51_pool51_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0140 : BasePool := (.node gPool5p51_pool51_part_0136
    gPool5p51_pool51_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0141 : BasePool := (.node gPool5p51_pool51_part_0133
    gPool5p51_pool51_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0142 : BasePool := (.leaf ⟨((-5161,
    -2998, -2710), (4010, -4345, -2830), (-502, -3886, 5255)), 1, 1, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0143 : BasePool := (.leaf ⟨((-649, 6518,
    -250), (5990, 695, 2570), (2582, 26, -6025)), 1, 1, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0144 : BasePool := (.node gPool5p51_pool51_part_0142
    gPool5p51_pool51_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0145 : BasePool := (.leaf ⟨((-3481, -5458,
    -1030), (-370, -985, 6470), (-5542, 3494, 215)), 1, 1, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0146 : BasePool := (.leaf ⟨((-1625, 5038, -3866),
    (-6050, -2441, -638), (-1930, 3410, 5255)), 1, 5, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0147 : BasePool := (.node gPool5p51_pool51_part_0145
    gPool5p51_pool51_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0148 : BasePool := (.node gPool5p51_pool51_part_0144
    gPool5p51_pool51_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0149 : BasePool := (.leaf ⟨((-1415,
    -6278, 1246), (-6070, 1721, 1778), (-2030, -770, -6185)), 1, 5, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0150 : BasePool := (.leaf ⟨((-1625, -3866,
    5038), (-1930, 5255, 3410), (-6050, -638, -2441)), 1, 6, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0151 : BasePool := (.node gPool5p51_pool51_part_0149
    gPool5p51_pool51_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0152 : BasePool := (.leaf ⟨((1415, -1246,
    6278), (2030, 6185, 770), (-6070, 1778, 1721)), 1, 6, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0153 : BasePool := (.leaf ⟨((-4279, 2078, 4510),
    (3730, -2585, 4730), (3278, 5654, 505)), 2, 1, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0154 : BasePool := (.node gPool5p51_pool51_part_0152
    gPool5p51_pool51_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0155 : BasePool := (.node gPool5p51_pool51_part_0151
    gPool5p51_pool51_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0156 : BasePool := (.node gPool5p51_pool51_part_0148
    gPool5p51_pool51_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0157 : BasePool := (.node gPool5p51_pool51_part_0141
    gPool5p51_pool51_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0158 : BasePool := (.leaf ⟨((5575, 3430, 350), (-2534,
    3625,
    4838), (2338, -4250, 4409)), 2, 2, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0159 : BasePool := (.leaf ⟨((5495,
    2330, 2710), (2086, 1945, -5902), (-2902, 5810, 889)), 2, 2, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0160 : BasePool := (.node gPool5p51_pool51_part_0158
    gPool5p51_pool51_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0161 : BasePool := (.leaf ⟨((-3031,
    -2290, -5342), (-158, 6055, -2506), (5810, -1030, -2855)), 2, 3, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0162 : BasePool := (.leaf ⟨((-6553, 50,
    154), (-50, 5305, -3850), (-154, -3850, -5303)), 2, 3, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0163 : BasePool := (.node gPool5p51_pool51_part_0161
    gPool5p51_pool51_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0164 : BasePool := (.node gPool5p51_pool51_part_0160
    gPool5p51_pool51_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0165 : BasePool := (.leaf ⟨((5143,
    2770, -2974), (4030, -2855, 4310), (526, -5210, -3943)), 2, 3, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0166 : BasePool := (.leaf ⟨((-5929,
    -1870, -2078), (1922, -6265, 154), (-2030, -470, 6215)), 2, 3, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0167 : BasePool := (.node gPool5p51_pool51_part_0165
    gPool5p51_pool51_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0168 : BasePool := (.leaf ⟨((4793,
    -2050, -3974), (2750, 5945, 250), (3526, -1850, 5207)), 2, 3, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0169 : BasePool := (.leaf ⟨((-5801, 2290,
    2018), (1282, -2105, 6074), (2770, 5770, 1415)), 2, 3, 19, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0170 : BasePool := (.node gPool5p51_pool51_part_0168
    gPool5p51_pool51_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0171 : BasePool := (.node gPool5p51_pool51_part_0167
    gPool5p51_pool51_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0172 : BasePool := (.node gPool5p51_pool51_part_0164
    gPool5p51_pool51_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0173 : BasePool := (.leaf ⟨((455, -526, -6518), (-6430,
    -1225, -350), (-1190, 6418, -601)), 2, 5, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0174 : BasePool := (.leaf ⟨((-5335, 3446, -1622), (1430,
    -775, -6350), (-3530, -5522, -121)), 2, 5, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0175 : BasePool := (.node gPool5p51_pool51_part_0173
    gPool5p51_pool51_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0176 : BasePool := (.leaf ⟨((-4345, -778, 4846), (-3190,
    -4471, -3578), (3730, -4730, 2585)), 2, 5, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0177 : BasePool := (.leaf ⟨((-5255, 2830, -2710), (-1570,
    2633, 5794), (3590, 5294, -1433)), 2, 5, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0178 : BasePool := (.node gPool5p51_pool51_part_0176
    gPool5p51_pool51_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0179 : BasePool := (.node gPool5p51_pool51_part_0175
    gPool5p51_pool51_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0180 : BasePool := (.leaf ⟨((2951, -2282, 5390), (-5530,
    -3065, 1730), (1918, -5326, -3305)), 3, 1,
    6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0181 : BasePool := (.leaf ⟨((5495, 2710, 2330), (-2902,
    889,
    5810), (2086, -5902, 1945)), 3, 1, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0182 : BasePool := (.node gPool5p51_pool51_part_0180
    gPool5p51_pool51_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0183 : BasePool := (.leaf ⟨((-4279, 4510, 2078), (-3278,
    -505, -5654), (-3730, -4730, 2585)), 3, 2, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0184 : BasePool := (.leaf ⟨((-3017, 5390, 2194), (5650,
    3305, -350), (-1394, 1730, -6167)), 3, 2, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0185 : BasePool := (.node gPool5p51_pool51_part_0183
    gPool5p51_pool51_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0186 : BasePool := (.node gPool5p51_pool51_part_0182
    gPool5p51_pool51_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0187 : BasePool := (.node gPool5p51_pool51_part_0179
    gPool5p51_pool51_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0188 : BasePool := (.node gPool5p51_pool51_part_0172
    gPool5p51_pool51_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0189 : BasePool := (.node gPool5p51_pool51_part_0157
    gPool5p51_pool51_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0190 : BasePool := (.leaf ⟨((-4793, 3974, 2050), (3526,
    5207, -1850), (-2750,
    -250, -5945)), 3, 4, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0191 : BasePool := (.leaf ⟨((455, -6518, -526), (-1190,
    -601, 6418), (-6430, -350,
    -1225)), 3, 6, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0192 : BasePool := (.node gPool5p51_pool51_part_0190
    gPool5p51_pool51_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0193 : BasePool := (.leaf ⟨((-6295, 778, -1654), (1510,
    -1129, -6278), (-1030,
    -6410, 905)), 3, 6, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0194 : BasePool := (.leaf ⟨((6295, -370, -1790), (-590,
    -6487, -734), (-1730, 866,
    -6263)), 3, 6, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0195 : BasePool := (.node gPool5p51_pool51_part_0193
    gPool5p51_pool51_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0196 : BasePool := (.node gPool5p51_pool51_part_0192
    gPool5p51_pool51_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0197 : BasePool := (.leaf ⟨((-2105, -1282, -6074),
    (-2290,
    -5801, 2018),
    (-5770, 2770, 1415)), 3, 6, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0198 : BasePool := (.leaf ⟨((3515, -5320, 1520), (-5320,
    -2755, 2660),
    (-1520, -2660, -5795)), 1, 0, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0199 : BasePool := (.node gPool5p51_pool51_part_0197
    gPool5p51_pool51_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0200 : BasePool := (.leaf ⟨((5405, -2668, 2576), (-3220,
    -5635,
    920), (1840, -2024, -5957)), 1, 5, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0201 : BasePool := (.leaf ⟨((-299, 5980, -2668), (-460,
    2645, 5980),
    (6532, 460, 299)), 2, 3, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0202 : BasePool := (.node gPool5p51_pool51_part_0200
    gPool5p51_pool51_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0203 : BasePool := (.node gPool5p51_pool51_part_0199
    gPool5p51_pool51_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0204 : BasePool := (.node gPool5p51_pool51_part_0196
    gPool5p51_pool51_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0205 : BasePool := (.leaf ⟨((1045, -380, -6460), (1444,
    -6365, 608), (-6308, -1520, -931)), 2, 3, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0206 : BasePool := (.leaf ⟨((4745, 4430, 910), (1370,
    -2665,
    5830), (4310, -4030, -2855)), 2, 0, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0207 : BasePool := (.node gPool5p51_pool51_part_0205
    gPool5p51_pool51_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0208 : BasePool := (.leaf ⟨((4345, -3530, -3410), (3730,
    5335, -770), (3190, -1430, 5545)), 1, 0, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0209 : BasePool := (.leaf ⟨((-4989, -3060, 2952), (-180,
    -4395,
    -4860), (4248, -3780, 3261)), 0, 3, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0210 : BasePool := (.node gPool5p51_pool51_part_0208
    gPool5p51_pool51_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0211 : BasePool := (.node gPool5p51_pool51_part_0207
    gPool5p51_pool51_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0212 : BasePool := (.leaf ⟨((5035, -2204, -3572),
    (-380, -5795, 3040), (-4180, -2128, -4579)), 1, 5, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0213 : BasePool := (.leaf ⟨((5705, -2030, 2510), (2170,
    6185, 70), (-2390, 770, 6055)), 3, 0, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0214 : BasePool := (.node gPool5p51_pool51_part_0212
    gPool5p51_pool51_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0215 : BasePool := (.leaf ⟨((-6075, -1680, -1800), (2448,
    -4635, -3936), (-264, -4320, 4923)), 0, 2, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0216 : BasePool := (.leaf ⟨((3747, -3600, 3996), (-2304,
    -5475, -2772), (4860, 180, -4395)), 0, 2, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0217 : BasePool := (.node gPool5p51_pool51_part_0215
    gPool5p51_pool51_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0218 : BasePool := (.node gPool5p51_pool51_part_0214
    gPool5p51_pool51_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0219 : BasePool := (.node gPool5p51_pool51_part_0211
    gPool5p51_pool51_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0220 : BasePool := (.node gPool5p51_pool51_part_0204
    gPool5p51_pool51_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0221 : BasePool := (.leaf ⟨((3555, -4800, 2700), (-5040,
    -4131, -708), (2220, -1692, -5931)), 0, 5, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0222 : BasePool := (.leaf ⟨((2951, -910, -5782), (3682,
    -4745, 2626), (-4550, -4430, -1625)), 1, 2, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0223 : BasePool := (.node gPool5p51_pool51_part_0221
    gPool5p51_pool51_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0224 : BasePool := (.leaf ⟨((2665, -4430, 4030), (5486,
    3575, 302), (-2402, 3250, 5161)), 1, 3, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0225 : BasePool := (.leaf ⟨((1129, -2330, -6022), (1622,
    -5815, 2554), (-6250, -1930, -425)), 2, 3, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0226 : BasePool := (.node gPool5p51_pool51_part_0224
    gPool5p51_pool51_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0227 : BasePool := (.node gPool5p51_pool51_part_0223
    gPool5p51_pool51_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0228 : BasePool := (.leaf ⟨((4745, -3754, -2522), (1930,
    -1625, 6050), (-4090, -5122, -71)), 2, 5, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0229 : BasePool := (.leaf ⟨((1895, -2890, -5570), (-5990,
    -2567, -706), (-1870, 5294, -3383)), 2, 5, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0230 : BasePool := (.node gPool5p51_pool51_part_0228
    gPool5p51_pool51_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0231 : BasePool := (.leaf ⟨((-1129, 6022, 2330), (6250,
    425,
    1930), (1622, 2554, -5815)), 3, 4, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0232 : BasePool := (.leaf ⟨((5575, 1778, -2954), (-350,
    5879, 2878), (3430, -2290, 5095)), 3, 6, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0233 : BasePool := (.node gPool5p51_pool51_part_0231
    gPool5p51_pool51_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0234 : BasePool := (.node gPool5p51_pool51_part_0230
    gPool5p51_pool51_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0235 : BasePool := (.node gPool5p51_pool51_part_0227
    gPool5p51_pool51_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0236 : BasePool := (.leaf ⟨((-5175, -2070, -3450), (3450,
    -5175, -2070), (-2070, -3450,
    5175)), 0, 0, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0237 : BasePool := (.leaf ⟨((-3705, 5130, -1710), (3078,
    3705, 4446), (4446, 1710, -4503)),
    0, 3, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0238 : BasePool := (.node gPool5p51_pool51_part_0236
    gPool5p51_pool51_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0239 : BasePool := (.leaf ⟨((989, -4048, 5060), (4048,
    -3611, -3680), (5060, 3680, 1955)),
    1, 1, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0240 : BasePool := (.leaf ⟨((989, 5060, -4048), (-5060,
    -1955, -3680), (-4048, 3680, 3611)), 1, 2,
    6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0241 : BasePool := (.node gPool5p51_pool51_part_0239
    gPool5p51_pool51_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0242 : BasePool := (.node gPool5p51_pool51_part_0238
    gPool5p51_pool51_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0243 : BasePool := (.leaf ⟨((-5945, -530, 2710), (2570,
    -3415, 4970), (1010, 5570, 3305)),
    1, 0, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0244 : BasePool := (.leaf ⟨((-3575, -4430, 3250), (-3050,
    -1625, -5570), (4570, -4550, -1175)), 1,
    0, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0245 : BasePool := (.node gPool5p51_pool51_part_0243
    gPool5p51_pool51_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0246 : BasePool := (.leaf ⟨((185, 2030, -6230), (4970,
    -4105, -1190), (-4270, -4690, -1655)),
    2, 0, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0247 : BasePool := (.leaf ⟨((4635, 1680, 4320), (-2448,
    6075, 264), (-3936, -1800, 4923)), 0, 3,
    19, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0248 : BasePool := (.node gPool5p51_pool51_part_0246
    gPool5p51_pool51_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0249 : BasePool := (.node gPool5p51_pool51_part_0245
    gPool5p51_pool51_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0250 : BasePool := (.node gPool5p51_pool51_part_0242
    gPool5p51_pool51_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0251 : BasePool := (.node gPool5p51_pool51_part_0235
    gPool5p51_pool51_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0252 : BasePool := (.node gPool5p51_pool51_part_0220
    gPool5p51_pool51_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0253 : BasePool := (.node gPool5p51_pool51_part_0189
    gPool5p51_pool51_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0254 : BasePool := (.node gPool5p51_pool51_part_0126
    gPool5p51_pool51_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0255 : BasePool := (.leaf ⟨((-2695, 1310,
    -5830), (-1138, -6391, -910), (-5866, 638, 2855)), 1, 4, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0256 : BasePool := (.leaf ⟨((2233, -5330, -3094),
    (-6110, -2345, -370), (-806, 3010, -5767)), 2, 3, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0257 : BasePool := (.node gPool5p51_pool51_part_0255
    gPool5p51_pool51_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0258 : BasePool := (.leaf ⟨((1045, 4940, 4180),
    (-4180, -2717, 4256), (4940, -3344, 2717)), 3, 6, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0259 : BasePool := (.leaf ⟨((-3781, -608, -5320),
    (3040, -5605, -1520), (-4408, -3344, 3515)), 3, 1, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0260 : BasePool := (.node gPool5p51_pool51_part_0258
    gPool5p51_pool51_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0261 : BasePool := (.node gPool5p51_pool51_part_0257
    gPool5p51_pool51_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0262 : BasePool := (.leaf ⟨((-905,
    -4670, 4510), (-170, -4535, -4730), (6490, -770, 505)), 1, 0, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0263 : BasePool := (.leaf ⟨((-295, 4690,
    -4570), (-4310, 3305, 3670), (4930, 3170, 2935)), 3, 0, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0264 : BasePool := (.node gPool5p51_pool51_part_0262
    gPool5p51_pool51_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0265 : BasePool := (.leaf ⟨((-1251, 2868,
    5760), (-5868, 1899, -2220), (-2640, -5580, 2205)), 0, 4, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0266 : BasePool := (.leaf ⟨((3305, -4310,
    -3670), (4690, -295, 4570), (-3170, -4930, 2935)), 3, 0, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0267 : BasePool := (.node gPool5p51_pool51_part_0265
    gPool5p51_pool51_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0268 : BasePool := (.node gPool5p51_pool51_part_0264
    gPool5p51_pool51_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0269 : BasePool := (.node gPool5p51_pool51_part_0261
    gPool5p51_pool51_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0270 : BasePool := (.leaf ⟨((5157, -3624, -1800), (3240,
    5445, -1680), (2424, 432, 6075)), 0, 1, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0271 : BasePool := (.leaf ⟨((215, 530, 6530), (5794,
    -3065,
    58), (3058, 5770, -569)), 1, 3, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0272 : BasePool := (.node gPool5p51_pool51_part_0270
    gPool5p51_pool51_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0273 : BasePool := (.leaf ⟨((-5767, -370, -3094), (-3010,
    2345, 5330), (806, 6110, -2233)), 1, 3, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0274 : BasePool := (.leaf ⟨((1721, 770, -6278), (-1778,
    -6185, -1246), (-6070, 2030, -1415)), 2, 3, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0275 : BasePool := (.node gPool5p51_pool51_part_0273
    gPool5p51_pool51_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0276 : BasePool := (.node gPool5p51_pool51_part_0272
    gPool5p51_pool51_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0277 : BasePool := (.leaf ⟨((2263, -5650, 2434), (3890,
    -695, -5230), (4766, 3250, 3113)), 3, 2, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0278 : BasePool := (.leaf ⟨((-3065, -5326, -2282), (1730,
    -3305, 5390), (-5530, 1918, 2951)), 3, 6, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0279 : BasePool := (.node gPool5p51_pool51_part_0277
    gPool5p51_pool51_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0280 : BasePool := (.leaf ⟨((2695, -5950, 550), (1310,
    1177,
    6314), (-5830, -2486, 1673)), 3, 6, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0281 : BasePool := (.leaf ⟨((253, -5704, 3220), (6440,
    805,
    920), (-1196, 3128, 5635)), 3, 4, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0282 : BasePool := (.node gPool5p51_pool51_part_0280
    gPool5p51_pool51_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0283 : BasePool := (.node gPool5p51_pool51_part_0279
    gPool5p51_pool51_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0284 : BasePool := (.node gPool5p51_pool51_part_0276
    gPool5p51_pool51_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0285 : BasePool := (.node gPool5p51_pool51_part_0269
    gPool5p51_pool51_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0286 : BasePool := (.leaf ⟨((-905, 4510, -4670), (6490,
    505,
    -770), (-170, -4730, -4535)),
    1, 0, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0287 : BasePool := (.leaf ⟨((-2695, -5830, 1310), (-4430,
    985, -4730), (4010, -2830, -4345)), 1, 0,
    2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0288 : BasePool := (.node gPool5p51_pool51_part_0286
    gPool5p51_pool51_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0289 : BasePool := (.leaf ⟨((3305, -3670, -4310), (-3170,
    2935, -4930), (4690, 4570, -295)), 2,
    0, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0290 : BasePool := (.leaf ⟨((-5815, 2830, 1070), (-1930,
    -5255, 3410), (2330, 2710, 5495)), 3, 0, 1,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0291 : BasePool := (.node gPool5p51_pool51_part_0289
    gPool5p51_pool51_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0292 : BasePool := (.node gPool5p51_pool51_part_0288
    gPool5p51_pool51_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0293 : BasePool := (.leaf ⟨((-5767, -3094, -370), (806,
    -2233, 6110), (-3010, 5330, 2345)),
    1, 4, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0294 : BasePool := (.leaf ⟨((215, 6530, 530), (3058,
    -569,
    5770), (5794, 58, -3065)), 1, 4, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0295 : BasePool := (.node gPool5p51_pool51_part_0293
    gPool5p51_pool51_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0296 : BasePool := (.leaf ⟨((-3065, -2282, -5326),
    (-5530,
    2951, 1918), (1730, 5390, -3305)), 2, 5, 3,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0297 : BasePool := (.leaf ⟨((-2455, -5410, 2770), (4670,
    233, 4594), (-3890, 3694, 3767)), 2, 5, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0298 : BasePool := (.node gPool5p51_pool51_part_0296
    gPool5p51_pool51_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0299 : BasePool := (.node gPool5p51_pool51_part_0295
    gPool5p51_pool51_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0300 : BasePool := (.node gPool5p51_pool51_part_0292
    gPool5p51_pool51_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0301 : BasePool := (.leaf ⟨((931, -6308, -1520), (6460,
    1045, -380), (608, -1444, 6365)), 1,
    4, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0302 : BasePool := (.leaf ⟨((-2695, -3130, 5090), (5230,
    1465, 3670), (-2890, 5570, 1895)), 1, 0, 14,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0303 : BasePool := (.node gPool5p51_pool51_part_0301
    gPool5p51_pool51_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0304 : BasePool := (.leaf ⟨((-765, 1080, 6420), (-6120,
    2085, -1080), (-2220, -6120, 765)), 0, 0,
    17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0305 : BasePool := (.leaf ⟨((3173, -3040, -4864), (3040,
    5605, -1520), (4864, -1520, 4123)), 1, 3, 0,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0306 : BasePool := (.node gPool5p51_pool51_part_0304
    gPool5p51_pool51_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0307 : BasePool := (.node gPool5p51_pool51_part_0303
    gPool5p51_pool51_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0308 : BasePool := (.leaf ⟨((55, 250, 6550), (2750, 5945,
    -250), (-5950, 2750, -55)), 1, 0,
    14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0309 : BasePool := (.leaf ⟨((295, -6530, 490), (-6470,
    -215,
    1030), (-1010, -530, -6455)), 1, 0, 16,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0310 : BasePool := (.node gPool5p51_pool51_part_0308
    gPool5p51_pool51_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0311 : BasePool := (.leaf ⟨((1323, 3564, 5340), (6420,
    -765,
    -1080), (36, 5448, -3645)), 0, 1, 17,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0312 : BasePool := (.leaf ⟨((99, -6540, -432), (1260,
    -405,
    6420), (-6432, -180, 1251)), 0, 3, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0313 : BasePool := (.node gPool5p51_pool51_part_0311
    gPool5p51_pool51_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0314 : BasePool := (.node gPool5p51_pool51_part_0310
    gPool5p51_pool51_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0315 : BasePool := (.node gPool5p51_pool51_part_0307
    gPool5p51_pool51_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0316 : BasePool := (.node gPool5p51_pool51_part_0300
    gPool5p51_pool51_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0317 : BasePool := (.node gPool5p51_pool51_part_0285
    gPool5p51_pool51_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0318 : BasePool := (.leaf ⟨((2403, -2004, -5760), (180,
    -6165, 2220), (-6096,
    -972, -2205)), 0, 4, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0319 : BasePool := (.leaf ⟨((3285, 2220, 5220), (5076,
    -3843, -1560), (2532, 4824,
    -3645)), 0, 4, 19, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0320 : BasePool := (.node gPool5p51_pool51_part_0318
    gPool5p51_pool51_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0321 : BasePool := (.leaf ⟨((-2521, -5770, 1822), (6022,
    -2585, 146), (590, 1730,
    6295)), 2, 2, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0322 : BasePool := (.leaf ⟨((-1349, -3800, -5168),
    (-6232,
    -475, 1976), (-1520, 5320,
    -3515)), 1, 3, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0323 : BasePool := (.node gPool5p51_pool51_part_0321
    gPool5p51_pool51_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0324 : BasePool := (.node gPool5p51_pool51_part_0320
    gPool5p51_pool51_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0325 : BasePool := (.leaf ⟨((-1349, -5168, -3800),
    (-1520,
    -3515, 5320),
    (-6232, 1976, -475)), 1, 4, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0326 : BasePool := (.leaf ⟨((-455, 5530, -3490), (6430,
    1015, 770), (1190,
    -3370, -5495)), 2, 0, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0327 : BasePool := (.node gPool5p51_pool51_part_0325
    gPool5p51_pool51_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0328 : BasePool := (.leaf ⟨((805, 6440, -920), (4600,
    -1219,
    -4508),
    (-4600, -92, -4669)), 3, 6, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0329 : BasePool := (.leaf ⟨((-215, 1030, -6470), (-530,
    -6455, -1010),
    (-6530, 490, 295)), 1, 0, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0330 : BasePool := (.node gPool5p51_pool51_part_0328
    gPool5p51_pool51_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0331 : BasePool := (.node gPool5p51_pool51_part_0327
    gPool5p51_pool51_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0332 : BasePool := (.node gPool5p51_pool51_part_0324
    gPool5p51_pool51_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0333 : BasePool := (.leaf ⟨((-2935, 3670, -4570),
    (3170, -3305, -4690), (-4930, -4310, -295)), 3, 0, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0334 : BasePool := (.leaf ⟨((-4055, 50, -5150),
    (-3050, -5305, 2350), (-4150, 3850, 3305)), 3, 0, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0335 : BasePool := (.node gPool5p51_pool51_part_0333
    gPool5p51_pool51_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0336 : BasePool := (.leaf ⟨((939, 6300, 1548),
    (-5220, -195, 3960), (3852, -1800, 4989)), 0, 3, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0337 : BasePool := (.leaf ⟨((-2235, 3096, -5328),
    (-6120, -453, 2304), (720, 5760, 3045)), 0, 6, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0338 : BasePool := (.node gPool5p51_pool51_part_0336
    gPool5p51_pool51_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0339 : BasePool := (.node gPool5p51_pool51_part_0335
    gPool5p51_pool51_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0340 : BasePool := (.leaf ⟨((-3865, 5294,
    58), (-4930, -3625, 2350), (1930, 1342, 6119)), 2, 6, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0341 : BasePool := (.leaf ⟨((5417, -3194, 1850),
    (-394, -3767, -5350), (3670, 4310, -3305)), 3, 1, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0342 : BasePool := (.node gPool5p51_pool51_part_0340
    gPool5p51_pool51_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0343 : BasePool := (.leaf ⟨((6265, 470, 1870),
    (154, 6215, -2078), (-1922, 2030, 5929)), 3, 2, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0344 : BasePool := (.leaf ⟨((-5255, -1570, -3590),
    (-2830, -2633, 5294), (-2710, 5794, 1433)), 3, 6, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0345 : BasePool := (.node gPool5p51_pool51_part_0343
    gPool5p51_pool51_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0346 : BasePool := (.node gPool5p51_pool51_part_0342
    gPool5p51_pool51_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0347 : BasePool := (.node gPool5p51_pool51_part_0339
    gPool5p51_pool51_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0348 : BasePool := (.node gPool5p51_pool51_part_0332
    gPool5p51_pool51_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0349 : BasePool := (.leaf ⟨((697, 2170, -6146), (-5110,
    -3655, -1870), (-4046, 4990, 1303)), 1, 3, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0350 : BasePool := (.leaf ⟨((4391, -4790, -862), (4262,
    4345, -2434), (2350, 1070, 6025)), 3, 2, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0351 : BasePool := (.node gPool5p51_pool51_part_0349
    gPool5p51_pool51_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0352 : BasePool := (.leaf ⟨((295, 6470, -1010), (4310,
    -953,
    -4846), (-4930, -446, -4297)), 3, 6, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0353 : BasePool := (.leaf ⟨((215,
    530, -6530), (5794, -3065, -58), (-3058, -5770, -569)), 2, 2, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0354 : BasePool := (.node gPool5p51_pool51_part_0352
    gPool5p51_pool51_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0355 : BasePool := (.node gPool5p51_pool51_part_0351
    gPool5p51_pool51_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0356 : BasePool := (.leaf ⟨((-5209, 3670, 1538), (838,
    -1465, 6334), (3890, 5230, 695)), 3, 2, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0357 : BasePool := (.leaf ⟨((-5465,
    3470, 1030), (-3614, -5335, -1202), (202, -1570, 6361)), 3, 2, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0358 : BasePool := (.node gPool5p51_pool51_part_0356
    gPool5p51_pool51_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0359 : BasePool := (.leaf ⟨((-3065,
    1730, 5530), (5326, 3305, 1918), (-2282, 5390, -2951)), 3, 2, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0360 : BasePool := (.leaf ⟨((2935, 3670,
    4570), (-3170, -3305, 4690), (4930, -4310, 295)), 1, 0, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0361 : BasePool := (.node gPool5p51_pool51_part_0359
    gPool5p51_pool51_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0362 : BasePool := (.node gPool5p51_pool51_part_0358
    gPool5p51_pool51_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0363 : BasePool := (.node gPool5p51_pool51_part_0355
    gPool5p51_pool51_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0364 : BasePool := (.leaf ⟨((-71, 5122, 4090), (6050,
    1625,
    -1930), (-2522, 3754, -4745)), 1, 1, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0365 : BasePool := (.leaf ⟨((-6365,
    608, 1444), (-1520, -931, -6308), (-380, -6460, 1045)), 3, 5, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0366 : BasePool := (.node gPool5p51_pool51_part_0364
    gPool5p51_pool51_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0367 : BasePool := (.leaf ⟨((-1349,
    -6232, -1520), (3800, 475, -5320), (5168, -1976, 3515)), 3, 1, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0368 : BasePool := (.leaf ⟨((-5355, -3780,
    -60), (-3060, 4395, -3780), (2220, -3060, -5355)), 0, 0, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0369 : BasePool := (.node gPool5p51_pool51_part_0367
    gPool5p51_pool51_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0370 : BasePool := (.node gPool5p51_pool51_part_0366
    gPool5p51_pool51_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0371 : BasePool := (.leaf ⟨((-3261, -4248, -3780),
    (-2952,
    4989, -3060), (4860, 180, -4395)), 0, 1, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0372 : BasePool := (.leaf ⟨((315, -4320, 4920), (2976,
    -4293, -3960), (5832, 2424, 1755)), 0, 4, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0373 : BasePool := (.node gPool5p51_pool51_part_0371
    gPool5p51_pool51_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0374 : BasePool := (.leaf ⟨((1755, 4920, 3960), (3960,
    -4059, 3288), (4920, 1512, -4059)), 0, 5, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0375 : BasePool := (.leaf ⟨((5255, 3890, -470), (3590,
    -5095, -2030), (-1570, 1370, -6215)), 2, 0, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0376 : BasePool := (.node gPool5p51_pool51_part_0374
    gPool5p51_pool51_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0377 : BasePool := (.node gPool5p51_pool51_part_0373
    gPool5p51_pool51_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0378 : BasePool := (.node gPool5p51_pool51_part_0370
    gPool5p51_pool51_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0379 : BasePool := (.node gPool5p51_pool51_part_0363
    gPool5p51_pool51_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0380 : BasePool := (.node gPool5p51_pool51_part_0348
    gPool5p51_pool51_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0381 : BasePool := (.node gPool5p51_pool51_part_0317
    gPool5p51_pool51_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0382 : BasePool := (.leaf ⟨((3415, 530, -5570), (-2570,
    5945, -1010), (4970,
    2710, 3305)), 3, 0, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0383 : BasePool := (.leaf ⟨((-6363, 1560, -216), (-216,
    -1755, -6312), (-1560,
    -6120, 1755)), 0, 3, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0384 : BasePool := (.node gPool5p51_pool51_part_0382
    gPool5p51_pool51_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0385 : BasePool := (.leaf ⟨((405, -6420, 1260), (-6228,
    -765, -1896), (2004,
    -1080, -6147)), 0, 3, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0386 : BasePool := (.leaf ⟨((405, -3780, -5340), (-4380,
    -4131, 2592), (-4860, 3408,
    -2781)), 0, 5, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0387 : BasePool := (.node gPool5p51_pool51_part_0385
    gPool5p51_pool51_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0388 : BasePool := (.node gPool5p51_pool51_part_0384
    gPool5p51_pool51_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0389 : BasePool := (.leaf ⟨((2585, 4730, -3730), (-3578,
    4471, 3190),
    (4846, 778, 4345)), 1, 1, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0390 : BasePool := (.leaf ⟨((3143, 5426, 1910), (-5726,
    2743, 1630), (550,
    -2450, 6055)), 1, 4, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0391 : BasePool := (.node gPool5p51_pool51_part_0389
    gPool5p51_pool51_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0392 : BasePool := (.leaf ⟨((-5417, -1850, 3194), (3670,
    -3305, 4310), (394,
    5350, 3767)), 2, 2, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0393 : BasePool := (.leaf ⟨((-1465, -6334, 838), (-5230,
    695, -3890), (3670, -1538,
    -5209)), 2, 5, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0394 : BasePool := (.node gPool5p51_pool51_part_0392
    gPool5p51_pool51_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0395 : BasePool := (.node gPool5p51_pool51_part_0391
    gPool5p51_pool51_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0396 : BasePool := (.node gPool5p51_pool51_part_0388
    gPool5p51_pool51_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0397 : BasePool := (.leaf ⟨((-5735, 2822, -1454), (170,
    3271,
    5678), (3170, 4930, -2935)), 3, 5, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0398 : BasePool := (.leaf ⟨((-5705, 2390, 2170), (3130,
    3017, 4906),
    (790, 5306, -3767)), 3, 5, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0399 : BasePool := (.node gPool5p51_pool51_part_0397
    gPool5p51_pool51_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0400 : BasePool := (.leaf ⟨((55, -6550, 250), (-5770,
    -167,
    -3106),
    (3110, -194, -5767)), 3, 5, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0401 : BasePool := (.leaf ⟨((-3865, 58, 5294), (1930,
    6119,
    1342), (-4930,
    2350, -3625)), 3, 5, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0402 : BasePool := (.node gPool5p51_pool51_part_0400
    gPool5p51_pool51_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0403 : BasePool := (.node gPool5p51_pool51_part_0399
    gPool5p51_pool51_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0404 : BasePool := (.leaf ⟨((4669, 92, 4600), (-4508,
    -1219,
    4600),
    (920, -6440, -805)), 3, 1, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0405 : BasePool := (.leaf ⟨((-5495, -3490, -770), (1190,
    -455, -6430), (3370,
    -5530, 1015)), 3, 0, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0406 : BasePool := (.node gPool5p51_pool51_part_0404
    gPool5p51_pool51_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0407 : BasePool := (.leaf ⟨((315, 5880, -2880), (-504,
    -2853, -5880),
    (-6528, 504, 315)), 0, 4, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0408 : BasePool := (.leaf ⟨((-4391, 862, 4790), (2350,
    6025,
    1070), (-4262,
    2434, -4345)), 2, 1, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0409 : BasePool := (.node gPool5p51_pool51_part_0407
    gPool5p51_pool51_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0410 : BasePool := (.node gPool5p51_pool51_part_0406
    gPool5p51_pool51_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0411 : BasePool := (.node gPool5p51_pool51_part_0403
    gPool5p51_pool51_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0412 : BasePool := (.node gPool5p51_pool51_part_0396
    gPool5p51_pool51_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0413 : BasePool := (.leaf ⟨((-5205, 3780, 1260),
    (-2268, -4515, 4176), (3276, 2880, 4893)), 0, 2, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0414 : BasePool := (.leaf ⟨((-3285, -1020, 5580),
    (-2844, -5283, -2640), (4908, -3744, 2205)), 0, 4, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0415 : BasePool := (.node gPool5p51_pool51_part_0413
    gPool5p51_pool51_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0416 : BasePool := (.leaf ⟨((1155, 2520,
    -5940), (2520, 5379, 2772), (5940, -2772, -21)), 0, 5, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0417 : BasePool := (.leaf ⟨((-5209, 1538, 3670),
    (-3890, -695, -5230), (-838, -6334, 1465)), 2, 1, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0418 : BasePool := (.node gPool5p51_pool51_part_0416
    gPool5p51_pool51_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0419 : BasePool := (.node gPool5p51_pool51_part_0415
    gPool5p51_pool51_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0420 : BasePool := (.leaf ⟨((-3065,
    5530, 1730), (2282, 2951, -5390), (-5326, -1918, -3305)), 2, 1, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0421 : BasePool := (.leaf ⟨((5865, 414,
    2898), (2070, -5175, -3450), (2070, 4002, -4761)), 0, 6, 20, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0422 : BasePool := (.node gPool5p51_pool51_part_0420
    gPool5p51_pool51_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0423 : BasePool := (.leaf ⟨((-5795,
    2204, 2128), (380, 5035, -4180), (-3040, -3572, -4579)), 3, 6, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0424 : BasePool := (.leaf ⟨((-6295, -1730,
    -590), (-1370, 3065, 5630), (-1210, 5530, -3305)), 4, 0, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0425 : BasePool := (.node gPool5p51_pool51_part_0423
    gPool5p51_pool51_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0426 : BasePool := (.node gPool5p51_pool51_part_0422
    gPool5p51_pool51_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0427 : BasePool := (.node gPool5p51_pool51_part_0419
    gPool5p51_pool51_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0428 : BasePool := (.leaf ⟨((-2781, -2592, -5340), (3408,
    4131, -3780), (4860, -4380, -405)), 0, 4, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0429 : BasePool := (.leaf ⟨((-3415, 4970, -2570), (5570,
    3305, -1010), (530, -2710, -5945)), 2, 0, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0430 : BasePool := (.node gPool5p51_pool51_part_0428
    gPool5p51_pool51_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0431 : BasePool := (.leaf ⟨((2345, 790, 6070), (6110,
    -695,
    -2270), (370, 6470, -985)), 4, 0, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0432 : BasePool := (.leaf ⟨((3305, -5570, -1010), (-4970,
    -3415, 2570), (-2710, -530, -5945)), 4, 0, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0433 : BasePool := (.node gPool5p51_pool51_part_0431
    gPool5p51_pool51_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0434 : BasePool := (.node gPool5p51_pool51_part_0430
    gPool5p51_pool51_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0435 : BasePool := (.leaf ⟨((-4535, 770, 4670), (4730,
    505,
    4510), (170, 6490, -905)), 4, 0, 14,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0436 : BasePool := (.leaf ⟨((-5379, -2772, -2520),
    (-2772,
    -21, 5940), (-2520, 5940, -1155)), 0, 1, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0437 : BasePool := (.node gPool5p51_pool51_part_0435
    gPool5p51_pool51_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0438 : BasePool := (.leaf ⟨((4779, -4380, -972), (-2340,
    -3645, 4920), (-3828, -3240, -4221)), 0, 3, 7,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0439 : BasePool := (.leaf ⟨((-5445, -3240, 1680), (3624,
    -5157, 1800), (432, 2424, 6075)), 0, 4, 3,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0440 : BasePool := (.node gPool5p51_pool51_part_0438
    gPool5p51_pool51_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0441 : BasePool := (.node gPool5p51_pool51_part_0437
    gPool5p51_pool51_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0442 : BasePool := (.node gPool5p51_pool51_part_0434
    gPool5p51_pool51_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0443 : BasePool := (.node gPool5p51_pool51_part_0427
    gPool5p51_pool51_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0444 : BasePool := (.node gPool5p51_pool51_part_0412
    gPool5p51_pool51_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0445 : BasePool := (.leaf ⟨((3771, 4272, 3240), (5328,
    -3429,
    -1680), (600, 3600, -5445)), 0, 4, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0446 : BasePool := (.leaf ⟨((-4893, -4176, 1260), (2880,
    -4515,
    -3780), (3276, -2268, 5205)), 0, 4, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0447 : BasePool := (.node gPool5p51_pool51_part_0445
    gPool5p51_pool51_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0448 : BasePool := (.leaf ⟨((-425, -6350, 1570), (-1930,
    1625, 6050), (-6250, -70, -1975)), 1, 0, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0449 : BasePool := (.leaf ⟨((-6025, 2570, -250), (-2050,
    -4375,
    4430), (1570, 4150, 4825)), 1, 0, 20, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0450 : BasePool := (.node gPool5p51_pool51_part_0448
    gPool5p51_pool51_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0451 : BasePool := (.node gPool5p51_pool51_part_0447
    gPool5p51_pool51_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0452 : BasePool := (.leaf ⟨((5335, 1430, -3530), (-770,
    -5545, -3410), (-3730, 3190, -4345)), 3, 0, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0453 : BasePool := (.leaf ⟨((-2855, 5210, 2770), (5810,
    1945,
    2330), (1030, 3470, -5465)), 3, 0, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0454 : BasePool := (.node gPool5p51_pool51_part_0452
    gPool5p51_pool51_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0455 : BasePool := (.leaf ⟨((6185, 2170, -70), (-2030,
    5705,
    -2510), (-770, 2390, 6055)), 3, 0, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0456 : BasePool := (.leaf ⟨((-4059, 4488, 2520), (5112,
    3141, 2640),
    (600, 3600, -5445)), 0, 1, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0457 : BasePool := (.node gPool5p51_pool51_part_0455
    gPool5p51_pool51_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0458 : BasePool := (.node gPool5p51_pool51_part_0454
    gPool5p51_pool51_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0459 : BasePool := (.node gPool5p51_pool51_part_0451
    gPool5p51_pool51_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0460 : BasePool := (.leaf ⟨((5379, 2520, 2772),
    (-2520, -1155, 5940), (2772, -5940, 21)), 0, 2, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0461 : BasePool := (.leaf ⟨((-3747, 5220, 1296), (3204,
    3435, -4572), (-4320, -1980, -4515)), 0, 3, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0462 : BasePool := (.node gPool5p51_pool51_part_0460
    gPool5p51_pool51_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0463 : BasePool := (.leaf ⟨((-2235, 6120, -720),
    (4248, 2085, 4536), (4464, 1080, -4677)), 0, 3, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0464 : BasePool := (.leaf ⟨((-4131, 3780, 3408), (-4380,
    -405, -4860), (-2592, -5340, 2781)), 0, 3, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0465 : BasePool := (.node gPool5p51_pool51_part_0463
    gPool5p51_pool51_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0466 : BasePool := (.node gPool5p51_pool51_part_0462
    gPool5p51_pool51_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0467 : BasePool := (.leaf ⟨((-765, 6420,
    -1080), (-6228, -405, 2004), (1896, 1260, 6147)), 0, 3, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0468 : BasePool := (.leaf ⟨((-6525, 216, -588),
    (600, 387, -6516), (-180, -6540, -405)), 0, 6, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0469 : BasePool := (.node gPool5p51_pool51_part_0467
    gPool5p51_pool51_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0470 : BasePool := (.leaf ⟨((-5255, 3590, 1570),
    (3890, 5095, 1370), (-470, 2030, -6215)), 3, 0, 20, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0471 : BasePool := (.leaf ⟨((2167, -1694, 5950), (-4606,
    3767, 2750), (-4130, -5090, 55)), 1, 1, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0472 : BasePool := (.node gPool5p51_pool51_part_0470
    gPool5p51_pool51_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0473 : BasePool := (.node gPool5p51_pool51_part_0469
    gPool5p51_pool51_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0474 : BasePool := (.node gPool5p51_pool51_part_0466
    gPool5p51_pool51_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0475 : BasePool := (.node gPool5p51_pool51_part_0459
    gPool5p51_pool51_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0476 : BasePool := (.leaf ⟨((233,
    -6406, 1370), (106, -1367, -6410), (6550, 250, 55)), 1, 1, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0477 : BasePool := (.leaf ⟨((2665, -4430,
    4030), (3842, -2119, -4870), (4594, 4342, 1735)), 1, 1, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0478 : BasePool := (.node gPool5p51_pool51_part_0476
    gPool5p51_pool51_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0479 : BasePool := (.leaf ⟨((-569, 2458,
    -6050), (4150, 4825, 1570), (5042, -3694, -1975)), 1, 1, 20, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0480 : BasePool := (.leaf ⟨((4279, -3278, 3730),
    (4510, 505, -4730), (2078, 5654, 2585)), 1, 1, 20, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0481 : BasePool := (.node gPool5p51_pool51_part_0479
    gPool5p51_pool51_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0482 : BasePool := (.node gPool5p51_pool51_part_0478
    gPool5p51_pool51_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0483 : BasePool := (.leaf ⟨((3767, -5350,
    -394), (-4310, -3305, 3670), (-3194, -1850, -5417)), 1, 2, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0484 : BasePool := (.leaf ⟨((-1399, 530,
    -6382), (5518, 3415, -926), (3250, -5570, -1175)), 1, 2, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0485 : BasePool := (.node gPool5p51_pool51_part_0483
    gPool5p51_pool51_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0486 : BasePool := (.leaf ⟨((1609,
    -3410, 5362), (-238, 5495, 3566), (-6350, -1070, 1225)), 1, 2, 19, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0487 : BasePool := (.leaf ⟨((6151, 1030,
    -2018), (2182, -4265, 4474), (-610, -4870, -4345)), 1, 3, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0488 : BasePool := (.node gPool5p51_pool51_part_0486
    gPool5p51_pool51_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0489 : BasePool := (.node gPool5p51_pool51_part_0485
    gPool5p51_pool51_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0490 : BasePool := (.node gPool5p51_pool51_part_0482
    gPool5p51_pool51_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0491 : BasePool := (.leaf ⟨((-3815, 3370, -4130), (-3254,
    -5495, -1478), (-4222, 1190, 4871)), 1, 3, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0492 : BasePool := (.leaf ⟨((5207, 1850, -3526), (250,
    -5945, -2750), (-3974, 2050, -4793)), 1, 3, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0493 : BasePool := (.node gPool5p51_pool51_part_0491
    gPool5p51_pool51_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0494 : BasePool := (.leaf ⟨((1447, -2570, 5854), (6250,
    -695, -1850), (1346, 5990, 2297)), 1, 3, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0495 : BasePool := (.leaf ⟨((-6473, 1030, -86), (-310,
    -2455, -6070), (-986, -5990, 2473)), 1, 3, 20, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0496 : BasePool := (.node gPool5p51_pool51_part_0494
    gPool5p51_pool51_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0497 : BasePool := (.node gPool5p51_pool51_part_0493
    gPool5p51_pool51_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0498 : BasePool := (.leaf ⟨((5735, 170, 3170), (-2822,
    3271,
    4930), (-1454, -5678, 2935)), 1, 4, 3,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0499 : BasePool := (.leaf ⟨((6439, -602, -1070), (-1190,
    -1655, -6230), (302, 6314, -1735)), 1, 4, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0500 : BasePool := (.node gPool5p51_pool51_part_0498
    gPool5p51_pool51_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0501 : BasePool := (.leaf ⟨((-5753, -446, -3110), (-754,
    -6103, 2270), (-3050, 2350, 5305)), 1, 4, 16,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0502 : BasePool := (.leaf ⟨((5801, -118, 3050), (-2890,
    1895, 5570), (-982, -6274, 1625)), 1, 4, 17,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0503 : BasePool := (.node gPool5p51_pool51_part_0501
    gPool5p51_pool51_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0504 : BasePool := (.node gPool5p51_pool51_part_0500
    gPool5p51_pool51_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0505 : BasePool := (.node gPool5p51_pool51_part_0497
    gPool5p51_pool51_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0506 : BasePool := (.node gPool5p51_pool51_part_0490
    gPool5p51_pool51_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0507 : BasePool := (.node gPool5p51_pool51_part_0475
    gPool5p51_pool51_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0508 : BasePool := (.node gPool5p51_pool51_part_0444
    gPool5p51_pool51_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0509 : BasePool := (.node gPool5p51_pool51_part_0381
    gPool5p51_pool51_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p51_pool51_part_0510 : BasePool := (.node gPool5p51_pool51_part_0254
    gPool5p51_pool51_part_0509)

/-- Generated certificate root. -/
noncomputable def pool51 : BasePool := gPool5p51_pool51_part_0510

theorem pool51_ok : poolValid 19 23 dirs19 dirs23 pool51 = true := by
  decide +kernel

end Sun273568.Quad.Geo5
