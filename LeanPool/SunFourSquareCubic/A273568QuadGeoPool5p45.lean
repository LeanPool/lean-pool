/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable5

/-! # Quad Geo Pool5p45 -/

@[expose] public section

namespace Sun273568.Quad.Geo5
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool45` for the quad geo pool5p45 case. -/
noncomputable abbrev gPool5p45_pool45Part0000 : BasePool := (.leaf ⟨((-6147, -1080, 2004), (1896,
    765, 6228), (-1260, 6420, -405)), 0, 2, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0001 : BasePool := (.leaf ⟨((-387, -5784, -3060), (6120,
    765,
    -2220), (2316, -2988, 5355)), 0, 4, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0002 : BasePool := (.node gPool5p45_pool45Part0000
    gPool5p45_pool45Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0003 : BasePool := (.leaf ⟨((1755, -6120, -1560), (-1560,
    -1989, 6048), (-6120, -1248, -1989)), 0, 5, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0004 : BasePool := (.leaf ⟨((-6295, -1730, 590), (-1370,
    3065, -5630), (1210, -5530, -3305)), 3, 0, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0005 : BasePool := (.node gPool5p45_pool45Part0003
    gPool5p45_pool45Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0006 : BasePool := (.node gPool5p45_pool45Part0002
    gPool5p45_pool45Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0007 : BasePool := (.leaf ⟨((-4677, -4536,
    720), (-1080, 2085, 6120), (-4464, 4248, -2235)), 0, 1, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0008 : BasePool := (.leaf ⟨((-2085, 6120, 1080),
    (-4248, -2235, 4464), (4536, 720, 4677)), 0, 3, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0009 : BasePool := (.node gPool5p45_pool45Part0007
    gPool5p45_pool45Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0010 : BasePool := (.leaf ⟨((-4029, -3528, 3780),
    (3528, -5379, -1260), (3780, 1260, 5205)), 0, 4, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0011 : BasePool := (.leaf ⟨((-6165, -972, 2004), (2220,
    -2205, 5760), (-180, 6096, 2403)), 0, 5, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0012 : BasePool := (.node gPool5p45_pool45Part0010
    gPool5p45_pool45Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0013 : BasePool := (.node gPool5p45_pool45Part0009
    gPool5p45_pool45Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0014 : BasePool := (.node gPool5p45_pool45Part0006
    gPool5p45_pool45Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0015 : BasePool := (.leaf ⟨((2115, 3516,
    -5112), (-3780, 5013, 1884), (4920, 2340, 3645)), 0, 5, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0016 : BasePool := (.leaf ⟨((-4515, -4176, 2268),
    (2880, -4893, -3276), (3780, -1260, 5205)), 0, 6, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0017 : BasePool := (.node gPool5p45_pool45Part0015
    gPool5p45_pool45Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0018 : BasePool := (.leaf ⟨((6165, -2004, 972),
    (180, -2403, -6096), (2220, 5760, -2205)), 0, 6, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0019 : BasePool := (.leaf ⟨((5335, 3530, 1430), (3730,
    -4345, -3190), (-770, 3410, -5545)), 4, 0, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0020 : BasePool := (.node gPool5p45_pool45Part0018
    gPool5p45_pool45Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0021 : BasePool := (.node gPool5p45_pool45Part0017
    gPool5p45_pool45Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0022 : BasePool := (.leaf ⟨((6165, -180,
    2220), (-372, -6525, 504), (2196, -600, -6147)), 0, 2, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0023 : BasePool := (.leaf ⟨((-4437, 1020, 4716),
    (-4284, 2115, -4488), (-2220, -6120, -765)), 0, 3, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0024 : BasePool := (.node gPool5p45_pool45Part0022
    gPool5p45_pool45Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0025 : BasePool := (.leaf ⟨((3645, 3240,
    -4380), (-4920, 4221, -972), (2340, 3828, 4779)), 0, 5, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0026 : BasePool := (.leaf ⟨((5355, -2988, 2316),
    (2220, -765, -6120), (3060, 5784, 387)), 0, 5, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0027 : BasePool := (.node gPool5p45_pool45Part0025
    gPool5p45_pool45Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0028 : BasePool := (.node gPool5p45_pool45Part0024
    gPool5p45_pool45Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0029 : BasePool := (.node gPool5p45_pool45Part0021
    gPool5p45_pool45Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0030 : BasePool := (.node gPool5p45_pool45Part0014
    gPool5p45_pool45Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0031 : BasePool := (.leaf ⟨((-1155, 2520, 5940), (2520,
    -5379, 2772), (5940, 2772, -21)), 0, 6, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0032 : BasePool := (.leaf ⟨((-3645,
    4380, -3240), (-2340, -4779, -3828), (-4920, -972, 4221)), 0, 6, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0033 : BasePool := (.node gPool5p45_pool45Part0031
    gPool5p45_pool45Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0034 : BasePool := (.leaf ⟨((6147, 2220, -504), (2196,
    -6165, -372), (-600, 180, -6525)), 0, 2, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0035 : BasePool := (.leaf ⟨((5959,
    -338, 2710), (610, 6505, -530), (-2662, 734, 5945)), 1, 1, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0036 : BasePool := (.node gPool5p45_pool45Part0034
    gPool5p45_pool45Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0037 : BasePool := (.node gPool5p45_pool45Part0033
    gPool5p45_pool45Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0038 : BasePool := (.leaf ⟨((-5465, 1030, -3470), (-202,
    -6361, -1570), (-3614, -1202, 5335)), 1, 1, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0039 : BasePool := (.leaf ⟨((-4649, 3418, -3110), (-170,
    -4535, -4730), (-4618, -3274, 3305)), 1, 1, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0040 : BasePool := (.node gPool5p45_pool45Part0038
    gPool5p45_pool45Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0041 : BasePool := (.leaf ⟨((1927, -5714, -2570), (-5986,
    -2473, 1010), (-1850, 2050, -5945)), 1, 1, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0042 : BasePool := (.leaf ⟨((4919, 842, 4250), (-4310,
    295,
    4930), (442, -6494, 775)), 1, 1, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0043 : BasePool := (.node gPool5p45_pool45Part0041
    gPool5p45_pool45Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0044 : BasePool := (.node gPool5p45_pool45Part0040
    gPool5p45_pool45Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0045 : BasePool := (.node gPool5p45_pool45Part0037
    gPool5p45_pool45Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0046 : BasePool := (.leaf ⟨((-6025, -250, 2570), (-2582,
    649, -5990), (-26, -6518, -695)), 1, 1,
    15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0047 : BasePool := (.leaf ⟨((-5273, -3614, 1450), (3886,
    -4727, 2350), (-250, 2750, 5945)), 1, 1, 18,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0048 : BasePool := (.node gPool5p45_pool45Part0046
    gPool5p45_pool45Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0049 : BasePool := (.leaf ⟨((3943, -5126, -1070), (3974,
    2057, 4790), (-3410, -3530, 4345)), 1, 1,
    18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0050 : BasePool := (.leaf ⟨((-2857, -3526, 4730), (3526,
    3193, 4510), (-4730, 4510, 505)), 1, 1, 20,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0051 : BasePool := (.node gPool5p45_pool45Part0049
    gPool5p45_pool45Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0052 : BasePool := (.node gPool5p45_pool45Part0048
    gPool5p45_pool45Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0053 : BasePool := (.leaf ⟨((5959, 2710, -338), (2662,
    -5945, -734), (-610, 530, -6505)), 1,
    2, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0054 : BasePool := (.leaf ⟨((4919, 4250, 842), (-442,
    -775,
    6494), (4310, -4930, -295)), 1, 2, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0055 : BasePool := (.node gPool5p45_pool45Part0053
    gPool5p45_pool45Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0056 : BasePool := (.leaf ⟨((1927, -2570, -5714), (1850,
    5945, -2050), (5986, -1010, 2473)), 1, 2, 11,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0057 : BasePool := (.leaf ⟨((3065, -5770, 530), (5546,
    3095,
    1622), (-1678, -310, 6329)), 1, 3, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0058 : BasePool := (.node gPool5p45_pool45Part0056
    gPool5p45_pool45Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0059 : BasePool := (.node gPool5p45_pool45Part0055
    gPool5p45_pool45Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0060 : BasePool := (.node gPool5p45_pool45Part0052
    gPool5p45_pool45Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0061 : BasePool := (.node gPool5p45_pool45Part0045
    gPool5p45_pool45Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0062 : BasePool := (.node gPool5p45_pool45Part0030
    gPool5p45_pool45Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0063 : BasePool := (.leaf ⟨((2455, -4670, -3890), (4174,
    4345, -2582), (4418,
    -1510, 4601)), 1, 3, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0064 : BasePool := (.leaf ⟨((-4759, 2150, 3962), (4438,
    1225, 4666), (790, 6070,
    -2345)), 1, 3, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0065 : BasePool := (.node gPool5p45_pool45Part0063
    gPool5p45_pool45Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0066 : BasePool := (.leaf ⟨((-4409, 4690, -1238), (-3262,
    -4105, -3934), (-3590,
    -2030, 5095)), 1, 3, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0067 : BasePool := (.leaf ⟨((-455, -2330, -6110), (6506,
    455, -658), (658, -6110,
    2281)), 1, 3, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0068 : BasePool := (.node gPool5p45_pool45Part0066
    gPool5p45_pool45Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0069 : BasePool := (.node gPool5p45_pool45Part0065
    gPool5p45_pool45Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0070 : BasePool := (.leaf ⟨((2855, -4030, 4310), (4226,
    -1945, -4618),
    (4118, 4790, 1751)), 1, 3, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0071 : BasePool := (.leaf ⟨((-1415, 5770, 2770), (6074,
    2105, -1282), (-2018,
    2290, -5801)), 1, 3, 20, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0072 : BasePool := (.node gPool5p45_pool45Part0070
    gPool5p45_pool45Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0073 : BasePool := (.leaf ⟨((6167, 1730, 1394), (-350,
    -3305, 5650), (2194,
    -5390, -3017)), 1, 3, 20, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0074 : BasePool := (.leaf ⟨((-4759, 3962, 2150), (790,
    -2345, 6070), (4438, 4666,
    1225)), 1, 4, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0075 : BasePool := (.node gPool5p45_pool45Part0073
    gPool5p45_pool45Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0076 : BasePool := (.node gPool5p45_pool45Part0072
    gPool5p45_pool45Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0077 : BasePool := (.node gPool5p45_pool45Part0069
    gPool5p45_pool45Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0078 : BasePool := (.leaf ⟨((-2455, 3890, 4670), (4418,
    4601,
    -1510), (-4174, 2582, -4345)), 1, 4, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0079 : BasePool := (.leaf ⟨((-4409, -1238, 4690), (-3590,
    5095,
    -2030), (-3262, -3934, -4105)), 1, 4, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0080 : BasePool := (.node gPool5p45_pool45Part0078
    gPool5p45_pool45Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0081 : BasePool := (.leaf ⟨((455, 6110, 2330), (658,
    2281,
    -6110), (-6506, 658, -455)), 1, 4, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0082 : BasePool := (.leaf ⟨((2935, -5678, -1454), (4930,
    3271, -2822),
    (3170, 170, 5735)), 1, 5, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0083 : BasePool := (.node gPool5p45_pool45Part0081
    gPool5p45_pool45Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0084 : BasePool := (.node gPool5p45_pool45Part0080
    gPool5p45_pool45Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0085 : BasePool := (.leaf ⟨((6025, 1342, 2206), (2050,
    919,
    -6158), (-1570, 6350, 425)), 1, 5, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0086 : BasePool := (.leaf ⟨((5945, 1850, -2050), (-2570,
    1927, -5714),
    (-1010, 5986, 2473)), 1, 5, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0087 : BasePool := (.node gPool5p45_pool45Part0085
    gPool5p45_pool45Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0088 : BasePool := (.leaf ⟨((-4985, 2686, -3302), (4030,
    4615, -2330),
    (1370, -3802, -5161)), 1, 5, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0089 : BasePool := (.leaf ⟨((425, 5294, 3842), (1570,
    3655,
    -5210), (-6350,
    1258, -1031)), 1, 5, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0090 : BasePool := (.node gPool5p45_pool45Part0088
    gPool5p45_pool45Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0091 : BasePool := (.node gPool5p45_pool45Part0087
    gPool5p45_pool45Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0092 : BasePool := (.node gPool5p45_pool45Part0084
    gPool5p45_pool45Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0093 : BasePool := (.node gPool5p45_pool45Part0077
    gPool5p45_pool45Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0094 : BasePool := (.leaf ⟨((-3095, 5770, 310),
    (3110, 1367, 5606), (4870, 2794, -3383)), 1, 5, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0095 : BasePool := (.leaf ⟨((-185, 5362, 3766), (-4270,
    2759, -4138), (-4970, -2570, 3415)), 1, 5, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0096 : BasePool := (.node gPool5p45_pool45Part0094
    gPool5p45_pool45Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0097 : BasePool := (.leaf ⟨((5335, 826, 3718), (3130,
    2695, -5090), (-2170, 5918, 1799)), 1, 5, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0098 : BasePool := (.leaf ⟨((-4345, -4474, 2018), (4870,
    -4265,
    1030), (610, 2182, 6151)), 1, 5, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0099 : BasePool := (.node gPool5p45_pool45Part0097
    gPool5p45_pool45Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0100 : BasePool := (.node gPool5p45_pool45Part0096
    gPool5p45_pool45Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0101 : BasePool := (.leaf ⟨((6055, 1966, -1562), (770,
    -5335, -3730), (-2390, 3262, -5159)), 1, 5, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0102 : BasePool := (.leaf ⟨((5575, -2534, 2338), (3430,
    3625, -4250), (350, 4838, 4409)), 1, 5, 19, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0103 : BasePool := (.node gPool5p45_pool45Part0101
    gPool5p45_pool45Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0104 : BasePool := (.leaf ⟨((-2935, 1454, 5678), (3170,
    5735, 170), (-4930, 2822, -3271)), 1, 6, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0105 : BasePool := (.leaf ⟨((-6025, -2206, -1342),
    (-1570,
    425,
    6350), (-2050, 6158, -919)), 1, 6, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0106 : BasePool := (.node gPool5p45_pool45Part0104
    gPool5p45_pool45Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0107 : BasePool := (.node gPool5p45_pool45Part0103
    gPool5p45_pool45Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0108 : BasePool := (.node gPool5p45_pool45Part0100
    gPool5p45_pool45Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0109 : BasePool := (.leaf ⟨((3305, -3274,
    -4618), (4730, 4535, 170), (3110, -3418, 4649)), 1, 6, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0110 : BasePool := (.leaf ⟨((425, 3842, 5294),
    (-6350, -1031, 1258), (1570, -5210, 3655)), 1, 6, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0111 : BasePool := (.node gPool5p45_pool45Part0109
    gPool5p45_pool45Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0112 : BasePool := (.leaf ⟨((-185, 3766, 5362),
    (-4970, 3415, -2570), (-4270, -4138, 2759)), 1, 6, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0113 : BasePool := (.leaf ⟨((6055, -1562, 1966),
    (-2390, -5159, 3262), (770, -3730, -5335)), 1, 6, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0114 : BasePool := (.node gPool5p45_pool45Part0112
    gPool5p45_pool45Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0115 : BasePool := (.node gPool5p45_pool45Part0111
    gPool5p45_pool45Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0116 : BasePool := (.leaf ⟨((-4345,
    2018, -4474), (610, 6151, 2182), (4870, 1030, -4265)), 1, 6, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0117 : BasePool := (.leaf ⟨((2471, -5722,
    -2030), (-2150, 1225, -6070), (5678, 2954, -1415)), 2, 1, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0118 : BasePool := (.node gPool5p45_pool45Part0116
    gPool5p45_pool45Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0119 : BasePool := (.leaf ⟨((-6025,
    -2350, -1070), (2578, -5321, -2830), (146, -3022, 5815)), 2, 1, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0120 : BasePool := (.leaf ⟨((1001,
    -1282, -6350), (5330, 3815, 70), (3682, -5174, 1625)), 2, 1, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0121 : BasePool := (.node gPool5p45_pool45Part0119
    gPool5p45_pool45Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0122 : BasePool := (.node gPool5p45_pool45Part0118
    gPool5p45_pool45Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0123 : BasePool := (.node gPool5p45_pool45Part0115
    gPool5p45_pool45Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0124 : BasePool := (.node gPool5p45_pool45Part0108
    gPool5p45_pool45Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0125 : BasePool := (.node gPool5p45_pool45Part0093
    gPool5p45_pool45Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0126 : BasePool := (.node gPool5p45_pool45Part0062
    gPool5p45_pool45Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0127 : BasePool := (.leaf ⟨((-5305, 3110, -2270), (-1402,
    2039, 6070), (3586, 5398,
    -985)), 2, 1, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0128 : BasePool := (.leaf ⟨((5815, -1070, -2830), (146,
    -6025, 2578), (-3022, -2350,
    -5321)), 2, 2, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0129 : BasePool := (.node gPool5p45_pool45Part0127
    gPool5p45_pool45Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0130 : BasePool := (.leaf ⟨((-2441, 5830, -1738), (-5962,
    -2665, -566), (-1210,
    1370, 6295)), 2, 2, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0131 : BasePool := (.leaf ⟨((-1097, 3130, 5654), (4150,
    -4055, 3050), (4954, 4090,
    -1303)), 2, 2, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0132 : BasePool := (.node gPool5p45_pool45Part0130
    gPool5p45_pool45Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0133 : BasePool := (.node gPool5p45_pool45Part0129
    gPool5p45_pool45Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0134 : BasePool := (.leaf ⟨((-3305, 3670, 4310), (5654,
    1895, 2722), (278,
    5090, -4121)), 2, 2, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0135 : BasePool := (.leaf ⟨((6505, -530, -610), (734,
    5945,
    2662), (338, -2710,
    5959)), 2, 2, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0136 : BasePool := (.node gPool5p45_pool45Part0134
    gPool5p45_pool45Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0137 : BasePool := (.leaf ⟨((985, -6470, -370), (3494,
    215,
    5542), (-5458, -1030,
    3481)), 2, 2, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0138 : BasePool := (.leaf ⟨((5545, -770, 3410), (1694,
    6185,
    -1358), (-3058, 2030, 5431)),
    2, 2, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0139 : BasePool := (.node gPool5p45_pool45Part0137
    gPool5p45_pool45Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0140 : BasePool := (.node gPool5p45_pool45Part0136
    gPool5p45_pool45Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0141 : BasePool := (.node gPool5p45_pool45Part0133
    gPool5p45_pool45Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0142 : BasePool := (.leaf ⟨((-6025, 2570, 250), (-2486,
    -5945, 1202),
    (698, 1010, 6439)), 2, 2, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0143 : BasePool := (.leaf ⟨((3767, 5090, -1694), (-2750,
    55,
    -5950), (-4606,
    4130, 2167)), 2, 2, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0144 : BasePool := (.node gPool5p45_pool45Part0142
    gPool5p45_pool45Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0145 : BasePool := (.leaf ⟨((-1897, 6230, -746), (-6250,
    -1945, -350), (-554,
    610, 6503)), 2, 2, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0146 : BasePool := (.leaf ⟨((-3527, -4970, 2414), (-4970,
    4105, 1190), (-2414, -1190,
    -5977)), 2, 2, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0147 : BasePool := (.node gPool5p45_pool45Part0145
    gPool5p45_pool45Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0148 : BasePool := (.node gPool5p45_pool45Part0144
    gPool5p45_pool45Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0149 : BasePool := (.leaf ⟨((-4727, 2350, -3886), (-2750,
    -5945, -250),
    (-3614, 1450, 5273)), 2, 2, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0150 : BasePool := (.leaf ⟨((-4345, 1070, -4790), (2434,
    6025, -862), (4262,
    -2350, -4391)), 2, 3, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0151 : BasePool := (.node gPool5p45_pool45Part0149
    gPool5p45_pool45Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0152 : BasePool := (.leaf ⟨((503, -5830, -2954), (-1030,
    2855, -5810),
    (6454, 910, -697)), 2, 3, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0153 : BasePool := (.leaf ⟨((4825, -4430, -250), (-3746,
    -4265, 3278), (-2378,
    -2270, -5671)), 2, 3, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0154 : BasePool := (.node gPool5p45_pool45Part0152
    gPool5p45_pool45Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0155 : BasePool := (.node gPool5p45_pool45Part0151
    gPool5p45_pool45Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0156 : BasePool := (.node gPool5p45_pool45Part0148
    gPool5p45_pool45Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0157 : BasePool := (.node gPool5p45_pool45Part0141
    gPool5p45_pool45Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0158 : BasePool := (.leaf ⟨((5593, 2890, 1826),
    (550, 2695, -5950), (-3374, 5230, 2057)), 2, 3, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0159 : BasePool := (.leaf ⟨((-3095, 4870, 3110), (5626,
    1735, 2882), (1318, 4030, -4999)), 2, 3, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0160 : BasePool := (.node gPool5p45_pool45Part0158
    gPool5p45_pool45Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0161 : BasePool := (.leaf ⟨((-3065, 3430, 4670), (4934,
    -1225, 4138), (3038, 5450, -2009)), 2, 3, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0162 : BasePool := (.leaf ⟨((2167, -4130, -4606), (-5950,
    -55,
    -2750), (1694, 5090, -3767)), 2, 3, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0163 : BasePool := (.node gPool5p45_pool45Part0161
    gPool5p45_pool45Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0164 : BasePool := (.node gPool5p45_pool45Part0160
    gPool5p45_pool45Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0165 : BasePool := (.leaf ⟨((1639, -4802, -4150),
    (4670, 3815, -2570), (4298, -2314, 4375)), 2, 4, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0166 : BasePool := (.leaf ⟨((-1735, 6230, -1070),
    (-1478, 679, 6350), (6146, 1922, 1225)), 2, 4, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0167 : BasePool := (.node gPool5p45_pool45Part0165
    gPool5p45_pool45Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0168 : BasePool := (.leaf ⟨((2455, -5990, -1030),
    (-1402, -1639, 6190), (-5914, -2098, -1895)), 2, 4, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0169 : BasePool := (.leaf ⟨((5879, 1778, 2290), (350,
    -5575, 3430), (2878, -2954, -5095)), 2, 4, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0170 : BasePool := (.node gPool5p45_pool45Part0168
    gPool5p45_pool45Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0171 : BasePool := (.node gPool5p45_pool45Part0167
    gPool5p45_pool45Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0172 : BasePool := (.node gPool5p45_pool45Part0164
    gPool5p45_pool45Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0173 : BasePool := (.leaf ⟨((1225,
    -350, -6430), (-6418, -601, -1190), (-526, 6518, -455)), 2, 4, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0174 : BasePool := (.leaf ⟨((2473, -5714,
    -2050), (-5986, -1927, -1850), (1010, 2570, -5945)), 2, 4, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0175 : BasePool := (.node gPool5p45_pool45Part0173
    gPool5p45_pool45Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0176 : BasePool := (.leaf ⟨((4825,
    4150, -1570), (2458, -569, 6050), (3694, -5042, -1975)), 2, 4, 19, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0177 : BasePool := (.leaf ⟨((1175, -6406,
    742), (4570, 295, -4690), (4550, 1358, 4519)), 2, 5, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0178 : BasePool := (.node gPool5p45_pool45Part0176
    gPool5p45_pool45Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0179 : BasePool := (.node gPool5p45_pool45Part0175
    gPool5p45_pool45Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0180 : BasePool := (.leaf ⟨((-3655,
    4382, 3226), (-4990, -4249, 118), (2170, -2390, 5705)), 2, 5, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0181 : BasePool := (.leaf ⟨((6055, 2050,
    -1450), (770, 2087, 6166), (2390, -5866, 1687)), 2, 5, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0182 : BasePool := (.node gPool5p45_pool45Part0180
    gPool5p45_pool45Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0183 : BasePool := (.leaf ⟨((6025, 862,
    -2434), (2350, -4391, 4262), (-1070, -4790, -4345)), 2, 5, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0184 : BasePool := (.leaf ⟨((5305, -3710,
    -1030), (50, -1687, 6334), (-3850, -5134, -1337)), 2, 5, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0185 : BasePool := (.node gPool5p45_pool45Part0183
    gPool5p45_pool45Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0186 : BasePool := (.node gPool5p45_pool45Part0182
    gPool5p45_pool45Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0187 : BasePool := (.node gPool5p45_pool45Part0179
    gPool5p45_pool45Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0188 : BasePool := (.node gPool5p45_pool45Part0172
    gPool5p45_pool45Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0189 : BasePool := (.node gPool5p45_pool45Part0157
    gPool5p45_pool45Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0190 : BasePool := (.leaf ⟨((4345, -4730, 1310), (-1510,
    -2953, -5654), (4670, 3446, -3047)), 2, 5,
    10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0191 : BasePool := (.leaf ⟨((2855, -2770, -5210), (4030,
    5143, -526), (4310, -2974, 3943)), 2, 5, 11,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0192 : BasePool := (.node gPool5p45_pool45Part0190
    gPool5p45_pool45Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0193 : BasePool := (.leaf ⟨((-5095, -2290, 3430), (2030,
    3353, 5254), (-3590, 5146, -1897)), 2, 5,
    11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0194 : BasePool := (.leaf ⟨((3815, -5326, -218), (-5330,
    -3815, -70), (-70, 218, -6551)), 2, 5, 15,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0195 : BasePool := (.node gPool5p45_pool45Part0193
    gPool5p45_pool45Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0196 : BasePool := (.node gPool5p45_pool45Part0192
    gPool5p45_pool45Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0197 : BasePool := (.leaf ⟨((-55, 2750, 5950), (-5090,
    -3767, 1694), (4130, -4606, 2167)),
    2, 5, 20, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0198 : BasePool := (.leaf ⟨((-295, 1358, 6406), (-4690,
    -4519, 742), (4570, -4550, 1175)), 2, 6,
    1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0199 : BasePool := (.node gPool5p45_pool45Part0197
    gPool5p45_pool45Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0200 : BasePool := (.leaf ⟨((4345, -4790, 1070), (3530,
    2057, -5126), (3410, 3974, 3943)), 2, 6,
    4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0201 : BasePool := (.leaf ⟨((4055, -4150, -3050), (-3050,
    -5063, 2834), (-4150, -334, -5063)), 2, 6, 7,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0202 : BasePool := (.node gPool5p45_pool45Part0200
    gPool5p45_pool45Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0203 : BasePool := (.node gPool5p45_pool45Part0199
    gPool5p45_pool45Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0204 : BasePool := (.node gPool5p45_pool45Part0196
    gPool5p45_pool45Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0205 : BasePool := (.leaf ⟨((1175, -2506, -5942), (4570,
    4585, -1030), (4550, -3958,
    2569)), 2, 6, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0206 : BasePool := (.leaf ⟨((-3865, 4502, -2786), (-3130,
    839, 5698), (4270, 4690, 1655)),
    2, 6, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0207 : BasePool := (.node gPool5p45_pool45Part0205
    gPool5p45_pool45Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0208 : BasePool := (.leaf ⟨((-4985, -1322, 4046), (-1030,
    -5671, -3122), (4130, -3010,
    4105)), 2, 6, 20, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0209 : BasePool := (.leaf ⟨((6455, 1010, -530), (-530,
    5353,
    3746), (1010, -3646, 5353)),
    2, 6, 20, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0210 : BasePool := (.node gPool5p45_pool45Part0208
    gPool5p45_pool45Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0211 : BasePool := (.node gPool5p45_pool45Part0207
    gPool5p45_pool45Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0212 : BasePool := (.leaf ⟨((295, 4310, 4930), (-842,
    4919,
    -4250), (-6494, -442,
    775)), 3, 1, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0213 : BasePool := (.leaf ⟨((-1097, 5654, 3130), (4954,
    -1303, 4090), (4150, 3050, -4055)),
    3, 1, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0214 : BasePool := (.node gPool5p45_pool45Part0212
    gPool5p45_pool45Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0215 : BasePool := (.leaf ⟨((-4759, 4438, -790), (-2150,
    -1225, 6070), (3962, 4666, 2345)),
    3, 1, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0216 : BasePool := (.leaf ⟨((-985, 370, 6470), (-5458,
    3481,
    -1030), (-3494, -5542, -215)), 3, 1,
    10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0217 : BasePool := (.node gPool5p45_pool45Part0215
    gPool5p45_pool45Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0218 : BasePool := (.node gPool5p45_pool45Part0214
    gPool5p45_pool45Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0219 : BasePool := (.node gPool5p45_pool45Part0211
    gPool5p45_pool45Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0220 : BasePool := (.node gPool5p45_pool45Part0204
    gPool5p45_pool45Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0221 : BasePool := (.leaf ⟨((6505, -610, -530), (338,
    5959,
    -2710),
    (734, 2662, 5945)), 3, 1, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0222 : BasePool := (.leaf ⟨((-3305, 4310, 3670), (278,
    -4121, 5090), (5654,
    2722, 1895)), 3, 1, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0223 : BasePool := (.node gPool5p45_pool45Part0221
    gPool5p45_pool45Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0224 : BasePool := (.leaf ⟨((-695, 3890, 5230), (-1538,
    -5209, 3670), (6334,
    -838, 1465)), 3, 1, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0225 : BasePool := (.leaf ⟨((2855, -5810, -1030), (-5342,
    -3031, 2290), (-2506,
    -158, -6055)), 3, 1, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0226 : BasePool := (.node gPool5p45_pool45Part0224
    gPool5p45_pool45Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0227 : BasePool := (.node gPool5p45_pool45Part0223
    gPool5p45_pool45Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0228 : BasePool := (.leaf ⟨((5545, 3410, -770), (-3058,
    5431,
    2030), (1694, -1358, 6185)), 3, 1, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0229 : BasePool := (.leaf ⟨((4727, 3886, -2350), (3614,
    -5273, -1450),
    (-2750, -250, -5945)), 3, 1, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0230 : BasePool := (.node gPool5p45_pool45Part0228
    gPool5p45_pool45Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0231 : BasePool := (.leaf ⟨((-4535, 4670, -770), (3682,
    4151, 3490),
    (2974, 1982, -5495)), 3, 1, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0232 : BasePool := (.leaf ⟨((-6025, 250, 2570), (698,
    6439,
    1010), (-2486,
    1202, -5945)), 3, 1, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0233 : BasePool := (.node gPool5p45_pool45Part0231
    gPool5p45_pool45Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0234 : BasePool := (.node gPool5p45_pool45Part0230
    gPool5p45_pool45Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0235 : BasePool := (.node gPool5p45_pool45Part0227
    gPool5p45_pool45Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0236 : BasePool := (.leaf ⟨((3527, -2414, 4970), (2414,
    5977, 1190), (-4970, 1190, 4105)), 3, 1, 19, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0237 : BasePool := (.leaf ⟨((3767, -1694, 5090), (-4606,
    2167,
    4130), (-2750, -5950, 55)), 3, 1, 20, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0238 : BasePool := (.node gPool5p45_pool45Part0236
    gPool5p45_pool45Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0239 : BasePool := (.leaf ⟨((-2471, 2030, 5722), (-5678,
    1415,
    -2954), (-2150, -6070, 1225)), 3, 2, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0240 : BasePool := (.leaf ⟨((-4825, 1570, -4150), (-3394,
    -5255,
    1958), (-2858, 3590, 4681)), 3, 2, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0241 : BasePool := (.node gPool5p45_pool45Part0239
    gPool5p45_pool45Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0242 : BasePool := (.node gPool5p45_pool45Part0238
    gPool5p45_pool45Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0243 : BasePool := (.leaf ⟨((-5305, -2270, 3110),
    (-3586, 985, -5398), (1402, -6070, -2039)), 3, 2, 20, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0244 : BasePool := (.leaf ⟨((-1639, 4150, 4802), (4298,
    4375, -2314), (-4670, 2570, -3815)), 3, 3, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0245 : BasePool := (.node gPool5p45_pool45Part0243
    gPool5p45_pool45Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0246 : BasePool := (.leaf ⟨((5879, 2290, 1778), (2878,
    -5095, -2954), (350, 3430, -5575)), 3, 3, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0247 : BasePool := (.leaf ⟨((-4985, -4030, -1370), (2686,
    -4615, 3802), (-3302, 2330, 5161)), 3, 3, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0248 : BasePool := (.node gPool5p45_pool45Part0246
    gPool5p45_pool45Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0249 : BasePool := (.node gPool5p45_pool45Part0245
    gPool5p45_pool45Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0250 : BasePool := (.node gPool5p45_pool45Part0242
    gPool5p45_pool45Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0251 : BasePool := (.node gPool5p45_pool45Part0235
    gPool5p45_pool45Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0252 : BasePool := (.node gPool5p45_pool45Part0220
    gPool5p45_pool45Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0253 : BasePool := (.node gPool5p45_pool45Part0189
    gPool5p45_pool45Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0254 : BasePool := (.node gPool5p45_pool45Part0126
    gPool5p45_pool45Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0255 : BasePool := (.leaf ⟨((-2473, 2050, 5714), (1010,
    -5945, 2570), (5986, 1850, 1927)), 3, 3,
    13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0256 : BasePool := (.leaf ⟨((-2665, 5830, 1370), (-1126,
    985, -6382), (-5882, -2830, 601)), 3, 3, 16,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0257 : BasePool := (.node gPool5p45_pool45Part0255
    gPool5p45_pool45Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0258 : BasePool := (.leaf ⟨((-4345, -4790, 1070), (-4262,
    4391, 2350), (-2434, 862, -6025)), 3, 4,
    5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0259 : BasePool := (.leaf ⟨((-503, 2954, 5830), (-6454,
    697,
    -910), (-1030, -5810, 2855)), 3, 4, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0260 : BasePool := (.node gPool5p45_pool45Part0258
    gPool5p45_pool45Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0261 : BasePool := (.node gPool5p45_pool45Part0257
    gPool5p45_pool45Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0262 : BasePool := (.leaf ⟨((4825, -250, -4430), (2378,
    5671, 2270), (3746, -3278, 4265)), 3, 4, 9,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0263 : BasePool := (.leaf ⟨((-1945, 610, 6230), (6098,
    -1289, 2030), (1414, 6398, -185)), 3, 4, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0264 : BasePool := (.node gPool5p45_pool45Part0262
    gPool5p45_pool45Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0265 : BasePool := (.leaf ⟨((5417, 394, -3670), (3194,
    -3767, 4310), (-1850, -5350, -3305)), 3, 4, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0266 : BasePool := (.leaf ⟨((-2057, 1826, 5950), (3374,
    5593, -550), (-5230, 2890, -2695)), 3, 4, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0267 : BasePool := (.node gPool5p45_pool45Part0265
    gPool5p45_pool45Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0268 : BasePool := (.node gPool5p45_pool45Part0264
    gPool5p45_pool45Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0269 : BasePool := (.node gPool5p45_pool45Part0261
    gPool5p45_pool45Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0270 : BasePool := (.leaf ⟨((2167, -4606, -4130), (-1694,
    3767, -5090), (5950, 2750, 55)),
    3, 4, 19, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0271 : BasePool := (.leaf ⟨((3065, -4670, -3430), (-3038,
    2009, -5450), (4934, 4138, -1225)), 3,
    4, 20, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0272 : BasePool := (.node gPool5p45_pool45Part0270
    gPool5p45_pool45Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0273 : BasePool := (.leaf ⟨((4055, -3050, -4150), (-4150,
    -5063, -334), (-3050, 2834,
    -5063)), 3, 5, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0274 : BasePool := (.leaf ⟨((6215, 1342, -1594), (1570,
    281,
    6358), (1370, -6410, -55)), 3,
    5, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0275 : BasePool := (.node gPool5p45_pool45Part0273
    gPool5p45_pool45Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0276 : BasePool := (.node gPool5p45_pool45Part0272
    gPool5p45_pool45Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0277 : BasePool := (.leaf ⟨((-4345, -1070, 4790), (3410,
    3943, 3974), (-3530, 5126,
    -2057)), 3, 5, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0278 : BasePool := (.leaf ⟨((-6455, 530, -1010), (-1010,
    -5353, 3646), (-530, 3746, 5353)),
    3, 5, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0279 : BasePool := (.node gPool5p45_pool45Part0277
    gPool5p45_pool45Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0280 : BasePool := (.leaf ⟨((4985, -4046, 1322), (-4130,
    -4105, 3010), (-1030, -3122,
    -5671)), 3, 5, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0281 : BasePool := (.leaf ⟨((5495, -3410, 1070), (3490,
    4697, -2954), (770, 3046, 5753)),
    3, 5, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0282 : BasePool := (.node gPool5p45_pool45Part0280
    gPool5p45_pool45Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0283 : BasePool := (.node gPool5p45_pool45Part0279
    gPool5p45_pool45Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0284 : BasePool := (.node gPool5p45_pool45Part0276
    gPool5p45_pool45Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0285 : BasePool := (.node gPool5p45_pool45Part0269
    gPool5p45_pool45Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0286 : BasePool := (.leaf ⟨((3865, 2786, -4502), (-4270,
    -1655,
    -4690), (-3130, 5698, 839)), 3, 5, 19, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0287 : BasePool := (.leaf ⟨((6055, -1450, 2050), (2390,
    1687, -5866),
    (770, 6166, 2087)), 3, 6, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0288 : BasePool := (.node gPool5p45_pool45Part0286
    gPool5p45_pool45Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0289 : BasePool := (.leaf ⟨((3655, -3226, -4382), (-2170,
    -5705, 2390),
    (-4990, 118, -4249)), 3, 6, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0290 : BasePool := (.leaf ⟨((-1175, -742, 6406), (-4550,
    -4519, -1358), (4570,
    -4690, 295)), 3, 6, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0291 : BasePool := (.node gPool5p45_pool45Part0289
    gPool5p45_pool45Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0292 : BasePool := (.node gPool5p45_pool45Part0288
    gPool5p45_pool45Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0293 : BasePool := (.leaf ⟨((6025, -2434, 862), (-1070,
    -4345,
    -4790), (2350, 4262, -4391)), 3, 6, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0294 : BasePool := (.leaf ⟨((-5095, 3430, -2290), (-3590,
    -1897,
    5146), (2030, 5254, 3353)), 3, 6, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0295 : BasePool := (.node gPool5p45_pool45Part0293
    gPool5p45_pool45Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0296 : BasePool := (.leaf ⟨((-3305, 5570, -1010), (-5150,
    -2473, 3214), (2350, 2414, 5623)), 3, 6, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0297 : BasePool := (.leaf ⟨((5095, -4090, -530), (-1370,
    -2473,
    5914), (-3890, -4486, -2777)), 3, 6, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0298 : BasePool := (.node gPool5p45_pool45Part0296
    gPool5p45_pool45Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0299 : BasePool := (.node gPool5p45_pool45Part0295
    gPool5p45_pool45Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0300 : BasePool := (.node gPool5p45_pool45Part0292
    gPool5p45_pool45Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0301 : BasePool := (.leaf ⟨((5945, -2750,
    -250), (2050, 4793, -3974), (1850, 3526, 5207)), 3, 6, 20, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0302 : BasePool := (.leaf ⟨((4727, -3614, -2750),
    (3886, 5273, -250), (2350, -1450, 5945)), 4, 1, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0303 : BasePool := (.node gPool5p45_pool45Part0301
    gPool5p45_pool45Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0304 : BasePool := (.leaf ⟨((-4873, 3886, -2030),
    (3886, 2423, -4690), (-2030, -4690, -4105)), 4, 1, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0305 : BasePool := (.leaf ⟨((3865, -1930, -4930), (58,
    6119, -2350), (5294, 1342, 3625)), 4, 1, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0306 : BasePool := (.node gPool5p45_pool45Part0304
    gPool5p45_pool45Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0307 : BasePool := (.node gPool5p45_pool45Part0303
    gPool5p45_pool45Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0308 : BasePool := (.leaf ⟨((-4471, -4178,
    2350), (-2270, -985, -6070), (4222, -4954, -775)), 4, 1, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0309 : BasePool := (.leaf ⟨((3767, -1694,
    -5090), (-4606, 2167, -4130), (2750, 5950, 55)), 4, 1, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0310 : BasePool := (.node gPool5p45_pool45Part0308
    gPool5p45_pool45Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0311 : BasePool := (.leaf ⟨((5593, 3374,
    -550), (1826, -2057, 5950), (2890, -5230, -2695)), 4, 1, 20, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0312 : BasePool := (.leaf ⟨((103, 6554, 50),
    (-4054, 103, -5150), (-5150, 50, 4055)), 4, 1, 20, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0313 : BasePool := (.node gPool5p45_pool45Part0311
    gPool5p45_pool45Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0314 : BasePool := (.node gPool5p45_pool45Part0310
    gPool5p45_pool45Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0315 : BasePool := (.node gPool5p45_pool45Part0307
    gPool5p45_pool45Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0316 : BasePool := (.node gPool5p45_pool45Part0300
    gPool5p45_pool45Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0317 : BasePool := (.node gPool5p45_pool45Part0285
    gPool5p45_pool45Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0318 : BasePool := (.leaf ⟨((4727, -2750, -3614), (2350,
    5945, -1450), (3886, -250, 5273)), 4, 2, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0319 : BasePool := (.leaf ⟨((3865, -4930, -1930), (5294,
    3625, 1342), (58, -2350, 6119)), 4, 2, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0320 : BasePool := (.node gPool5p45_pool45Part0318
    gPool5p45_pool45Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0321 : BasePool := (.leaf ⟨((-5593, 550, -3374), (2890,
    -2695, -5230), (-1826, -5950, 2057)), 4, 2, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0322 : BasePool := (.leaf ⟨((-4121, 4430, 2522), (-4622,
    -4615, 554), (2150, -1430, 6025)), 4, 2, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0323 : BasePool := (.node gPool5p45_pool45Part0321
    gPool5p45_pool45Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0324 : BasePool := (.node gPool5p45_pool45Part0320
    gPool5p45_pool45Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0325 : BasePool := (.leaf ⟨((3991, 1190, -5062), (-4438,
    4105, -2534), (2710, 4970, 3305)), 4, 2,
    16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0326 : BasePool := (.leaf ⟨((631, -4870, -4342), (842,
    -4265, 4906), (-6470, -1030, 215)), 4, 2, 18,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0327 : BasePool := (.node gPool5p45_pool45Part0325
    gPool5p45_pool45Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0328 : BasePool := (.leaf ⟨((3143, 550, -5726), (1910,
    6055,
    1630), (5426, -2450, 2743)), 4, 2, 20,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0329 : BasePool := (.leaf ⟨((-1559, 4730, 4262), (-6362,
    -985, -1234), (-250, -4430, 4825)), 4, 3, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0330 : BasePool := (.node gPool5p45_pool45Part0328
    gPool5p45_pool45Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0331 : BasePool := (.node gPool5p45_pool45Part0327
    gPool5p45_pool45Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0332 : BasePool := (.node gPool5p45_pool45Part0324
    gPool5p45_pool45Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0333 : BasePool := (.leaf ⟨((4457, 2290, -4226), (3470,
    2455, 4990), (3326, -5630, 457)), 4,
    3, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0334 : BasePool := (.leaf ⟨((-6553, -50, 154), (50, 5305,
    3850), (-154, 3850, -5303)), 4, 3, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0335 : BasePool := (.node gPool5p45_pool45Part0333
    gPool5p45_pool45Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0336 : BasePool := (.leaf ⟨((4409, -4250, 2338), (-4838,
    -3625, 2534), (-350, -3430, -5575)), 4, 3, 5,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0337 : BasePool := (.leaf ⟨((4871, 2050, -3878), (1778,
    4375, 4546), (4010, -4430, 2695)), 4, 3, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0338 : BasePool := (.node gPool5p45_pool45Part0336
    gPool5p45_pool45Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0339 : BasePool := (.node gPool5p45_pool45Part0335
    gPool5p45_pool45Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0340 : BasePool := (.leaf ⟨((4457, -4226, 2290), (-3326,
    -457, 5630), (-3470, -4990, -2455)), 4, 4,
    1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0341 : BasePool := (.leaf ⟨((4409, 2338, -4250), (350,
    5575,
    3430), (4838, -2534, 3625)), 4, 4, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0342 : BasePool := (.node gPool5p45_pool45Part0340
    gPool5p45_pool45Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0343 : BasePool := (.leaf ⟨((-2393, 6074, 590), (3274,
    743,
    5630), (5150, 2350, -3305)), 4, 4, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0344 : BasePool := (.leaf ⟨((-4871, 3878, -2050), (4010,
    2695, -4430), (-1778, -4546, -4375)), 4, 4, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0345 : BasePool := (.node gPool5p45_pool45Part0343
    gPool5p45_pool45Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0346 : BasePool := (.node gPool5p45_pool45Part0342
    gPool5p45_pool45Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0347 : BasePool := (.node gPool5p45_pool45Part0339
    gPool5p45_pool45Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0348 : BasePool := (.node gPool5p45_pool45Part0332
    gPool5p45_pool45Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0349 : BasePool := (.leaf ⟨((-5047, 3646, 2050), (3346,
    5447, -1450), (-2510, -70,
    -6055)), 4, 4, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0350 : BasePool := (.leaf ⟨((4745, -4310, -1370), (-2998,
    -1511, -5630), (3386, 4702,
    -3065)), 4, 4, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0351 : BasePool := (.node gPool5p45_pool45Part0349
    gPool5p45_pool45Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0352 : BasePool := (.leaf ⟨((-2473, 5914, -1370), (4486,
    2777, 3890), (4090, 530,
    -5095)), 4, 4, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0353 : BasePool := (.leaf ⟨((5705, -2978, 1246), (610,
    3479,
    5522), (-3170, -4690, 3305)),
    4, 5, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0354 : BasePool := (.node gPool5p45_pool45Part0352
    gPool5p45_pool45Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0355 : BasePool := (.node gPool5p45_pool45Part0351
    gPool5p45_pool45Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0356 : BasePool := (.leaf ⟨((3815, -4802, 2314), (4670,
    1639, -4298), (2570, 4150,
    4375)), 4, 5, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0357 : BasePool := (.leaf ⟨((905, -3758, -5294), (-4510,
    3481, -3242), (4670, 4090,
    -2105)), 4, 5, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0358 : BasePool := (.node gPool5p45_pool45Part0356
    gPool5p45_pool45Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0359 : BasePool := (.leaf ⟨((5735, -2186, 2302), (-170,
    4535, 4730), (-3170,
    -4198, 3911)), 4, 5, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0360 : BasePool := (.leaf ⟨((2855, -4226, -4118), (-4030,
    1945, -4790), (4310, 4618,
    -1751)), 4, 5, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0361 : BasePool := (.node gPool5p45_pool45Part0359
    gPool5p45_pool45Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0362 : BasePool := (.node gPool5p45_pool45Part0358
    gPool5p45_pool45Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0363 : BasePool := (.node gPool5p45_pool45Part0355
    gPool5p45_pool45Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0364 : BasePool := (.leaf ⟨((-4585, 3514, -3098), (1030,
    4985,
    4130), (4570, 2402, -4039)), 4, 5, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0365 : BasePool := (.leaf ⟨((2855, 2506, -5342), (1030,
    -6055, -2290),
    (-5810, 158, -3031)), 4, 5, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0366 : BasePool := (.node gPool5p45_pool45Part0364
    gPool5p45_pool45Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0367 : BasePool := (.leaf ⟨((3095, -3710, -4430), (2030,
    -4007,
    4774), (-5410, -3626, -743)), 4, 5, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0368 : BasePool := (.leaf ⟨((-5335, 1834, -3338), (2170,
    6185, -70),
    (3130, -1162, -5641)), 4, 5, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0369 : BasePool := (.node gPool5p45_pool45Part0367
    gPool5p45_pool45Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0370 : BasePool := (.node gPool5p45_pool45Part0366
    gPool5p45_pool45Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0371 : BasePool := (.leaf ⟨((2585, 1546, -5822), (5770,
    -2455, 1910), (-1730, -5878, -2329)), 4, 5, 20, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0372 : BasePool := (.leaf ⟨((3305, 2710, -4970), (3850,
    3143,
    4274), (4150, -5074, -7)), 4, 5, 20, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0373 : BasePool := (.node gPool5p45_pool45Part0371
    gPool5p45_pool45Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0374 : BasePool := (.leaf ⟨((3815, 2314, -4802), (2570,
    4375,
    4150), (4670, -4298, 1639)), 4, 6, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0375 : BasePool := (.leaf ⟨((2855, -4118, -4226), (4310,
    -1751, 4618),
    (-4030, -4790, 1945)), 4, 6, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0376 : BasePool := (.node gPool5p45_pool45Part0374
    gPool5p45_pool45Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0377 : BasePool := (.node gPool5p45_pool45Part0373
    gPool5p45_pool45Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0378 : BasePool := (.node gPool5p45_pool45Part0370
    gPool5p45_pool45Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0379 : BasePool := (.node gPool5p45_pool45Part0363
    gPool5p45_pool45Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0380 : BasePool := (.node gPool5p45_pool45Part0348
    gPool5p45_pool45Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0381 : BasePool := (.node gPool5p45_pool45Part0317
    gPool5p45_pool45Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0382 : BasePool := (.leaf ⟨((5705, 1246, -2978), (-3170,
    3305, -4690), (610, 5522, 3479)), 4, 6, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0383 : BasePool := (.leaf ⟨((-905,
    5294, 3758), (4670, -2105, 4090), (4510, 3242, -3481)), 4, 6, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0384 : BasePool := (.node gPool5p45_pool45Part0382
    gPool5p45_pool45Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0385 : BasePool := (.leaf ⟨((-3305,
    4970, -2710), (-4150, 7, 5074), (3850, 4274, 3143)), 4, 6, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0386 : BasePool := (.leaf ⟨((-4825, -2858,
    3394), (-4150, 4681, -1958), (-1570, -3590, -5255)), 4, 6, 19, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0387 : BasePool := (.node gPool5p45_pool45Part0385
    gPool5p45_pool45Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0388 : BasePool := (.node gPool5p45_pool45Part0384
    gPool5p45_pool45Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0389 : BasePool := (.leaf ⟨((-5545, -1430, 3190), (-3190,
    -377, -5714), (1430, -6386, -377)), 4, 6, 19, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0390 : BasePool := (.leaf ⟨((-5635, 920, 3220), (2024,
    5957,
    1840), (-2668, 2576, -5405)), 2, 1, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0391 : BasePool := (.node gPool5p45_pool45Part0389
    gPool5p45_pool45Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0392 : BasePool := (.leaf ⟨((-5605, 3040, 1520), (-3040,
    -3173, -4864), (-1520, -4864, 4123)), 3, 5, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0393 : BasePool := (.leaf ⟨((-6365, -380, 1520), (-1444,
    -1045, -6308), (608, -6460, 931)), 2, 3, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0394 : BasePool := (.node gPool5p45_pool45Part0392
    gPool5p45_pool45Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0395 : BasePool := (.node gPool5p45_pool45Part0391
    gPool5p45_pool45Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0396 : BasePool := (.node gPool5p45_pool45Part0388
    gPool5p45_pool45Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0397 : BasePool := (.leaf ⟨((3325, -5320, 1900), (1064,
    2755, 5852), (-5548, -2660, 2261)), 3, 2,
    0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0398 : BasePool := (.leaf ⟨((-4635, 4320, 1680), (1248,
    -1125, 6336), (4464, 4800, -27)), 0, 3, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0399 : BasePool := (.node gPool5p45_pool45Part0397
    gPool5p45_pool45Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0400 : BasePool := (.leaf ⟨((3625, 3430, 4250), (2350,
    3625,
    -4930), (-4930, 4250, 775)), 2, 0, 20, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0401 : BasePool := (.leaf ⟨((-3655, -2690, 4730), (-5110,
    3655, -1870), (-1870, -4730, -4135)), 3, 0, 20, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0402 : BasePool := (.node gPool5p45_pool45Part0400
    gPool5p45_pool45Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0403 : BasePool := (.node gPool5p45_pool45Part0399
    gPool5p45_pool45Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0404 : BasePool := (.leaf ⟨((-2883, -1980, 5544), (-4356,
    -3435, -3492), (3960, -5220, 195)), 0, 3,
    9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0405 : BasePool := (.leaf ⟨((-4131, 5040, 708), (4800,
    3555,
    2700), (1692, 2220, -5931)), 0, 3, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0406 : BasePool := (.node gPool5p45_pool45Part0404
    gPool5p45_pool45Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0407 : BasePool := (.leaf ⟨((-4131, 708, 5040), (1692,
    -5931, 2220), (4800, 2700, 3555)), 0, 4, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0408 : BasePool := (.leaf ⟨((-4395, -2772, -3996), (180,
    -5475, 3600), (-4860, 2304, 3747)), 0, 5, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0409 : BasePool := (.node gPool5p45_pool45Part0407
    gPool5p45_pool45Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0410 : BasePool := (.node gPool5p45_pool45Part0406
    gPool5p45_pool45Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0411 : BasePool := (.node gPool5p45_pool45Part0403
    gPool5p45_pool45Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0412 : BasePool := (.node gPool5p45_pool45Part0396
    gPool5p45_pool45Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0413 : BasePool := (.leaf ⟨((765, -1896, -6228), (1080,
    -6147, 2004), (-6420, -1260,
    -405)), 0, 5, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0414 : BasePool := (.leaf ⟨((405, 588, 6516), (-180,
    -6525,
    600), (6540, -216, -387)), 0,
    6, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0415 : BasePool := (.node gPool5p45_pool45Part0413
    gPool5p45_pool45Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0416 : BasePool := (.leaf ⟨((4585, -4670, -370), (4570,
    4345, 1790), (-1030, -1510, 6295)), 2,
    0, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0417 : BasePool := (.leaf ⟨((-4125, 4320, 2700), (-4752,
    -4515, -36), (1836, -1980, 5973)), 0, 2, 6,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0418 : BasePool := (.node gPool5p45_pool45Part0416
    gPool5p45_pool45Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0419 : BasePool := (.node gPool5p45_pool45Part0415
    gPool5p45_pool45Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0420 : BasePool := (.leaf ⟨((-405, 588, -6516), (-180,
    6525,
    600), (6540, 216, -387)), 0, 5,
    11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0421 : BasePool := (.leaf ⟨((2115, -5976, -1668), (-5880,
    -2493, 1476), (-1980, 1020, -6165)), 0, 5, 15,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0422 : BasePool := (.node gPool5p45_pool45Part0420
    gPool5p45_pool45Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0423 : BasePool := (.leaf ⟨((-4793, -3974, -2050),
    (-3526,
    5207, -1850), (2750, -250, -5945)), 2, 1,
    16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0424 : BasePool := (.leaf ⟨((-4279, -4510, -2078), (3278,
    -505, -5654), (3730, -4730, 2585)), 2, 3, 12,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0425 : BasePool := (.node gPool5p45_pool45Part0423
    gPool5p45_pool45Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0426 : BasePool := (.node gPool5p45_pool45Part0422
    gPool5p45_pool45Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0427 : BasePool := (.node gPool5p45_pool45Part0419
    gPool5p45_pool45Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0428 : BasePool := (.leaf ⟨((-3017, -5390, -2194),
    (-5650,
    3305, -350), (1394, 1730,
    -6167)), 2, 3, 19, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0429 : BasePool := (.leaf ⟨((2951, 2282, -5390), (5530,
    -3065, 1730), (-1918, -5326,
    -3305)), 2, 4, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0430 : BasePool := (.node gPool5p45_pool45Part0428
    gPool5p45_pool45Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0431 : BasePool := (.leaf ⟨((5495, -2710, -2330), (2902,
    889, 5810), (-2086,
    -5902, 1945)), 2, 4, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0432 : BasePool := (.leaf ⟨((455, 6518, 526), (1190,
    -601,
    6418), (6430, -350,
    -1225)), 2, 6, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0433 : BasePool := (.node gPool5p45_pool45Part0431
    gPool5p45_pool45Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0434 : BasePool := (.node gPool5p45_pool45Part0430
    gPool5p45_pool45Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0435 : BasePool := (.leaf ⟨((-6295, -778, 1654), (-1510,
    -1129, -6278),
    (1030, -6410, 905)), 2, 6, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0436 : BasePool := (.leaf ⟨((-2105, 1282, 6074), (2290,
    -5801, 2018), (5770,
    2770, 1415)), 2, 6, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0437 : BasePool := (.node gPool5p45_pool45Part0435
    gPool5p45_pool45Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0438 : BasePool := (.leaf ⟨((6295, 370, 1790), (590,
    -6487,
    -734), (1730,
    866, -6263)), 2, 6, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0439 : BasePool := (.leaf ⟨((-6553, -50, -154), (50,
    5305,
    -3850), (154, -3850,
    -5303)), 3, 2, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0440 : BasePool := (.node gPool5p45_pool45Part0438
    gPool5p45_pool45Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0441 : BasePool := (.node gPool5p45_pool45Part0437
    gPool5p45_pool45Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0442 : BasePool := (.node gPool5p45_pool45Part0434
    gPool5p45_pool45Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0443 : BasePool := (.node gPool5p45_pool45Part0427
    gPool5p45_pool45Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0444 : BasePool := (.node gPool5p45_pool45Part0412
    gPool5p45_pool45Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0445 : BasePool := (.leaf ⟨((-3031, 2290, 5342),
    (158, 6055, -2506), (-5810, -1030, -2855)), 3, 2, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0446 : BasePool := (.leaf ⟨((5143, -2770, 2974), (-4030,
    -2855, 4310), (-526, -5210, -3943)), 3, 2, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0447 : BasePool := (.node gPool5p45_pool45Part0445
    gPool5p45_pool45Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0448 : BasePool := (.leaf ⟨((-5801, -2290, -2018),
    (-1282, -2105, 6074), (-2770, 5770, 1415)), 3, 2, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0449 : BasePool := (.leaf ⟨((-5929, 1870, 2078),
    (-1922, -6265, 154), (2030, -470, 6215)), 3, 2, 19, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0450 : BasePool := (.node gPool5p45_pool45Part0448
    gPool5p45_pool45Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0451 : BasePool := (.node gPool5p45_pool45Part0447
    gPool5p45_pool45Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0452 : BasePool := (.leaf ⟨((4793, 2050,
    3974), (-2750, 5945, 250), (-3526, -1850, 5207)), 3, 2, 19, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0453 : BasePool := (.leaf ⟨((5575, -3430, -350),
    (2534, 3625, 4838), (-2338, -4250, 4409)), 3, 3, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0454 : BasePool := (.node gPool5p45_pool45Part0452
    gPool5p45_pool45Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0455 : BasePool := (.leaf ⟨((5495, -2330, -2710),
    (-2086, 1945, -5902), (2902, 5810, 889)), 3, 3, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0456 : BasePool := (.leaf ⟨((-4279, -2078, -4510),
    (-3730, -2585, 4730), (-3278, 5654, 505)), 3, 4, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0457 : BasePool := (.node gPool5p45_pool45Part0455
    gPool5p45_pool45Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0458 : BasePool := (.node gPool5p45_pool45Part0454
    gPool5p45_pool45Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0459 : BasePool := (.node gPool5p45_pool45Part0451
    gPool5p45_pool45Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0460 : BasePool := (.leaf ⟨((455, 526, 6518), (6430,
    -1225,
    -350), (1190, 6418, -601)), 3, 5, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0461 : BasePool := (.leaf ⟨((-4345,
    778, -4846), (3190, -4471, -3578), (-3730, -4730, 2585)), 3, 5, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0462 : BasePool := (.node gPool5p45_pool45Part0460
    gPool5p45_pool45Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0463 : BasePool := (.leaf ⟨((-5335, -3446, 1622), (-1430,
    -775, -6350), (3530, -5522, -121)), 3, 5, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0464 : BasePool := (.leaf ⟨((-5255, -2830, 2710), (1570,
    2633, 5794), (-3590, 5294, -1433)), 3, 5, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0465 : BasePool := (.node gPool5p45_pool45Part0463
    gPool5p45_pool45Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0466 : BasePool := (.node gPool5p45_pool45Part0462
    gPool5p45_pool45Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0467 : BasePool := (.leaf ⟨((-5161, 2998, 2710), (-4010,
    -4345, -2830), (502, -3886, 5255)), 4, 4, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0468 : BasePool := (.leaf ⟨((-649, -6518, 250), (-5990,
    695,
    2570), (-2582, 26, -6025)), 4, 4, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0469 : BasePool := (.node gPool5p45_pool45Part0467
    gPool5p45_pool45Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0470 : BasePool := (.leaf ⟨((-3481, 5458, 1030), (370,
    -985,
    6470), (5542, 3494, 215)), 4, 4, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0471 : BasePool := (.leaf ⟨((-1625, -5038, 3866), (6050,
    -2441, -638), (1930, 3410, 5255)), 4, 5, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0472 : BasePool := (.node gPool5p45_pool45Part0470
    gPool5p45_pool45Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0473 : BasePool := (.node gPool5p45_pool45Part0469
    gPool5p45_pool45Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0474 : BasePool := (.node gPool5p45_pool45Part0466
    gPool5p45_pool45Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0475 : BasePool := (.node gPool5p45_pool45Part0459
    gPool5p45_pool45Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0476 : BasePool := (.leaf ⟨((-1415, 6278, -1246), (6070,
    1721, 1778), (2030, -770, -6185)),
    4, 5, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0477 : BasePool := (.leaf ⟨((-1625, 3866, -5038), (1930,
    5255, 3410), (6050, -638, -2441)), 4, 6,
    2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0478 : BasePool := (.node gPool5p45_pool45Part0476
    gPool5p45_pool45Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0479 : BasePool := (.leaf ⟨((1415, 1246, -6278), (-2030,
    6185, 770), (6070, 1778, 1721)), 4, 6,
    12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0480 : BasePool := (.leaf ⟨((3515, 5320, -1520), (5320,
    -2755, 2660), (1520, -2660, -5795)), 4, 0, 0,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0481 : BasePool := (.node gPool5p45_pool45Part0479
    gPool5p45_pool45Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0482 : BasePool := (.node gPool5p45_pool45Part0478
    gPool5p45_pool45Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0483 : BasePool := (.leaf ⟨((-299, -5980, 2668), (460,
    2645,
    5980), (-6532, 460, 299)), 3,
    2, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0484 : BasePool := (.leaf ⟨((5405, 2668, -2576), (3220,
    -5635, 920), (-1840, -2024, -5957)), 4, 5, 9,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0485 : BasePool := (.node gPool5p45_pool45Part0483
    gPool5p45_pool45Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0486 : BasePool := (.leaf ⟨((1045, 380, 6460), (-1444,
    -6365, 608), (6308, -1520, -931)), 3, 2, 0,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0487 : BasePool := (.leaf ⟨((4745, -4430, -910), (-1370,
    -2665, 5830), (-4310, -4030, -2855)), 3, 0, 16,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0488 : BasePool := (.node gPool5p45_pool45Part0486
    gPool5p45_pool45Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0489 : BasePool := (.node gPool5p45_pool45Part0485
    gPool5p45_pool45Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0490 : BasePool := (.node gPool5p45_pool45Part0482
    gPool5p45_pool45Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0491 : BasePool := (.leaf ⟨((4345, 3530, 3410), (-3730,
    5335, -770), (-3190, -1430,
    5545)), 4, 0, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0492 : BasePool := (.leaf ⟨((-4989, 3060, -2952), (180,
    -4395, -4860), (-4248, -3780,
    3261)), 0, 2, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0493 : BasePool := (.node gPool5p45_pool45Part0491
    gPool5p45_pool45Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0494 : BasePool := (.leaf ⟨((5035, 2204, 3572), (380,
    -5795,
    3040), (4180, -2128,
    -4579)), 4, 5, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0495 : BasePool := (.leaf ⟨((5705, 2030, -2510), (-2170,
    6185, 70), (2390, 770, 6055)), 2,
    0, 20, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0496 : BasePool := (.node gPool5p45_pool45Part0494
    gPool5p45_pool45Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0497 : BasePool := (.node gPool5p45_pool45Part0493
    gPool5p45_pool45Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0498 : BasePool := (.leaf ⟨((-6075, 1680, 1800), (-2448,
    -4635, -3936), (264, -4320,
    4923)), 0, 3, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0499 : BasePool := (.leaf ⟨((3747, 3600, -3996), (2304,
    -5475, -2772), (-4860, 180,
    -4395)), 0, 3, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0500 : BasePool := (.node gPool5p45_pool45Part0498
    gPool5p45_pool45Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0501 : BasePool := (.leaf ⟨((3555, 4800, -2700), (5040,
    -4131, -708), (-2220,
    -1692, -5931)), 0, 5, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0502 : BasePool := (.leaf ⟨((-1129, -6022, -2330),
    (-6250,
    425, 1930), (-1622,
    2554, -5815)), 2, 1, 20, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0503 : BasePool := (.node gPool5p45_pool45Part0501
    gPool5p45_pool45Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0504 : BasePool := (.node gPool5p45_pool45Part0500
    gPool5p45_pool45Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0505 : BasePool := (.node gPool5p45_pool45Part0497
    gPool5p45_pool45Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0506 : BasePool := (.node gPool5p45_pool45Part0490
    gPool5p45_pool45Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0507 : BasePool := (.node gPool5p45_pool45Part0475
    gPool5p45_pool45Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0508 : BasePool := (.node gPool5p45_pool45Part0444
    gPool5p45_pool45Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0509 : BasePool := (.node gPool5p45_pool45Part0381
    gPool5p45_pool45Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p45_pool45Part0510 : BasePool := (.node gPool5p45_pool45Part0254
    gPool5p45_pool45Part0509)

/-- Generated certificate root. -/
noncomputable def pool45 : BasePool := gPool5p45_pool45Part0510

theorem pool45_ok : poolValid 19 23 dirs19 dirs23 pool45 = true := by
  decide +kernel

end Sun273568.Quad.Geo5
