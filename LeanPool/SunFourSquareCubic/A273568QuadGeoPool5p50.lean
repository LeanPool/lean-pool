/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable5

/-! # Quad Geo Pool5p50 -/

@[expose] public section

namespace Sun273568.Quad.Geo5
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool50` for the quad geo pool5p50 case. -/
noncomputable abbrev gPool5p50_pool50_part_0000 : BasePool := (.leaf ⟨((-3415, 2570, 4970), (-4138,
    2759, -4270), (-3766, -5362, 185)), 1, 4, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0001 : BasePool := (.leaf ⟨((2441, -5038, 3410), (6050,
    1625,
    -1930), (638, 3866, 5255)), 1, 4, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0002 : BasePool := (.node gPool5p50_pool50_part_0000
    gPool5p50_pool50_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0003 : BasePool := (.leaf ⟨((-1703, 2854, 5650), (-1654,
    5447,
    -3250), (-6110, -2270, -695)), 1, 4, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0004 : BasePool := (.leaf ⟨((-3305, 4690, -3170), (5522,
    3479,
    -610), (1246, -2978, -5705)), 1, 4, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0005 : BasePool := (.node gPool5p50_pool50_part_0003
    gPool5p50_pool50_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0006 : BasePool := (.node gPool5p50_pool50_part_0002
    gPool5p50_pool50_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0007 : BasePool := (.leaf ⟨((-6455, -1010, -530),
    (-1118, 4999, 4090), (-226, 4118, -5095)), 1, 4, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0008 : BasePool := (.leaf ⟨((-2009, 4138, 4670), (5450,
    -1225, 3430), (3038, 4934, -3065)), 2, 1, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0009 : BasePool := (.node gPool5p50_pool50_part_0007
    gPool5p50_pool50_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0010 : BasePool := (.leaf ⟨((-3751, -3250, 4282),
    (-5182, 3575, -1826), (-1430, -4430, -4615)), 2, 2, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0011 : BasePool := (.leaf ⟨((-4583, -3110, 3506),
    (1850, 3305, 5350), (-4306, 4730, -1433)), 2, 2, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0012 : BasePool := (.node gPool5p50_pool50_part_0010
    gPool5p50_pool50_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0013 : BasePool := (.node gPool5p50_pool50_part_0009
    gPool5p50_pool50_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0014 : BasePool := (.node gPool5p50_pool50_part_0006
    gPool5p50_pool50_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0015 : BasePool := (.leaf ⟨((3305, 5630, -590), (-4286,
    2935, 3998), (3698, -1630, 5161)), 2, 3, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0016 : BasePool := (.leaf ⟨((4871,
    1190, 4222), (1478, 5495, -3254), (-4130, 3370, 3815)), 2, 3, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0017 : BasePool := (.node gPool5p50_pool50_part_0015
    gPool5p50_pool50_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0018 : BasePool := (.leaf ⟨((-4583,
    -1850, -4306), (3110, 3305, -4730), (3506, -5350, -1433)), 2, 3, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0019 : BasePool := (.leaf ⟨((4585,
    4570, -1030), (-2506, 1175, -5942), (-3958, 4550, 2569)), 2, 3, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0020 : BasePool := (.node gPool5p50_pool50_part_0018
    gPool5p50_pool50_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0021 : BasePool := (.node gPool5p50_pool50_part_0017
    gPool5p50_pool50_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0022 : BasePool := (.leaf ⟨((4583, -3506, 3110), (4306,
    1433, -4730), (1850, 5350, 3305)), 3, 1, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0023 : BasePool := (.leaf ⟨((3751, -4282, 3250), (1430,
    4615, 4430), (-5182, -1826, 3575)), 3, 1, 19, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0024 : BasePool := (.node gPool5p50_pool50_part_0022
    gPool5p50_pool50_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0025 : BasePool := (.leaf ⟨((-2009, 4670, 4138), (-3038,
    3065, -4934), (-5450, -3430, 1225)), 3, 2, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0026 : BasePool := (.leaf ⟨((3305, -590, 5630), (-3698,
    -5161, 1630), (4286, -3998, -2935)), 3, 4, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0027 : BasePool := (.node gPool5p50_pool50_part_0025
    gPool5p50_pool50_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0028 : BasePool := (.node gPool5p50_pool50_part_0024
    gPool5p50_pool50_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0029 : BasePool := (.node gPool5p50_pool50_part_0021
    gPool5p50_pool50_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0030 : BasePool := (.node gPool5p50_pool50_part_0014
    gPool5p50_pool50_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0031 : BasePool := (.leaf ⟨((4871, 4222, 1190), (4130,
    -3815, -3370), (-1478, 3254, -5495)),
    3, 4, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0032 : BasePool := (.leaf ⟨((4583, 4306, 1850), (3506,
    -1433, -5350), (-3110, 4730, -3305)), 3, 4,
    10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0033 : BasePool := (.node gPool5p50_pool50_part_0031
    gPool5p50_pool50_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0034 : BasePool := (.leaf ⟨((-6025, 2050, 1570), (-1342,
    919, -6350), (-2206, -6158, -425)), 4,
    1, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0035 : BasePool := (.leaf ⟨((-3353, -5254, 2030), (5146,
    -1897, 3590), (-2290, 3430, 5095)), 4, 1, 7,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0036 : BasePool := (.node gPool5p50_pool50_part_0034
    gPool5p50_pool50_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0037 : BasePool := (.node gPool5p50_pool50_part_0033
    gPool5p50_pool50_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0038 : BasePool := (.leaf ⟨((-3353, 2030, -5254), (-2290,
    5095, 3430), (5146, 3590, -1897)),
    4, 2, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0039 : BasePool := (.leaf ⟨((-2473, 6070, -86), (-5990,
    -2455, -1030), (-986, -310, 6473)), 4, 3,
    12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0040 : BasePool := (.node gPool5p50_pool50_part_0038
    gPool5p50_pool50_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0041 : BasePool := (.leaf ⟨((-4073, 2450, 4514), (-5090,
    -2695, -3130), (686, -5450, 3577)), 4,
    3, 19, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0042 : BasePool := (.leaf ⟨((3575, -3050, 4570), (5258,
    3481, -1790), (-1594, 4642, 4345)), 4, 4, 10,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0043 : BasePool := (.node gPool5p50_pool50_part_0041
    gPool5p50_pool50_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0044 : BasePool := (.node gPool5p50_pool50_part_0040
    gPool5p50_pool50_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0045 : BasePool := (.node gPool5p50_pool50_part_0037
    gPool5p50_pool50_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0046 : BasePool := (.leaf ⟨((4121, 2722, -4310), (5090,
    -1895, 3670), (278, -5654,
    -3305)), 4, 4, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0047 : BasePool := (.leaf ⟨((1129, -6022, 2330), (6250,
    425,
    -1930), (1622, 2554, 5815)),
    4, 4, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0048 : BasePool := (.node gPool5p50_pool50_part_0046
    gPool5p50_pool50_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0049 : BasePool := (.leaf ⟨((-1045, -6460, -380), (-4940,
    1045, -4180), (4180, -380,
    -5035)), 2, 0, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0050 : BasePool := (.leaf ⟨((-1557, -3276, -5460),
    (-5460,
    -2205, 2880), (-3276, 5232,
    -2205)), 0, 1, 19, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0051 : BasePool := (.node gPool5p50_pool50_part_0049
    gPool5p50_pool50_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0052 : BasePool := (.node gPool5p50_pool50_part_0048
    gPool5p50_pool50_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0053 : BasePool := (.leaf ⟨((-505, 4730, 4510), (770,
    4535,
    -4670),
    (-6490, 170, -905)), 2, 0, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0054 : BasePool := (.leaf ⟨((1225, -6350, 1070), (-6070,
    -775, 2350), (-2150,
    -1430, -6025)), 2, 0, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0055 : BasePool := (.node gPool5p50_pool50_part_0053
    gPool5p50_pool50_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0056 : BasePool := (.leaf ⟨((-5431, -3050, 2042), (58,
    3575,
    5494), (-3670,
    4570, -2935)), 3, 2, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0057 : BasePool := (.leaf ⟨((2855, -5810, 1030), (-5342,
    -3031, -2290), (2506, 158,
    -6055)), 4, 1, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0058 : BasePool := (.node gPool5p50_pool50_part_0056
    gPool5p50_pool50_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0059 : BasePool := (.node gPool5p50_pool50_part_0055
    gPool5p50_pool50_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0060 : BasePool := (.node gPool5p50_pool50_part_0052
    gPool5p50_pool50_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0061 : BasePool := (.node gPool5p50_pool50_part_0045
    gPool5p50_pool50_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0062 : BasePool := (.node gPool5p50_pool50_part_0030
    gPool5p50_pool50_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0063 : BasePool := (.leaf ⟨((-4601, 3890, 2582),
    (4418, 2455, 4174), (1510, 4670, -4345)), 4, 2, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0064 : BasePool := (.leaf ⟨((-5035, 380, 4180), (4180,
    1045, 4940), (-380, 6460, -1045)), 2, 0, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0065 : BasePool := (.node gPool5p50_pool50_part_0063
    gPool5p50_pool50_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0066 : BasePool := (.leaf ⟨((-4535, -170, -4730), (-4670,
    -905, 4510), (-770, 6490, 505)), 1, 0, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0067 : BasePool := (.leaf ⟨((3305, 4690, 3170), (-4310,
    -295,
    4930), (3670, -4570, 2935)), 3, 0, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0068 : BasePool := (.node gPool5p50_pool50_part_0066
    gPool5p50_pool50_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0069 : BasePool := (.node gPool5p50_pool50_part_0065
    gPool5p50_pool50_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0070 : BasePool := (.leaf ⟨((-2717, 4256, 4180), (3344,
    -2717, 4940), (4940, 4180, -1045)), 3, 4, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0071 : BasePool := (.leaf ⟨((-6525, 600, -180), (504,
    6147,
    2220), (372, 2196, -6165)), 0, 1, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0072 : BasePool := (.node gPool5p50_pool50_part_0070
    gPool5p50_pool50_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0073 : BasePool := (.leaf ⟨((-6165, 2220, 180), (-972,
    -2205,
    -6096), (-2004, -5760, 2403)), 0, 2, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0074 : BasePool := (.leaf ⟨((-5157, -3240, 2424), (3624,
    -5445,
    432), (1800, 1680, 6075)), 0, 2, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0075 : BasePool := (.node gPool5p50_pool50_part_0073
    gPool5p50_pool50_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0076 : BasePool := (.node gPool5p50_pool50_part_0072
    gPool5p50_pool50_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0077 : BasePool := (.node gPool5p50_pool50_part_0069
    gPool5p50_pool50_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0078 : BasePool := (.leaf ⟨((2935, 1030, 5770),
    (5482, 1801, -3110), (-2074, 6218, -55)), 1, 1, 19, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0079 : BasePool := (.leaf ⟨((-4121, -2150, -4622),
    (2522, -6025, 554), (-4430, -1430, 4615)), 1, 3, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0080 : BasePool := (.node gPool5p50_pool50_part_0078
    gPool5p50_pool50_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0081 : BasePool := (.leaf ⟨((1399, 5518, 3250),
    (530, -3415, 5570), (6382, -926, -1175)), 1, 4, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0082 : BasePool := (.leaf ⟨((-4121, -4622, -2150),
    (-4430, 4615, -1430), (2522, 554, -6025)), 1, 4, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0083 : BasePool := (.node gPool5p50_pool50_part_0081
    gPool5p50_pool50_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0084 : BasePool := (.node gPool5p50_pool50_part_0080
    gPool5p50_pool50_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0085 : BasePool := (.leaf ⟨((2857,
    5074, 3010), (5074, -407, -4130), (-3010, 4130, -4105)), 1, 4, 19, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0086 : BasePool := (.leaf ⟨((1799, 5090,
    3718), (5918, -2695, 826), (2170, 3130, -5335)), 2, 3, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0087 : BasePool := (.node gPool5p50_pool50_part_0085
    gPool5p50_pool50_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0088 : BasePool := (.leaf ⟨((-5959, -610,
    2662), (-338, 6505, 734), (-2710, 530, -5945)), 2, 3, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0089 : BasePool := (.leaf ⟨((2665, 4030, 4430),
    (-4594, -1735, 4342), (3842, -4870, 2119)), 2, 3, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0090 : BasePool := (.node gPool5p50_pool50_part_0088
    gPool5p50_pool50_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0091 : BasePool := (.node gPool5p50_pool50_part_0087
    gPool5p50_pool50_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0092 : BasePool := (.node gPool5p50_pool50_part_0084
    gPool5p50_pool50_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0093 : BasePool := (.node gPool5p50_pool50_part_0077
    gPool5p50_pool50_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0094 : BasePool := (.leaf ⟨((1799, 3718, 5090), (-2170,
    5335, -3130), (-5918, -826, 2695)), 3, 4, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0095 : BasePool := (.leaf ⟨((-2665, -4430, -4030),
    (-3842,
    -2119, 4870), (-4594, 4342, -1735)), 3, 4, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0096 : BasePool := (.node gPool5p50_pool50_part_0094
    gPool5p50_pool50_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0097 : BasePool := (.leaf ⟨((1177, 1310, 6314), (-5950,
    2695, 550), (-2486, -5830, 1673)), 4, 3, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0098 : BasePool := (.leaf ⟨((1177, 6314, 1310), (2486,
    -1673, 5830), (5950, -550, -2695)), 4, 4, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0099 : BasePool := (.node gPool5p50_pool50_part_0097
    gPool5p50_pool50_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0100 : BasePool := (.node gPool5p50_pool50_part_0096
    gPool5p50_pool50_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0101 : BasePool := (.leaf ⟨((3625, 4250, -3430), (4838,
    -4409, -350), (-2534, -2338, -5575)), 4, 4, 19, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0102 : BasePool := (.leaf ⟨((805, 6440, -920), (-5704,
    253,
    -3220), (-3128, 1196, 5635)), 3, 1, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0103 : BasePool := (.node gPool5p50_pool50_part_0101
    gPool5p50_pool50_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0104 : BasePool := (.leaf ⟨((4745, -1930, -4090), (3754,
    -1625, 5122), (-2522, -6050, -71)), 1, 2, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0105 : BasePool := (.leaf ⟨((-1015, 5530, -3370), (-4474,
    -3065, -3682), (-4682, 1730, 4249)), 3, 2, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0106 : BasePool := (.node gPool5p50_pool50_part_0104
    gPool5p50_pool50_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0107 : BasePool := (.node gPool5p50_pool50_part_0103
    gPool5p50_pool50_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0108 : BasePool := (.node gPool5p50_pool50_part_0100
    gPool5p50_pool50_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0109 : BasePool := (.leaf ⟨((-3271, -170, -5678), (2822,
    -5735, -1454), (-4930, -3170, 2935)), 4,
    2, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0110 : BasePool := (.leaf ⟨((-1015, -3370, 5530), (4682,
    -4249, -1730), (4474, 3682, 3065)), 2, 1, 18,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0111 : BasePool := (.node gPool5p50_pool50_part_0109
    gPool5p50_pool50_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0112 : BasePool := (.leaf ⟨((3271, 5678, 170), (4930,
    -2935,
    3170), (2822, -1454, -5735)), 4, 1, 8,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0113 : BasePool := (.leaf ⟨((4123, 1520, 4864), (-1520,
    -5605, 3040), (4864, -3040, -3173)), 3, 2, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0114 : BasePool := (.node gPool5p50_pool50_part_0112
    gPool5p50_pool50_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0115 : BasePool := (.node gPool5p50_pool50_part_0111
    gPool5p50_pool50_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0116 : BasePool := (.leaf ⟨((-4693, -2660, -3724), (2660,
    2755, -5320), (3724, -5320, -893)), 3, 2,
    0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0117 : BasePool := (.leaf ⟨((4131, -2592, 4380), (3408,
    -2781, -4860), (3780, 5340, -405)), 0, 1, 8,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0118 : BasePool := (.node gPool5p50_pool50_part_0116
    gPool5p50_pool50_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0119 : BasePool := (.leaf ⟨((3747, -3204, 4320), (-5220,
    -3435, 1980), (1296, -4572, -4515)), 0, 1,
    12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0120 : BasePool := (.leaf ⟨((-4345, -2434, 4262), (-1070,
    6025, 2350), (-4790, 862, -4391)), 1, 6, 5,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0121 : BasePool := (.node gPool5p50_pool50_part_0119
    gPool5p50_pool50_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0122 : BasePool := (.node gPool5p50_pool50_part_0118
    gPool5p50_pool50_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0123 : BasePool := (.node gPool5p50_pool50_part_0115
    gPool5p50_pool50_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0124 : BasePool := (.node gPool5p50_pool50_part_0108
    gPool5p50_pool50_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0125 : BasePool := (.node gPool5p50_pool50_part_0093
    gPool5p50_pool50_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0126 : BasePool := (.node gPool5p50_pool50_part_0062
    gPool5p50_pool50_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0127 : BasePool := (.leaf ⟨((905, 6410, -1030), (170,
    -1063,
    -6466), (-6490, 866, -313)), 1, 6, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0128 : BasePool := (.leaf ⟨((5735, -2434, -2038), (530,
    -3415, 5570),
    (-3130, -5038, -2791)), 1, 6, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0129 : BasePool := (.node gPool5p50_pool50_part_0127
    gPool5p50_pool50_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0130 : BasePool := (.leaf ⟨((103, 4054, 5150), (-6554,
    103,
    50),
    (-50, -5150, 4055)), 2, 1, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0131 : BasePool := (.leaf ⟨((-3449, 1010, -5482), (-5518,
    295, 3526), (790,
    6470, 695)), 4, 2, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0132 : BasePool := (.node gPool5p50_pool50_part_0130
    gPool5p50_pool50_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0133 : BasePool := (.node gPool5p50_pool50_part_0129
    gPool5p50_pool50_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0134 : BasePool := (.leaf ⟨((775, 1430, 6350), (3446,
    5335,
    -1622),
    (-5522, 3530, -121)), 4, 2, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0135 : BasePool := (.leaf ⟨((5305, -2350, 3050), (2350,
    -2137, -5734), (3050,
    5734, -887)), 4, 6, 19, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0136 : BasePool := (.node gPool5p50_pool50_part_0134
    gPool5p50_pool50_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0137 : BasePool := (.leaf ⟨((345, 5382, -3726), (-6210,
    1449, 1518), (2070,
    3450, 5175)), 0, 6, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0138 : BasePool := (.leaf ⟨((1735, 5626, 2882), (-4870,
    3095, -3110), (-4030, -1318,
    4999)), 2, 6, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0139 : BasePool := (.node gPool5p50_pool50_part_0137
    gPool5p50_pool50_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0140 : BasePool := (.node gPool5p50_pool50_part_0136
    gPool5p50_pool50_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0141 : BasePool := (.node gPool5p50_pool50_part_0133
    gPool5p50_pool50_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0142 : BasePool := (.leaf ⟨((679, -6430, -1078), (-622,
    1015,
    -6446), (6490, 770, -505)), 4, 2, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0143 : BasePool := (.leaf ⟨((3261, -4860, -2952), (3780,
    4395, -3060),
    (4248, -180, 4989)), 0, 2, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0144 : BasePool := (.node gPool5p50_pool50_part_0142
    gPool5p50_pool50_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0145 : BasePool := (.leaf ⟨((3325, -5396, -1672), (-4180,
    -1045,
    -4940), (3800, 3572, -3971)), 2, 6, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0146 : BasePool := (.leaf ⟨((3305, 3670, -4310), (3170,
    2935, 4930),
    (4690, -4570, -295)), 4, 0, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0147 : BasePool := (.node gPool5p50_pool50_part_0145
    gPool5p50_pool50_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0148 : BasePool := (.node gPool5p50_pool50_part_0144
    gPool5p50_pool50_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0149 : BasePool := (.leaf ⟨((4123, 4864, 1520), (-4864,
    3173,
    3040), (1520, -3040, 5605)), 2, 1, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0150 : BasePool := (.leaf ⟨((-2455, 1910, -5770), (2290,
    6055, 1030),
    (5630, -1630, -2935)), 1, 0, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0151 : BasePool := (.node gPool5p50_pool50_part_0149
    gPool5p50_pool50_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0152 : BasePool := (.leaf ⟨((-4055, 3050, 4150), (50,
    5305,
    -3850),
    (-5150, -2350, -3305)), 3, 0, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0153 : BasePool := (.leaf ⟨((315, 6528, 504), (-2880,
    -315,
    5880), (5880,
    -504, 2853)), 0, 5, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0154 : BasePool := (.node gPool5p50_pool50_part_0152
    gPool5p50_pool50_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0155 : BasePool := (.node gPool5p50_pool50_part_0151
    gPool5p50_pool50_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0156 : BasePool := (.node gPool5p50_pool50_part_0148
    gPool5p50_pool50_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0157 : BasePool := (.node gPool5p50_pool50_part_0141
    gPool5p50_pool50_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0158 : BasePool := (.leaf ⟨((4345, -4262, 2434),
    (4790, 4391, -862), (-1070, 2350, 6025)), 1, 5, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0159 : BasePool := (.leaf ⟨((905, -1030, 6410), (-6490,
    -313, 866), (170, -6466, -1063)), 1, 5, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0160 : BasePool := (.node gPool5p50_pool50_part_0158
    gPool5p50_pool50_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0161 : BasePool := (.leaf ⟨((2935, 3526, -4682), (-1030,
    5465, 3470), (5770, -818, 3001)), 1, 5, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0162 : BasePool := (.leaf ⟨((5735, -2038, -2434), (-3130,
    -2791,
    -5038), (530, 5570, -3415)), 1, 5, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0163 : BasePool := (.node gPool5p50_pool50_part_0161
    gPool5p50_pool50_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0164 : BasePool := (.node gPool5p50_pool50_part_0160
    gPool5p50_pool50_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0165 : BasePool := (.leaf ⟨((-2681, 5090, 3142),
    (4942, -55, 4306), (3370, 4130, -3815)), 3, 2, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0166 : BasePool := (.leaf ⟨((-103, -5150, -4054), (-50,
    4055, -5150), (6554, -50, -103)), 3, 2, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0167 : BasePool := (.node gPool5p50_pool50_part_0165
    gPool5p50_pool50_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0168 : BasePool := (.leaf ⟨((215, -4706, -4558), (-6530,
    215, -530), (530, 4558, -4681)), 3, 5, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0169 : BasePool := (.leaf ⟨((5735, -1766, -2638), (3130,
    4055,
    4090), (530, -4838, 4391)), 3, 5, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0170 : BasePool := (.node gPool5p50_pool50_part_0168
    gPool5p50_pool50_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0171 : BasePool := (.node gPool5p50_pool50_part_0167
    gPool5p50_pool50_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0172 : BasePool := (.node gPool5p50_pool50_part_0164
    gPool5p50_pool50_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0173 : BasePool := (.leaf ⟨((-3449, -5482,
    1010), (790, 695, 6470), (-5518, 3526, 295)), 4, 1, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0174 : BasePool := (.leaf ⟨((775, 6350, 1430),
    (-5522, -121, 3530), (3446, -1622, 5335)), 4, 1, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0175 : BasePool := (.node gPool5p50_pool50_part_0173
    gPool5p50_pool50_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0176 : BasePool := (.leaf ⟨((5405, -3404, -1472),
    (-460, -3197, 5704), (-3680, -4600, -2875)), 4, 5, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0177 : BasePool := (.leaf ⟨((-215, 6530, 530), (-6470,
    -295, 1010), (1030, -490, 6455)), 4, 0, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0178 : BasePool := (.node gPool5p50_pool50_part_0176
    gPool5p50_pool50_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0179 : BasePool := (.node gPool5p50_pool50_part_0175
    gPool5p50_pool50_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0180 : BasePool := (.leaf ⟨((-4677, -4536, -720),
    (-1080, 2085, -6120), (4464, -4248, -2235)), 0, 1, 19, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0181 : BasePool := (.leaf ⟨((315, 4320, 4920),
    (-2976, -4293, 3960), (5832, -2424, 1755)), 0, 1, 19, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0182 : BasePool := (.node gPool5p50_pool50_part_0180
    gPool5p50_pool50_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0183 : BasePool := (.leaf ⟨((2679, -3078,
    -5130), (3078, 5529, -1710), (5130, -1710, 3705)), 0, 1, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0184 : BasePool := (.leaf ⟨((-6365, 1444, -608),
    (-380, 1045, 6460), (1520, 6308, -931)), 1, 5, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0185 : BasePool := (.node gPool5p50_pool50_part_0183
    gPool5p50_pool50_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0186 : BasePool := (.node gPool5p50_pool50_part_0182
    gPool5p50_pool50_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0187 : BasePool := (.node gPool5p50_pool50_part_0179
    gPool5p50_pool50_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0188 : BasePool := (.node gPool5p50_pool50_part_0172
    gPool5p50_pool50_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0189 : BasePool := (.node gPool5p50_pool50_part_0157
    gPool5p50_pool50_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0190 : BasePool := (.leaf ⟨((-6187, 460, 2116), (2116,
    2645,
    5612), (-460, 5980, -2645)), 4, 3, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0191 : BasePool := (.leaf ⟨((805, 920, 6440), (4600,
    -4669,
    92), (4600, 4508, -1219)), 4, 6, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0192 : BasePool := (.node gPool5p50_pool50_part_0190
    gPool5p50_pool50_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0193 : BasePool := (.leaf ⟨((-1771, -3220, -5428),
    (-5060,
    -2645, 3220), (-3772, 5060, -1771)), 1, 2, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0194 : BasePool := (.leaf ⟨((5445, 1680, -3240), (2640,
    2205, 5580), (2520, -5940, 1155)), 0, 0, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0195 : BasePool := (.node gPool5p50_pool50_part_0193
    gPool5p50_pool50_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0196 : BasePool := (.node gPool5p50_pool50_part_0192
    gPool5p50_pool50_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0197 : BasePool := (.leaf ⟨((-3325, -532, -5624), (1900,
    -6251, -532), (-5320, -1900, 3325)), 2, 6, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0198 : BasePool := (.leaf ⟨((5795, -3040, -380), (-1520,
    -2147, -6004), (2660, 5396, -2603)), 2, 6, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0199 : BasePool := (.node gPool5p50_pool50_part_0197
    gPool5p50_pool50_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0200 : BasePool := (.leaf ⟨((-475, 5320, 3800), (-6536,
    -475, -152), (152, -3800, 5339)), 3, 3, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0201 : BasePool := (.leaf ⟨((3971, 3572, 3800), (4940,
    -1045, -4180), (-1672, 5396, -3325)), 1, 4, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0202 : BasePool := (.node gPool5p50_pool50_part_0200
    gPool5p50_pool50_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0203 : BasePool := (.node gPool5p50_pool50_part_0199
    gPool5p50_pool50_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0204 : BasePool := (.node gPool5p50_pool50_part_0196
    gPool5p50_pool50_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0205 : BasePool := (.leaf ⟨((-3325, -4180, -3800), (5396,
    -1045, -3572), (1672, -4940, 3971)), 2,
    2, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0206 : BasePool := (.leaf ⟨((-2717, -4940, -3344),
    (-4180,
    -1045, 4940), (-4256, 4180, -2717)), 1, 3,
    0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0207 : BasePool := (.node gPool5p50_pool50_part_0205
    gPool5p50_pool50_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0208 : BasePool := (.leaf ⟨((2855, -1030, 5810), (-2770,
    5465, 2330), (-5210, -3470, 1945)), 1,
    0, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0209 : BasePool := (.leaf ⟨((-3305, -5350, 1850), (350,
    1945, 6250), (-5650, 3250, -695)), 4, 0, 18,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0210 : BasePool := (.node gPool5p50_pool50_part_0208
    gPool5p50_pool50_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0211 : BasePool := (.node gPool5p50_pool50_part_0207
    gPool5p50_pool50_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0212 : BasePool := (.leaf ⟨((1625, 6350, -70), (1930,
    -425,
    6250), (6050, -1570, -1975)), 1,
    0, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0213 : BasePool := (.leaf ⟨((-6055, 1910, -1630), (2290,
    2455, -5630), (-1030, -5770, -2935)), 1, 0,
    18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0214 : BasePool := (.node gPool5p50_pool50_part_0212
    gPool5p50_pool50_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0215 : BasePool := (.leaf ⟨((6055, -2390, 770), (2510,
    5705,
    -2030), (70, 2170, 6185)), 2, 0,
    16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0216 : BasePool := (.leaf ⟨((4345, -3530, 3410), (3730,
    5335, 770), (-3190, 1430, 5545)), 2, 0, 17,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0217 : BasePool := (.node gPool5p50_pool50_part_0215
    gPool5p50_pool50_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0218 : BasePool := (.node gPool5p50_pool50_part_0214
    gPool5p50_pool50_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0219 : BasePool := (.node gPool5p50_pool50_part_0211
    gPool5p50_pool50_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0220 : BasePool := (.node gPool5p50_pool50_part_0204
    gPool5p50_pool50_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0221 : BasePool := (.leaf ⟨((6055, 770, -2390), (70,
    6185,
    2170), (2510,
    -2030, 5705)), 3, 0, 19, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0222 : BasePool := (.leaf ⟨((-2695, -2450, -5450), (550,
    -6055, 2450), (-5950, 550,
    2695)), 4, 0, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0223 : BasePool := (.node gPool5p50_pool50_part_0221
    gPool5p50_pool50_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0224 : BasePool := (.leaf ⟨((-1655, -4270, -4690),
    (-6230,
    185, 2030), (-1190,
    4970, -4105)), 4, 0, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0225 : BasePool := (.leaf ⟨((-1655, -4690, -4270),
    (-1190,
    -4105, 4970), (-6230,
    2030, 185)), 4, 0, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0226 : BasePool := (.node gPool5p50_pool50_part_0224
    gPool5p50_pool50_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0227 : BasePool := (.node gPool5p50_pool50_part_0223
    gPool5p50_pool50_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0228 : BasePool := (.leaf ⟨((-6055, 2510, 70), (2390,
    5705,
    2170),
    (770, 2030, -6185)), 2, 0, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0229 : BasePool := (.leaf ⟨((-5095, -2290, 3430), (-4090,
    2105, -4670), (530,
    -5770, -3065)), 2, 0, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0230 : BasePool := (.node gPool5p50_pool50_part_0228
    gPool5p50_pool50_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0231 : BasePool := (.leaf ⟨((-2455, -5210, -3130), (4990,
    -3655, 2170),
    (-3470, -1570, 5335)), 3, 0, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0232 : BasePool := (.leaf ⟨((-3305, -5350, -1850), (350,
    1945, -6250), (5650,
    -3250, -695)), 3, 0, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0233 : BasePool := (.node gPool5p50_pool50_part_0231
    gPool5p50_pool50_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0234 : BasePool := (.node gPool5p50_pool50_part_0230
    gPool5p50_pool50_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0235 : BasePool := (.node gPool5p50_pool50_part_0227
    gPool5p50_pool50_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0236 : BasePool := (.leaf ⟨((6055, -1450, -2050), (-2050,
    -5945, -1850), (-1450, 2350, -5945)), 4, 0, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0237 : BasePool := (.leaf ⟨((-6055, -2450, 550), (-550,
    2695,
    5950), (-2450, 5450, -2695)), 4, 0, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0238 : BasePool := (.node gPool5p50_pool50_part_0236
    gPool5p50_pool50_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0239 : BasePool := (.leaf ⟨((-4345, 4570, -1790), (-4670,
    -4585, -370), (-1510, 1030, 6295)), 4, 0, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0240 : BasePool := (.leaf ⟨((-5095, -530, 4090), (-3430,
    -3065, -4670), (2290, -5770, 2105)), 4, 0, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0241 : BasePool := (.node gPool5p50_pool50_part_0239
    gPool5p50_pool50_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0242 : BasePool := (.node gPool5p50_pool50_part_0238
    gPool5p50_pool50_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0243 : BasePool := (.leaf ⟨((-387, 5784,
    3060), (-6120, 765, -2220), (-2316, -2988, 5355)), 0, 1, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0244 : BasePool := (.leaf ⟨((-6147, 1080,
    -2004), (-1896, 765, 6228), (1260, 6420, -405)), 0, 3, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0245 : BasePool := (.node gPool5p50_pool50_part_0243
    gPool5p50_pool50_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0246 : BasePool := (.leaf ⟨((3645, 5340,
    1080), (-36, 1323, -6420), (-5448, 3564, 765)), 0, 4, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0247 : BasePool := (.leaf ⟨((1755, 6120, 1560),
    (1560, -1989, 6048), (6120, -1248, -1989)), 0, 5, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0248 : BasePool := (.node gPool5p50_pool50_part_0246
    gPool5p50_pool50_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0249 : BasePool := (.node gPool5p50_pool50_part_0245
    gPool5p50_pool50_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0250 : BasePool := (.node gPool5p50_pool50_part_0242
    gPool5p50_pool50_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0251 : BasePool := (.node gPool5p50_pool50_part_0235
    gPool5p50_pool50_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0252 : BasePool := (.node gPool5p50_pool50_part_0220
    gPool5p50_pool50_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0253 : BasePool := (.node gPool5p50_pool50_part_0189
    gPool5p50_pool50_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0254 : BasePool := (.node gPool5p50_pool50_part_0126
    gPool5p50_pool50_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0255 : BasePool := (.leaf ⟨((-6295, 1730, -590), (1370,
    3065, -5630), (-1210, -5530,
    -3305)), 2, 0, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0256 : BasePool := (.leaf ⟨((-4029, 3528, -3780), (-3528,
    -5379, -1260), (-3780, 1260,
    5205)), 0, 1, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0257 : BasePool := (.node gPool5p50_pool50_part_0255
    gPool5p50_pool50_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0258 : BasePool := (.leaf ⟨((-2085, -6120, -1080), (4248,
    -2235, 4464), (-4536, 720,
    4677)), 0, 2, 19, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0259 : BasePool := (.leaf ⟨((-4677, 4536, -720), (1080,
    2085, 6120), (4464, 4248, -2235)),
    0, 4, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0260 : BasePool := (.node gPool5p50_pool50_part_0258
    gPool5p50_pool50_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0261 : BasePool := (.node gPool5p50_pool50_part_0257
    gPool5p50_pool50_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0262 : BasePool := (.leaf ⟨((-6165, 972, -2004), (-2220,
    -2205, 5760), (180, 6096,
    2403)), 0, 5, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0263 : BasePool := (.leaf ⟨((2115, -3516, 5112), (3780,
    5013, 1884), (-4920, 2340, 3645)),
    0, 5, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0264 : BasePool := (.node gPool5p50_pool50_part_0262
    gPool5p50_pool50_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0265 : BasePool := (.leaf ⟨((6165, 2004, -972), (-180,
    -2403, -6096), (-2220, 5760,
    -2205)), 0, 6, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0266 : BasePool := (.leaf ⟨((-4515, 4176, -2268), (-2880,
    -4893, -3276), (-3780, -1260,
    5205)), 0, 6, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0267 : BasePool := (.node gPool5p50_pool50_part_0265
    gPool5p50_pool50_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0268 : BasePool := (.node gPool5p50_pool50_part_0264
    gPool5p50_pool50_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0269 : BasePool := (.node gPool5p50_pool50_part_0261
    gPool5p50_pool50_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0270 : BasePool := (.leaf ⟨((5335, -3530, -1430), (-3730,
    -4345,
    -3190), (770, 3410, -5545)), 1, 0, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0271 : BasePool := (.leaf ⟨((-4437, -1020, -4716), (4284,
    2115,
    -4488), (2220, -6120, -765)), 0, 2, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0272 : BasePool := (.node gPool5p50_pool50_part_0270
    gPool5p50_pool50_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0273 : BasePool := (.leaf ⟨((6165, 180, -2220), (372,
    -6525,
    504), (-2196, -600, -6147)), 0, 3, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0274 : BasePool := (.leaf ⟨((3645, -3240, 4380), (4920,
    4221, -972),
    (-2340, 3828, 4779)), 0, 5, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0275 : BasePool := (.node gPool5p50_pool50_part_0273
    gPool5p50_pool50_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0276 : BasePool := (.node gPool5p50_pool50_part_0272
    gPool5p50_pool50_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0277 : BasePool := (.leaf ⟨((5355, 2988, -2316), (-2220,
    -765, -6120), (-3060, 5784, 387)), 0, 5, 19, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0278 : BasePool := (.leaf ⟨((-3645, -4380, 3240), (2340,
    -4779,
    -3828), (4920, -972, 4221)), 0, 6, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0279 : BasePool := (.node gPool5p50_pool50_part_0277
    gPool5p50_pool50_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0280 : BasePool := (.leaf ⟨((6147, -2220, 504), (-2196,
    -6165, -372), (600, 180, -6525)), 0, 3, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0281 : BasePool := (.leaf ⟨((-2393, -6074, -590), (-3274,
    743,
    5630), (-5150, 2350, -3305)), 1, 1, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0282 : BasePool := (.node gPool5p50_pool50_part_0280
    gPool5p50_pool50_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0283 : BasePool := (.node gPool5p50_pool50_part_0279
    gPool5p50_pool50_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0284 : BasePool := (.node gPool5p50_pool50_part_0276
    gPool5p50_pool50_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0285 : BasePool := (.node gPool5p50_pool50_part_0269
    gPool5p50_pool50_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0286 : BasePool := (.leaf ⟨((4409,
    -2338, 4250), (-350, 5575, 3430), (-4838, -2534, 3625)), 1, 1, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0287 : BasePool := (.leaf ⟨((4457, 4226,
    -2290), (3326, -457, 5630), (3470, -4990, -2455)), 1, 1, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0288 : BasePool := (.node gPool5p50_pool50_part_0286
    gPool5p50_pool50_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0289 : BasePool := (.leaf ⟨((-4871,
    -3878, 2050), (-4010, 2695, -4430), (1778, -4546, -4375)), 1, 1, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0290 : BasePool := (.leaf ⟨((-5047,
    -3646, -2050), (-3346, 5447, -1450), (2510, -70, -6055)), 1, 1, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0291 : BasePool := (.node gPool5p50_pool50_part_0289
    gPool5p50_pool50_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0292 : BasePool := (.node gPool5p50_pool50_part_0288
    gPool5p50_pool50_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0293 : BasePool := (.leaf ⟨((-2473, -5914, 1370), (-4486,
    2777, 3890), (-4090, 530, -5095)), 1, 1, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0294 : BasePool := (.leaf ⟨((4745, 4310, 1370), (2998,
    -1511, -5630), (-3386, 4702, -3065)), 1, 1, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0295 : BasePool := (.node gPool5p50_pool50_part_0293
    gPool5p50_pool50_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0296 : BasePool := (.leaf ⟨((4409, 4250, -2338), (4838,
    -3625, 2534), (350, -3430, -5575)), 1, 2, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0297 : BasePool := (.leaf ⟨((4457, -2290, 4226), (-3470,
    2455, 4990), (-3326, -5630, 457)), 1, 2, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0298 : BasePool := (.node gPool5p50_pool50_part_0296
    gPool5p50_pool50_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0299 : BasePool := (.node gPool5p50_pool50_part_0295
    gPool5p50_pool50_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0300 : BasePool := (.node gPool5p50_pool50_part_0292
    gPool5p50_pool50_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0301 : BasePool := (.leaf ⟨((-6553, 50, -154), (-50,
    5305,
    3850), (154, 3850, -5303)), 1, 2, 6,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0302 : BasePool := (.leaf ⟨((-1559, -4730, -4262), (6362,
    -985, -1234), (250, -4430, 4825)), 1, 2, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0303 : BasePool := (.node gPool5p50_pool50_part_0301
    gPool5p50_pool50_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0304 : BasePool := (.leaf ⟨((4871, -2050, 3878), (-1778,
    4375, 4546), (-4010, -4430, 2695)), 1, 2, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0305 : BasePool := (.leaf ⟨((3865, 4930, 1930), (-5294,
    3625, 1342), (-58, -2350, 6119)), 1, 3, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0306 : BasePool := (.node gPool5p50_pool50_part_0304
    gPool5p50_pool50_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0307 : BasePool := (.node gPool5p50_pool50_part_0303
    gPool5p50_pool50_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0308 : BasePool := (.leaf ⟨((4727, 2750, 3614), (-2350,
    5945, -1450), (-3886, -250, 5273)), 1, 3, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0309 : BasePool := (.leaf ⟨((3991, -1190, 5062), (4438,
    4105, -2534), (-2710, 4970, 3305)), 1, 3, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0310 : BasePool := (.node gPool5p50_pool50_part_0308
    gPool5p50_pool50_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0311 : BasePool := (.leaf ⟨((-5593, -550, 3374), (-2890,
    -2695, -5230), (1826, -5950, 2057)), 1, 3, 14,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0312 : BasePool := (.leaf ⟨((-4121, -4430, -2522), (4622,
    -4615, 554), (-2150, -1430, 6025)), 1, 3, 14,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0313 : BasePool := (.node gPool5p50_pool50_part_0311
    gPool5p50_pool50_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0314 : BasePool := (.node gPool5p50_pool50_part_0310
    gPool5p50_pool50_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0315 : BasePool := (.node gPool5p50_pool50_part_0307
    gPool5p50_pool50_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0316 : BasePool := (.node gPool5p50_pool50_part_0300
    gPool5p50_pool50_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0317 : BasePool := (.node gPool5p50_pool50_part_0285
    gPool5p50_pool50_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0318 : BasePool := (.leaf ⟨((3143, -550, 5726), (-1910,
    6055, 1630),
    (-5426, -2450, 2743)), 1, 3, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0319 : BasePool := (.leaf ⟨((631, 4870, 4342), (-842,
    -4265,
    4906), (6470,
    -1030, 215)), 1, 3, 19, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0320 : BasePool := (.node gPool5p50_pool50_part_0318
    gPool5p50_pool50_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0321 : BasePool := (.leaf ⟨((-4471, 4178, -2350), (2270,
    -985, -6070),
    (-4222, -4954, -775)), 1, 4, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0322 : BasePool := (.leaf ⟨((3865, 1930, 4930), (-58,
    6119,
    -2350), (-5294,
    1342, 3625)), 1, 4, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0323 : BasePool := (.node gPool5p50_pool50_part_0321
    gPool5p50_pool50_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0324 : BasePool := (.node gPool5p50_pool50_part_0320
    gPool5p50_pool50_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0325 : BasePool := (.leaf ⟨((-4873, -3886, 2030), (-3886,
    2423,
    -4690), (2030, -4690, -4105)), 1, 4, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0326 : BasePool := (.leaf ⟨((4727, 3614, 2750), (-3886,
    5273, -250),
    (-2350, -1450, 5945)), 1, 4, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0327 : BasePool := (.node gPool5p50_pool50_part_0325
    gPool5p50_pool50_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0328 : BasePool := (.leaf ⟨((3767, 1694, 5090), (4606,
    2167,
    -4130),
    (-2750, 5950, 55)), 1, 4, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0329 : BasePool := (.leaf ⟨((5593, -3374, 550), (-1826,
    -2057, 5950), (-2890,
    -5230, -2695)), 1, 4, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0330 : BasePool := (.node gPool5p50_pool50_part_0328
    gPool5p50_pool50_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0331 : BasePool := (.node gPool5p50_pool50_part_0327
    gPool5p50_pool50_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0332 : BasePool := (.node gPool5p50_pool50_part_0324
    gPool5p50_pool50_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0333 : BasePool := (.leaf ⟨((103, -6554, -50), (4054,
    103,
    -5150), (5150, 50, 4055)), 1, 4, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0334 : BasePool := (.leaf ⟨((2855, 4226, 4118), (4030,
    1945,
    -4790),
    (-4310, 4618, -1751)), 1, 5, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0335 : BasePool := (.node gPool5p50_pool50_part_0333
    gPool5p50_pool50_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0336 : BasePool := (.leaf ⟨((905, 3758, 5294), (4510,
    3481,
    -3242),
    (-4670, 4090, -2105)), 1, 5, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0337 : BasePool := (.leaf ⟨((5735, 2186, -2302), (170,
    4535,
    4730), (3170,
    -4198, 3911)), 1, 5, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0338 : BasePool := (.node gPool5p50_pool50_part_0336
    gPool5p50_pool50_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0339 : BasePool := (.node gPool5p50_pool50_part_0335
    gPool5p50_pool50_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0340 : BasePool := (.leaf ⟨((3815, 4802, -2314), (-4670,
    1639,
    -4298), (-2570, 4150, 4375)), 1, 5, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0341 : BasePool := (.leaf ⟨((5705, 2978, -1246), (-610,
    3479, 5522),
    (3170, -4690, 3305)), 1, 5, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0342 : BasePool := (.node gPool5p50_pool50_part_0340
    gPool5p50_pool50_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0343 : BasePool := (.leaf ⟨((-4585, -3514, 3098), (-1030,
    4985, 4130),
    (-4570, 2402, -4039)), 1, 5, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0344 : BasePool := (.leaf ⟨((2855, -2506, 5342), (-1030,
    -6055, -2290),
    (5810, 158, -3031)), 1, 5, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0345 : BasePool := (.node gPool5p50_pool50_part_0343
    gPool5p50_pool50_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0346 : BasePool := (.node gPool5p50_pool50_part_0342
    gPool5p50_pool50_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0347 : BasePool := (.node gPool5p50_pool50_part_0339
    gPool5p50_pool50_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0348 : BasePool := (.node gPool5p50_pool50_part_0332
    gPool5p50_pool50_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0349 : BasePool := (.leaf ⟨((2585, -1546,
    5822), (-5770, -2455, 1910), (1730, -5878, -2329)), 1, 5, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0350 : BasePool := (.leaf ⟨((3305, -2710,
    4970), (-3850, 3143, 4274), (-4150, -5074, -7)), 1, 5, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0351 : BasePool := (.node gPool5p50_pool50_part_0349
    gPool5p50_pool50_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0352 : BasePool := (.leaf ⟨((-905, -5294,
    -3758), (-4670, -2105, 4090), (-4510, 3242, -3481)), 1, 6, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0353 : BasePool := (.leaf ⟨((5705, -1246,
    2978), (3170, 3305, -4690), (-610, 5522, 3479)), 1, 6, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0354 : BasePool := (.node gPool5p50_pool50_part_0352
    gPool5p50_pool50_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0355 : BasePool := (.node gPool5p50_pool50_part_0351
    gPool5p50_pool50_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0356 : BasePool := (.leaf ⟨((2855,
    4118, 4226), (-4310, -1751, 4618), (4030, -4790, 1945)), 1, 6, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0357 : BasePool := (.leaf ⟨((3815, -2314,
    4802), (-2570, 4375, 4150), (-4670, -4298, 1639)), 1, 6, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0358 : BasePool := (.node gPool5p50_pool50_part_0356
    gPool5p50_pool50_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0359 : BasePool := (.leaf ⟨((-3305,
    -4970, 2710), (4150, 7, 5074), (-3850, 4274, 3143)), 1, 6, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0360 : BasePool := (.leaf ⟨((-4825, 2858,
    -3394), (4150, 4681, -1958), (1570, -3590, -5255)), 1, 6, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0361 : BasePool := (.node gPool5p50_pool50_part_0359
    gPool5p50_pool50_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0362 : BasePool := (.node gPool5p50_pool50_part_0358
    gPool5p50_pool50_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0363 : BasePool := (.node gPool5p50_pool50_part_0355
    gPool5p50_pool50_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0364 : BasePool := (.leaf ⟨((-5545, 1430, -3190), (3190,
    -377, -5714), (-1430, -6386, -377)), 1, 6, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0365 : BasePool := (.leaf ⟨((-503, -2954, -5830), (6454,
    697, -910), (1030, -5810, 2855)), 2, 1, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0366 : BasePool := (.node gPool5p50_pool50_part_0364
    gPool5p50_pool50_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0367 : BasePool := (.leaf ⟨((-4345, 4790, -1070), (4262,
    4391, 2350), (2434, 862, -6025)), 2, 1, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0368 : BasePool := (.leaf ⟨((-1945, -610, -6230), (-6098,
    -1289, 2030), (-1414, 6398, -185)), 2, 1, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0369 : BasePool := (.node gPool5p50_pool50_part_0367
    gPool5p50_pool50_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0370 : BasePool := (.node gPool5p50_pool50_part_0366
    gPool5p50_pool50_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0371 : BasePool := (.leaf ⟨((4825, 250, 4430), (-2378,
    5671,
    2270), (-3746, -3278, 4265)), 2, 1, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0372 : BasePool := (.leaf ⟨((-2057, -1826, -5950),
    (-3374,
    5593, -550), (5230, 2890, -2695)), 2, 1, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0373 : BasePool := (.node gPool5p50_pool50_part_0371
    gPool5p50_pool50_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0374 : BasePool := (.leaf ⟨((5417, -394, 3670), (-3194,
    -3767, 4310), (1850, -5350, -3305)), 2, 1, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0375 : BasePool := (.leaf ⟨((3065, 4670, 3430), (3038,
    2009,
    -5450), (-4934, 4138, -1225)), 2, 1, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0376 : BasePool := (.node gPool5p50_pool50_part_0374
    gPool5p50_pool50_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0377 : BasePool := (.node gPool5p50_pool50_part_0373
    gPool5p50_pool50_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0378 : BasePool := (.node gPool5p50_pool50_part_0370
    gPool5p50_pool50_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0379 : BasePool := (.node gPool5p50_pool50_part_0363
    gPool5p50_pool50_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0380 : BasePool := (.node gPool5p50_pool50_part_0348
    gPool5p50_pool50_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0381 : BasePool := (.node gPool5p50_pool50_part_0317
    gPool5p50_pool50_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0382 : BasePool := (.leaf ⟨((2167, 4606, 4130), (1694,
    3767,
    -5090),
    (-5950, 2750, 55)), 2, 1, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0383 : BasePool := (.leaf ⟨((5879, -2290, -1778), (-2878,
    -5095, -2954),
    (-350, 3430, -5575)), 2, 2, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0384 : BasePool := (.node gPool5p50_pool50_part_0382
    gPool5p50_pool50_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0385 : BasePool := (.leaf ⟨((-1639, -4150, -4802),
    (-4298,
    4375,
    -2314), (4670, 2570, -3815)), 2, 2, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0386 : BasePool := (.leaf ⟨((-4985, 4030, 1370), (-2686,
    -4615, 3802),
    (3302, 2330, 5161)), 2, 2, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0387 : BasePool := (.node gPool5p50_pool50_part_0385
    gPool5p50_pool50_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0388 : BasePool := (.node gPool5p50_pool50_part_0384
    gPool5p50_pool50_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0389 : BasePool := (.leaf ⟨((-2665, -5830, -1370), (1126,
    985, -6382), (5882, -2830, 601)), 2, 2, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0390 : BasePool := (.leaf ⟨((-2473, -2050, -5714),
    (-1010,
    -5945, 2570), (-5986, 1850, 1927)), 2, 2, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0391 : BasePool := (.node gPool5p50_pool50_part_0389
    gPool5p50_pool50_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0392 : BasePool := (.leaf ⟨((-2471, -2030, -5722),
    (5678, 1415, -2954), (2150, -6070, 1225)), 2, 3, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0393 : BasePool := (.leaf ⟨((-4825, -1570, 4150),
    (3394, -5255, 1958), (2858, 3590, 4681)), 2, 3, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0394 : BasePool := (.node gPool5p50_pool50_part_0392
    gPool5p50_pool50_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0395 : BasePool := (.node gPool5p50_pool50_part_0391
    gPool5p50_pool50_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0396 : BasePool := (.node gPool5p50_pool50_part_0388
    gPool5p50_pool50_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0397 : BasePool := (.leaf ⟨((-5305, 2270, -3110), (3586,
    985, -5398), (-1402, -6070, -2039)), 2, 3, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0398 : BasePool := (.leaf ⟨((-1097, -5654, -3130),
    (-4954,
    -1303, 4090), (-4150, 3050, -4055)), 2, 4, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0399 : BasePool := (.node gPool5p50_pool50_part_0397
    gPool5p50_pool50_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0400 : BasePool := (.leaf ⟨((295, -4310, -4930), (842,
    4919,
    -4250), (6494, -442, 775)), 2, 4, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0401 : BasePool := (.leaf ⟨((-3305, -4310, -3670), (-278,
    -4121, 5090), (-5654, 2722, 1895)), 2, 4, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0402 : BasePool := (.node gPool5p50_pool50_part_0400
    gPool5p50_pool50_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0403 : BasePool := (.node gPool5p50_pool50_part_0399
    gPool5p50_pool50_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0404 : BasePool := (.leaf ⟨((6505, 610, 530), (-338,
    5959,
    -2710), (-734, 2662, 5945)), 2, 4, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0405 : BasePool := (.leaf ⟨((-695, -3890, -5230), (1538,
    -5209, 3670), (-6334, -838, 1465)), 2, 4, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0406 : BasePool := (.node gPool5p50_pool50_part_0404
    gPool5p50_pool50_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0407 : BasePool := (.leaf ⟨((2855, 5810, 1030), (5342,
    -3031, 2290), (2506, -158, -6055)), 2, 4, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0408 : BasePool := (.leaf ⟨((-4759, -4438, 790), (2150,
    -1225, 6070), (-3962, 4666, 2345)), 2, 4, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0409 : BasePool := (.node gPool5p50_pool50_part_0407
    gPool5p50_pool50_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0410 : BasePool := (.node gPool5p50_pool50_part_0406
    gPool5p50_pool50_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0411 : BasePool := (.node gPool5p50_pool50_part_0403
    gPool5p50_pool50_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0412 : BasePool := (.node gPool5p50_pool50_part_0396
    gPool5p50_pool50_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0413 : BasePool := (.leaf ⟨((-985, -370, -6470), (5458,
    3481, -1030), (3494, -5542,
    -215)), 2, 4, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0414 : BasePool := (.leaf ⟨((-4535, -4670, 770), (-3682,
    4151, 3490), (-2974, 1982,
    -5495)), 2, 4, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0415 : BasePool := (.node gPool5p50_pool50_part_0413
    gPool5p50_pool50_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0416 : BasePool := (.leaf ⟨((4727, -3886, 2350), (-3614,
    -5273, -1450), (2750,
    -250, -5945)), 2, 4, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0417 : BasePool := (.leaf ⟨((3767, 1694, -5090), (4606,
    2167, 4130), (2750, -5950,
    55)), 2, 4, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0418 : BasePool := (.node gPool5p50_pool50_part_0416
    gPool5p50_pool50_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0419 : BasePool := (.node gPool5p50_pool50_part_0415
    gPool5p50_pool50_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0420 : BasePool := (.leaf ⟨((3527, 2414, -4970), (-2414,
    5977, 1190), (4970,
    1190, 4105)), 2, 4, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0421 : BasePool := (.leaf ⟨((-6025, -250, -2570), (-698,
    6439, 1010), (2486, 1202,
    -5945)), 2, 4, 19, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0422 : BasePool := (.node gPool5p50_pool50_part_0420
    gPool5p50_pool50_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0423 : BasePool := (.leaf ⟨((-4345, 1070, -4790), (-3410,
    3943, 3974), (3530,
    5126, -2057)), 2, 5, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0424 : BasePool := (.leaf ⟨((6215, -1342, 1594), (-1570,
    281, 6358), (-1370, -6410,
    -55)), 2, 5, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0425 : BasePool := (.node gPool5p50_pool50_part_0423
    gPool5p50_pool50_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0426 : BasePool := (.node gPool5p50_pool50_part_0422
    gPool5p50_pool50_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0427 : BasePool := (.node gPool5p50_pool50_part_0419
    gPool5p50_pool50_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0428 : BasePool := (.leaf ⟨((4055, 3050, 4150), (4150,
    -5063, -334),
    (3050, 2834, -5063)), 2, 5, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0429 : BasePool := (.leaf ⟨((5495, 3410, -1070), (-3490,
    4697, -2954), (-770,
    3046, 5753)), 2, 5, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0430 : BasePool := (.node gPool5p50_pool50_part_0428
    gPool5p50_pool50_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0431 : BasePool := (.leaf ⟨((4985, 4046, -1322), (4130,
    -4105, 3010), (1030,
    -3122, -5671)), 2, 5, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0432 : BasePool := (.leaf ⟨((-6455, -530, 1010), (1010,
    -5353, 3646), (530, 3746,
    5353)), 2, 5, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0433 : BasePool := (.node gPool5p50_pool50_part_0431
    gPool5p50_pool50_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0434 : BasePool := (.node gPool5p50_pool50_part_0430
    gPool5p50_pool50_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0435 : BasePool := (.leaf ⟨((6025, 2434, -862), (1070,
    -4345, -4790),
    (-2350, 4262, -4391)), 2, 6, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0436 : BasePool := (.leaf ⟨((3655, 3226, 4382), (2170,
    -5705, 2390), (4990,
    118, -4249)), 2, 6, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0437 : BasePool := (.node gPool5p50_pool50_part_0435
    gPool5p50_pool50_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0438 : BasePool := (.leaf ⟨((-1175, 742, -6406), (4550,
    -4519, -1358), (-4570,
    -4690, 295)), 2, 6, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0439 : BasePool := (.leaf ⟨((6055, 1450, -2050), (-2390,
    1687, -5866), (-770, 6166,
    2087)), 2, 6, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0440 : BasePool := (.node gPool5p50_pool50_part_0438
    gPool5p50_pool50_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0441 : BasePool := (.node gPool5p50_pool50_part_0437
    gPool5p50_pool50_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0442 : BasePool := (.node gPool5p50_pool50_part_0434
    gPool5p50_pool50_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0443 : BasePool := (.node gPool5p50_pool50_part_0427
    gPool5p50_pool50_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0444 : BasePool := (.node gPool5p50_pool50_part_0412
    gPool5p50_pool50_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0445 : BasePool := (.leaf ⟨((-5095, -3430, 2290),
    (3590, -1897, 5146), (-2030, 5254, 3353)), 2, 6, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0446 : BasePool := (.leaf ⟨((-3305, -5570, 1010), (5150,
    -2473, 3214), (-2350, 2414, 5623)), 2, 6, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0447 : BasePool := (.node gPool5p50_pool50_part_0445
    gPool5p50_pool50_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0448 : BasePool := (.leaf ⟨((5095, 4090, 530), (1370,
    -2473, 5914), (3890, -4486, -2777)), 2, 6, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0449 : BasePool := (.leaf ⟨((5945, 2750, 250), (-2050,
    4793,
    -3974), (-1850, 3526, 5207)), 2, 6, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0450 : BasePool := (.node gPool5p50_pool50_part_0448
    gPool5p50_pool50_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0451 : BasePool := (.node gPool5p50_pool50_part_0447
    gPool5p50_pool50_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0452 : BasePool := (.leaf ⟨((5879, -1778, -2290),
    (-350, -5575, 3430), (-2878, -2954, -5095)), 3, 1, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0453 : BasePool := (.leaf ⟨((2455, 5990, 1030), (1402,
    -1639, 6190), (5914, -2098, -1895)), 3, 1, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0454 : BasePool := (.node gPool5p50_pool50_part_0452
    gPool5p50_pool50_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0455 : BasePool := (.leaf ⟨((-1735, -6230, 1070),
    (1478, 679, 6350), (-6146, 1922, 1225)), 3, 1, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0456 : BasePool := (.leaf ⟨((1639, 4802, 4150), (-4670,
    3815, -2570), (-4298, -2314, 4375)), 3, 1, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0457 : BasePool := (.node gPool5p50_pool50_part_0455
    gPool5p50_pool50_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0458 : BasePool := (.node gPool5p50_pool50_part_0454
    gPool5p50_pool50_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0459 : BasePool := (.node gPool5p50_pool50_part_0451
    gPool5p50_pool50_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0460 : BasePool := (.leaf ⟨((1225,
    350, 6430), (6418, -601, -1190), (526, 6518, -455)), 3, 1, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0461 : BasePool := (.leaf ⟨((4825, -4150,
    1570), (-2458, -569, 6050), (-3694, -5042, -1975)), 3, 1, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0462 : BasePool := (.node gPool5p50_pool50_part_0460
    gPool5p50_pool50_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0463 : BasePool := (.leaf ⟨((2473,
    5714, 2050), (5986, -1927, -1850), (-1010, 2570, -5945)), 3, 1, 19, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0464 : BasePool := (.leaf ⟨((503, 5830,
    2954), (1030, 2855, -5810), (-6454, 910, -697)), 3, 2, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0465 : BasePool := (.node gPool5p50_pool50_part_0463
    gPool5p50_pool50_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0466 : BasePool := (.node gPool5p50_pool50_part_0462
    gPool5p50_pool50_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0467 : BasePool := (.leaf ⟨((-4345, -1070, 4790), (-2434,
    6025, -862), (-4262, -2350, -4391)), 3, 2, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0468 : BasePool := (.leaf ⟨((-3095, -4870, -3110),
    (-5626,
    1735, 2882), (-1318, 4030, -4999)), 3, 2, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0469 : BasePool := (.node gPool5p50_pool50_part_0467
    gPool5p50_pool50_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0470 : BasePool := (.leaf ⟨((4825, 4430, 250), (3746,
    -4265,
    3278), (2378, -2270, -5671)), 3, 2, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0471 : BasePool := (.leaf ⟨((5593, -2890, -1826), (-550,
    2695, -5950), (3374, 5230, 2057)), 3, 2, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0472 : BasePool := (.node gPool5p50_pool50_part_0470
    gPool5p50_pool50_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0473 : BasePool := (.node gPool5p50_pool50_part_0469
    gPool5p50_pool50_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0474 : BasePool := (.node gPool5p50_pool50_part_0466
    gPool5p50_pool50_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0475 : BasePool := (.node gPool5p50_pool50_part_0459
    gPool5p50_pool50_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0476 : BasePool := (.leaf ⟨((2167, 4130, 4606), (5950,
    -55,
    -2750), (-1694, 5090, -3767)),
    3, 2, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0477 : BasePool := (.leaf ⟨((-3065, -3430, -4670),
    (-4934,
    -1225, 4138), (-3038, 5450, -2009)), 3,
    2, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0478 : BasePool := (.node gPool5p50_pool50_part_0476
    gPool5p50_pool50_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0479 : BasePool := (.leaf ⟨((-1097, -3130, -5654),
    (-4150,
    -4055, 3050), (-4954, 4090,
    -1303)), 3, 3, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0480 : BasePool := (.leaf ⟨((5815, 1070, 2830), (-146,
    -6025, 2578), (3022, -2350,
    -5321)), 3, 3, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0481 : BasePool := (.node gPool5p50_pool50_part_0479
    gPool5p50_pool50_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0482 : BasePool := (.node gPool5p50_pool50_part_0478
    gPool5p50_pool50_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0483 : BasePool := (.leaf ⟨((-2441, -5830, 1738), (5962,
    -2665, -566),
    (1210, 1370, 6295)), 3, 3, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0484 : BasePool := (.leaf ⟨((985, 6470, 370), (-3494,
    215,
    5542), (5458,
    -1030, 3481)), 3, 3, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0485 : BasePool := (.node gPool5p50_pool50_part_0483
    gPool5p50_pool50_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0486 : BasePool := (.leaf ⟨((6505, 530, 610), (-734,
    5945,
    2662), (-338,
    -2710, 5959)), 3, 3, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0487 : BasePool := (.leaf ⟨((-3305, -3670, -4310),
    (-5654,
    1895, 2722), (-278,
    5090, -4121)), 3, 3, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0488 : BasePool := (.node gPool5p50_pool50_part_0486
    gPool5p50_pool50_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0489 : BasePool := (.node gPool5p50_pool50_part_0485
    gPool5p50_pool50_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0490 : BasePool := (.node gPool5p50_pool50_part_0482
    gPool5p50_pool50_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0491 : BasePool := (.leaf ⟨((-3527, 4970, -2414), (4970,
    4105, 1190), (2414, -1190, -5977)), 3, 3, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0492 : BasePool := (.leaf ⟨((3767, -5090, 1694), (2750,
    55,
    -5950), (4606, 4130, 2167)), 3, 3, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0493 : BasePool := (.node gPool5p50_pool50_part_0491
    gPool5p50_pool50_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0494 : BasePool := (.leaf ⟨((-6025, -2570, -250), (2486,
    -5945, 1202), (-698, 1010, 6439)), 3, 3, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0495 : BasePool := (.leaf ⟨((-4727, -2350, 3886), (2750,
    -5945,
    -250), (3614, 1450, 5273)), 3, 3, 19, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0496 : BasePool := (.node gPool5p50_pool50_part_0494
    gPool5p50_pool50_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0497 : BasePool := (.node gPool5p50_pool50_part_0493
    gPool5p50_pool50_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0498 : BasePool := (.leaf ⟨((2471, 5722, 2030), (2150,
    1225, -6070), (-5678, 2954, -1415)), 3, 4, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0499 : BasePool := (.leaf ⟨((-6025, 2350, 1070), (-2578,
    -5321, -2830), (-146, -3022, 5815)), 3, 4, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0500 : BasePool := (.node gPool5p50_pool50_part_0498
    gPool5p50_pool50_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0501 : BasePool := (.leaf ⟨((1001, 1282, 6350),
    (-5330, 3815, 70), (-3682, -5174, 1625)), 3, 4, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0502 : BasePool := (.leaf ⟨((-5305, -3110, 2270), (1402,
    2039, 6070), (-3586, 5398, -985)), 3, 4, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0503 : BasePool := (.node gPool5p50_pool50_part_0501
    gPool5p50_pool50_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0504 : BasePool := (.node gPool5p50_pool50_part_0500
    gPool5p50_pool50_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0505 : BasePool := (.node gPool5p50_pool50_part_0497
    gPool5p50_pool50_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0506 : BasePool := (.node gPool5p50_pool50_part_0490
    gPool5p50_pool50_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0507 : BasePool := (.node gPool5p50_pool50_part_0475
    gPool5p50_pool50_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0508 : BasePool := (.node gPool5p50_pool50_part_0444
    gPool5p50_pool50_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0509 : BasePool := (.node gPool5p50_pool50_part_0381
    gPool5p50_pool50_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p50_pool50_part_0510 : BasePool := (.node gPool5p50_pool50_part_0254
    gPool5p50_pool50_part_0509)

/-- Generated certificate root. -/
noncomputable def pool50 : BasePool := gPool5p50_pool50_part_0510

theorem pool50_ok : poolValid 19 23 dirs19 dirs23 pool50 = true := by
  decide +kernel

end Sun273568.Quad.Geo5
