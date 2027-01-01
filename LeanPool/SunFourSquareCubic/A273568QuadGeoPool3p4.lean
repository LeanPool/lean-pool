/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable3

/-! # Quad Geo Pool3p4 -/

@[expose] public section

namespace Sun273568.Quad.Geo3
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool4` for the quad geo pool3p4 case. -/
noncomputable abbrev gPool3p4_pool4_part_0000 : BasePool := (.leaf ⟨((4895, -2050, -5150), (3410,
    -4303, 4954), (-4370, -5654, -1903)), 2, 6, 10, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0001 : BasePool := (.leaf ⟨((-4495, -1090, 5770), (-4930,
    -3247, -4454), (3190, -6554, 1247)), 2, 6, 10, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0002 : BasePool := (.node gPool3p4_pool4_part_0000
    gPool3p4_pool4_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0003 : BasePool := (.leaf ⟨((-2095, 4790, 5230),
    (1910, 5633, -4394), (-6830, 106, -2833)), 2, 6, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0004 : BasePool := (.leaf ⟨((7105, 526, 1982), (-2030,
    2815, 6530), (-290, -6818, 2849)), 2, 6, 12, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0005 : BasePool := (.node gPool3p4_pool4_part_0003
    gPool3p4_pool4_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0006 : BasePool := (.node gPool3p4_pool4_part_0002
    gPool3p4_pool4_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0007 : BasePool := (.leaf ⟨((-7265, 958, -994),
    (370, 6481, 3542), (1330, 3430, -6415)), 2, 6, 14, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0008 : BasePool := (.leaf ⟨((-5185, 2078, 4846), (-4930,
    -4321, -3422), (1870, -5630, 4415)), 2, 6, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0009 : BasePool := (.node gPool3p4_pool4_part_0007
    gPool3p4_pool4_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0010 : BasePool := (.leaf ⟨((-3775, -4250, 4730),
    (-6358, 2431, -2890), (106, -5542, -4895)), 3, 1, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0011 : BasePool := (.leaf ⟨((3521, -4922, 4250),
    (-5110, 895, 5270), (-4022, -5446, -2975)), 3, 1, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0012 : BasePool := (.node gPool3p4_pool4_part_0010
    gPool3p4_pool4_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0013 : BasePool := (.node gPool3p4_pool4_part_0009
    gPool3p4_pool4_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0014 : BasePool := (.node gPool3p4_pool4_part_0006
    gPool3p4_pool4_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0015 : BasePool := (.leaf ⟨((7247, -1454, 230), (254, 97,
    -7390), (1450, 7250, 145)), 3, 1, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0016 : BasePool := (.leaf ⟨((-6641,
    -1738, -2750), (-3190, 4705, 4730), (638, 5434, -4975)), 3, 1, 7, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0017 : BasePool := (.node gPool3p4_pool4_part_0015
    gPool3p4_pool4_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0018 : BasePool := (.leaf ⟨((5615,
    -2630, -4030), (502, -5839, 4510), (-4786, -3698, -4255)), 3, 1, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0019 : BasePool := (.leaf ⟨((-4031,
    5642, -2570), (-5510, -1855, 4570), (2842, 4406, 5215)), 3, 1, 11, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0020 : BasePool := (.node gPool3p4_pool4_part_0018
    gPool3p4_pool4_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0021 : BasePool := (.node gPool3p4_pool4_part_0017
    gPool3p4_pool4_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0022 : BasePool := (.leaf ⟨((4255, -4510, 4030), (3698,
    5839,
    2630), (-4786, 502, 5615)), 3, 1, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0023 : BasePool := (.leaf ⟨((2431,
    -5542, -4250), (-2890, -4895, 4730), (-6358, 106, -3775)), 3, 1, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0024 : BasePool := (.node gPool3p4_pool4_part_0022
    gPool3p4_pool4_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0025 : BasePool := (.leaf ⟨((-4369, 658, 5930), (5950,
    1025,
    4270), (-442, 7294, -1135)), 3, 1, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0026 : BasePool := (.leaf ⟨((-5185, -2630, -4570), (1462,
    5441, -4790), (5066, -4262, -3295)), 3, 1, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0027 : BasePool := (.node gPool3p4_pool4_part_0025
    gPool3p4_pool4_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0028 : BasePool := (.node gPool3p4_pool4_part_0024
    gPool3p4_pool4_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0029 : BasePool := (.node gPool3p4_pool4_part_0021
    gPool3p4_pool4_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0030 : BasePool := (.node gPool3p4_pool4_part_0014
    gPool3p4_pool4_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0031 : BasePool := (.leaf ⟨((1105, 3590, 6370), (6902,
    -2639,
    290), (2414, 5902, -3745)), 3,
    1, 18, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0032 : BasePool := (.leaf ⟨((5423, -2486, 4370), (986,
    -5777,
    -4510), (4930, 3890, -3905)), 3, 1, 18,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0033 : BasePool := (.node gPool3p4_pool4_part_0031
    gPool3p4_pool4_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0034 : BasePool := (.leaf ⟨((-2353, 6970, -754), (950,
    1105,
    7250), (6946, 2210, -1247)), 3, 2, 2,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0035 : BasePool := (.leaf ⟨((6335, -3230, 2030), (-3394,
    -2975, 5858), (-1742, -5950, -4031)), 3, 2, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0036 : BasePool := (.node gPool3p4_pool4_part_0034
    gPool3p4_pool4_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0037 : BasePool := (.node gPool3p4_pool4_part_0033
    gPool3p4_pool4_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0038 : BasePool := (.leaf ⟨((4079, 1870, -5878), (-5678,
    -1615, -4454), (-2410, 6970, 545)), 3, 2,
    2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0039 : BasePool := (.leaf ⟨((6287, -3470, 1766), (-3890,
    -5455, 3130), (-166, -3590, -6463)), 3, 2, 5,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0040 : BasePool := (.node gPool3p4_pool4_part_0038
    gPool3p4_pool4_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0041 : BasePool := (.leaf ⟨((-5983, 2290, -3694), (-590,
    -6655, -3170), (-4306, -2270, 5567)), 3, 2,
    5, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0042 : BasePool := (.leaf ⟨((-271, 6550, 3422), (22, 3425,
    -6554), (-7390, -230, -145)), 3, 2, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0043 : BasePool := (.node gPool3p4_pool4_part_0041
    gPool3p4_pool4_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0044 : BasePool := (.node gPool3p4_pool4_part_0040
    gPool3p4_pool4_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0045 : BasePool := (.node gPool3p4_pool4_part_0037
    gPool3p4_pool4_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0046 : BasePool := (.leaf ⟨((-3631, 6070, -2158), (2042,
    -1265, -6994), (-6110, -4030,
    -1055)), 3, 2, 8, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0047 : BasePool := (.leaf ⟨((3409, -5650, -3338), (6562,
    2975,
    1666), (70, -3730, 6385)),
    3, 2, 8, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0048 : BasePool := (.node gPool3p4_pool4_part_0046
    gPool3p4_pool4_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0049 : BasePool := (.leaf ⟨((-3745, 6370, 290), (2414,
    1105,
    6902), (5902, 3590, -2639)),
    3, 2, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0050 : BasePool := (.leaf ⟨((-2975, 5270, -4250), (-5446,
    895,
    4922), (4022, 5110, 3521)), 3, 2,
    12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0051 : BasePool := (.node gPool3p4_pool4_part_0049
    gPool3p4_pool4_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0052 : BasePool := (.node gPool3p4_pool4_part_0048
    gPool3p4_pool4_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0053 : BasePool := (.leaf ⟨((-3679, 5110, 3878), (4522,
    -1105,
    5746), (4550, 5230,
    -2575)), 3, 2, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0054 : BasePool := (.leaf ⟨((4895, -4370, 3410), (526,
    4895,
    5518), (-5518, -3410,
    3551)), 3, 2, 12, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0055 : BasePool := (.node gPool3p4_pool4_part_0053
    gPool3p4_pool4_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0056 : BasePool := (.leaf ⟨((-2975, 3230, 5950), (6574,
    -175,
    3382), (1618, 6650,
    -2801)), 3, 2, 12, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0057 : BasePool := (.leaf ⟨((-6385, -2030, -3130), (1954,
    -7105, 622), (-3178, -290,
    6671)), 3, 2, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0058 : BasePool := (.node gPool3p4_pool4_part_0056
    gPool3p4_pool4_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0059 : BasePool := (.node gPool3p4_pool4_part_0055
    gPool3p4_pool4_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0060 : BasePool := (.node gPool3p4_pool4_part_0052
    gPool3p4_pool4_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0061 : BasePool := (.node gPool3p4_pool4_part_0045
    gPool3p4_pool4_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0062 : BasePool := (.node gPool3p4_pool4_part_0030
    gPool3p4_pool4_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0063 : BasePool := (.leaf ⟨((-1519, 2590, 6758),
    (-5858, -4495, 406), (4250, -5270, 2975)), 3, 2, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0064 : BasePool := (.leaf ⟨((-3073, 6250, 2486), (-3430,
    895, -6490), (-5786, -3850, 2527)), 3, 2, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0065 : BasePool := (.node gPool3p4_pool4_part_0063
    gPool3p4_pool4_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0066 : BasePool := (.leaf ⟨((-7055, -1870, -1190),
    (-1666, 1855, 6962), (-1462, 6910, -2191)), 3, 2, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0067 : BasePool := (.leaf ⟨((2465, -6230, -3130),
    (-986, 2975, -6698), (6902, 2650, 161)), 3, 2, 17, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0068 : BasePool := (.node gPool3p4_pool4_part_0066
    gPool3p4_pool4_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0069 : BasePool := (.node gPool3p4_pool4_part_0065
    gPool3p4_pool4_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0070 : BasePool := (.leaf ⟨((-3295, 3670,
    5510), (3046, 6305, -2378), (-5878, 1210, -4321)), 3, 3, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0071 : BasePool := (.leaf ⟨((-7183, -470, 1694),
    (-1190, 6545, -3230), (-1294, -3410, -6433)), 3, 3, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0072 : BasePool := (.node gPool3p4_pool4_part_0070
    gPool3p4_pool4_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0073 : BasePool := (.leaf ⟨((2015, -3170,
    -6370), (6434, -2015, 3038), (-3038, -6370, 2209)), 3, 3, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0074 : BasePool := (.leaf ⟨((-3311, 4550,
    4798), (6602, 2575, 2114), (-370, 5230, -5215)), 3, 3, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0075 : BasePool := (.node gPool3p4_pool4_part_0073
    gPool3p4_pool4_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0076 : BasePool := (.node gPool3p4_pool4_part_0072
    gPool3p4_pool4_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0077 : BasePool := (.node gPool3p4_pool4_part_0069
    gPool3p4_pool4_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0078 : BasePool := (.leaf ⟨((-7199, 1610, -518), (-518,
    -4255,
    -6026), (-1610, -5830, 4255)), 3, 3, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0079 : BasePool := (.leaf ⟨((7009, 2330, -362), (1462,
    -5185,
    -5066), (-1850, 4730, -5375)), 3, 3, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0080 : BasePool := (.node gPool3p4_pool4_part_0078
    gPool3p4_pool4_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0081 : BasePool := (.leaf ⟨((4753, 3746, -4250), (-2446,
    -3647, -5950), (-5110, 5230, -1105)), 3, 4, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0082 : BasePool := (.leaf ⟨((-4975, -2750, 4730), (-5038,
    -191, -5410), (2134, -6862, -1745)), 3, 4, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0083 : BasePool := (.node gPool3p4_pool4_part_0081
    gPool3p4_pool4_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0084 : BasePool := (.node gPool3p4_pool4_part_0080
    gPool3p4_pool4_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0085 : BasePool := (.leaf ⟨((-4031, 5858, -2030), (2030,
    3535,
    6170), (5858, 2806, -3535)), 3, 4,
    5, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0086 : BasePool := (.leaf ⟨((-5903, -3046, 3250), (4454,
    -4097, 4250), (50, 5350, 5105)), 3, 4, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0087 : BasePool := (.node gPool3p4_pool4_part_0085
    gPool3p4_pool4_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0088 : BasePool := (.leaf ⟨((4751, 2182, -5230), (3670,
    -6385,
    670), (-4318, -3026, -5185)), 3, 4, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0089 : BasePool := (.leaf ⟨((6305, -3590, 1430), (-3862,
    -5759, 2570), (-134, -2938, -6785)), 3, 4, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0090 : BasePool := (.node gPool3p4_pool4_part_0088
    gPool3p4_pool4_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0091 : BasePool := (.node gPool3p4_pool4_part_0087
    gPool3p4_pool4_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0092 : BasePool := (.node gPool3p4_pool4_part_0084
    gPool3p4_pool4_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0093 : BasePool := (.node gPool3p4_pool4_part_0077
    gPool3p4_pool4_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0094 : BasePool := (.leaf ⟨((-4369, 5542, 2210), (-3190,
    145,
    -6670), (-5042, -4894,
    2305)), 3, 4, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0095 : BasePool := (.leaf ⟨((6673, -2014, 2470), (-2014,
    1777,
    6890), (-2470, -6890,
    1055)), 3, 4, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0096 : BasePool := (.node gPool3p4_pool4_part_0094
    gPool3p4_pool4_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0097 : BasePool := (.leaf ⟨((1729, -22, -7190), (-5590,
    -4655,
    -1330), (-4522,
    5746, -1105)), 3, 4, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0098 : BasePool := (.leaf ⟨((1055, -7190, 1370), (-4682,
    401,
    5710), (-5626, -1682,
    -4495)), 3, 4, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0099 : BasePool := (.node gPool3p4_pool4_part_0097
    gPool3p4_pool4_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0100 : BasePool := (.node gPool3p4_pool4_part_0096
    gPool3p4_pool4_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0101 : BasePool := (.leaf ⟨((6385, 1370, -3470), (3722,
    -1871,
    6110),
    (254, -7022, -2305)), 3, 4, 11, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0102 : BasePool := (.leaf ⟨((-7217, -94, -1610), (-1406,
    3983,
    6070), (790,
    6230, -3905)), 3, 4, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0103 : BasePool := (.node gPool3p4_pool4_part_0101
    gPool3p4_pool4_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0104 : BasePool := (.leaf ⟨((-2639, -1798, 6670), (-4550,
    5825, -230),
    (-5198, -4186, -3185)), 3, 4, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0105 : BasePool := (.leaf ⟨((6671, 622, -3130), (-290,
    -7105,
    -2030),
    (-3178, 1954, -6385)), 3, 4, 14, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0106 : BasePool := (.node gPool3p4_pool4_part_0104
    gPool3p4_pool4_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0107 : BasePool := (.node gPool3p4_pool4_part_0103
    gPool3p4_pool4_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0108 : BasePool := (.node gPool3p4_pool4_part_0100
    gPool3p4_pool4_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0109 : BasePool := (.leaf ⟨((1711, -3598, -6230),
    (-2030, -6385, 3130), (-6902, 986, -2465)), 3, 4, 14, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0110 : BasePool := (.leaf ⟨((-1457, 7226, -590), (-26,
    -607, -7370), (-7250, -1450, 145)), 3, 4, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0111 : BasePool := (.node gPool3p4_pool4_part_0109
    gPool3p4_pool4_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0112 : BasePool := (.leaf ⟨((3185, -230, -6670),
    (3818, -5999, 2030), (-5474, -4318, -2465)), 3, 4, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0113 : BasePool := (.leaf ⟨((5809, 4538, -590),
    (-4310, 5105, -3170), (-1538, 2834, 6655)), 3, 4, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0114 : BasePool := (.node gPool3p4_pool4_part_0112
    gPool3p4_pool4_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0115 : BasePool := (.node gPool3p4_pool4_part_0111
    gPool3p4_pool4_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0116 : BasePool := (.leaf ⟨((3857,
    -5726, -2650), (3074, -1007, 6650), (-5510, -4570, 1855)), 3, 4, 16, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0117 : BasePool := (.leaf ⟨((-5423,
    -3886, 3190), (2686, 1727, 6670), (-4250, 6050, 145)), 3, 4, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0118 : BasePool := (.node gPool3p4_pool4_part_0116
    gPool3p4_pool4_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0119 : BasePool := (.leaf ⟨((-4063,
    6034, -1330), (1666, -463, -7190), (-5950, -4250, -1105)), 3, 4, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0120 : BasePool := (.leaf ⟨((5665,
    -3502, 3214), (-1870, -6239, -3502), (4370, 1870, -5665)), 3, 5, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0121 : BasePool := (.node gPool3p4_pool4_part_0119
    gPool3p4_pool4_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0122 : BasePool := (.node gPool3p4_pool4_part_0118
    gPool3p4_pool4_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0123 : BasePool := (.node gPool3p4_pool4_part_0115
    gPool3p4_pool4_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0124 : BasePool := (.node gPool3p4_pool4_part_0108
    gPool3p4_pool4_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0125 : BasePool := (.node gPool3p4_pool4_part_0093
    gPool3p4_pool4_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0126 : BasePool := (.node gPool3p4_pool4_part_0062
    gPool3p4_pool4_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0127 : BasePool := (.leaf ⟨((-5615, 4454, 1822), (-2630,
    -5185, 4570), (4030, 2822,
    5521)), 3, 5, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0128 : BasePool := (.leaf ⟨((-4145, -1450, 5950), (4390,
    -5713, 1666), (4270, 4466, 4063)),
    3, 5, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0129 : BasePool := (.node gPool3p4_pool4_part_0127
    gPool3p4_pool4_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0130 : BasePool := (.leaf ⟨((-5375, 1358, 4894), (2750,
    6769,
    1142), (-4270, 2650, -5425)),
    3, 5, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0131 : BasePool := (.leaf ⟨((1055, -6890, -2470), (6890,
    1777,
    -2014), (2470, -2014, 6673)), 3, 5,
    5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0132 : BasePool := (.node gPool3p4_pool4_part_0130
    gPool3p4_pool4_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0133 : BasePool := (.node gPool3p4_pool4_part_0129
    gPool3p4_pool4_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0134 : BasePool := (.leaf ⟨((-5345, -3010, -4130), (-4690,
    5263, 2234), (2030, 4234,
    -5713)), 3, 5, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0135 : BasePool := (.leaf ⟨((4145, -6050, 950), (-5630,
    -3313,
    3466), (-2410, -2666,
    -6463)), 3, 5, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0136 : BasePool := (.node gPool3p4_pool4_part_0134
    gPool3p4_pool4_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0137 : BasePool := (.leaf ⟨((6145, -1150, -3950), (-1150,
    6337, -3634), (3950,
    3634, 5087)), 3, 5, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0138 : BasePool := (.leaf ⟨((4255, -4786, -3698), (-4030,
    -5615, 2630), (-4510, 502,
    -5839)), 3, 5, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0139 : BasePool := (.node gPool3p4_pool4_part_0137
    gPool3p4_pool4_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0140 : BasePool := (.node gPool3p4_pool4_part_0136
    gPool3p4_pool4_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0141 : BasePool := (.node gPool3p4_pool4_part_0133
    gPool3p4_pool4_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0142 : BasePool := (.leaf ⟨((1855, -4570, -5510), (6650,
    -1007,
    3074), (-2650, -5726, 3857)), 3, 5, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0143 : BasePool := (.leaf ⟨((-6545, -238, -3434), (-3410,
    -559,
    6538), (-470, 7370, 385)), 3, 5, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0144 : BasePool := (.node gPool3p4_pool4_part_0142
    gPool3p4_pool4_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0145 : BasePool := (.leaf ⟨((7265, 502, 1286), (170, 6511,
    -3502), (-1370, 3470, 6385)), 3, 5, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0146 : BasePool := (.leaf ⟨((1745, -5990, -3970), (-4730,
    -4033,
    4006), (-5410, 1594, -4783)), 3, 5, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0147 : BasePool := (.node gPool3p4_pool4_part_0145
    gPool3p4_pool4_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0148 : BasePool := (.node gPool3p4_pool4_part_0144
    gPool3p4_pool4_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0149 : BasePool := (.leaf ⟨((-145, 6910, 2630),
    (7250, -383, 1406), (1450, 2606, -6767)), 3, 5, 11, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0150 : BasePool := (.leaf ⟨((4705, -5434, 1738), (4730,
    4975, 2750), (-3190, -638, 6641)), 3, 5, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0151 : BasePool := (.node gPool3p4_pool4_part_0149
    gPool3p4_pool4_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0152 : BasePool := (.leaf ⟨((2305, -4894, -5042), (6670,
    -145, 3190), (-2210, -5542, 4369)), 3, 5, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0153 : BasePool := (.leaf ⟨((7055, 1666, -1462), (1870,
    -1855,
    6910), (1190, -6962, -2191)), 3, 5, 17, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0154 : BasePool := (.node gPool3p4_pool4_part_0152
    gPool3p4_pool4_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0155 : BasePool := (.node gPool3p4_pool4_part_0151
    gPool3p4_pool4_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0156 : BasePool := (.node gPool3p4_pool4_part_0148
    gPool3p4_pool4_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0157 : BasePool := (.node gPool3p4_pool4_part_0141
    gPool3p4_pool4_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0158 : BasePool := (.leaf ⟨((2465,
    -6902, 986), (-3130, -161, 6698), (-6230, -2650, -2975)), 3, 6, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0159 : BasePool := (.leaf ⟨((4705, -286,
    5698), (-1870, -7055, 1190), (5390, -2198, -4561)), 3, 6, 5, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0160 : BasePool := (.node gPool3p4_pool4_part_0158
    gPool3p4_pool4_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0161 : BasePool := (.leaf ⟨((-6385,
    -2294, 2942), (3670, -2815, 5770), (-670, 6442, 3569)), 3, 6, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0162 : BasePool := (.leaf ⟨((4415, 1882,
    -5626), (-5930, 1601, -4118), (170, 6970, 2465)), 3, 6, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0163 : BasePool := (.node gPool3p4_pool4_part_0161
    gPool3p4_pool4_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0164 : BasePool := (.node gPool3p4_pool4_part_0160
    gPool3p4_pool4_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0165 : BasePool := (.leaf ⟨((-6895, -350, -2650), (-1310,
    6833, 2506), (2330, 2806, -6433)), 3, 6, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0166 : BasePool := (.leaf ⟨((5345, 3934, -3262), (-4130,
    545,
    -6110), (-3010, 6238, 2591)), 3, 6, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0167 : BasePool := (.node gPool3p4_pool4_part_0165
    gPool3p4_pool4_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0168 : BasePool := (.leaf ⟨((-7265, -958, 994), (-370,
    6481,
    3542), (-1330, 3430, -6415)), 3, 6, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0169 : BasePool := (.leaf ⟨((6335, 3802, 314), (-1670,
    3311,
    -6398), (-3430, 5410, 3695)), 3, 6, 11, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0170 : BasePool := (.node gPool3p4_pool4_part_0168
    gPool3p4_pool4_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0171 : BasePool := (.node gPool3p4_pool4_part_0167
    gPool3p4_pool4_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0172 : BasePool := (.node gPool3p4_pool4_part_0164
    gPool3p4_pool4_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0173 : BasePool := (.leaf ⟨((-3905, -3106, 5458), (4930,
    2465,
    4930), (-3890, 6242, 769)), 3, 6,
    12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0174 : BasePool := (.leaf ⟨((5185, 4454, -2822), (-2630,
    5615,
    4030), (4570, -1822, 5521)), 3, 6, 12,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0175 : BasePool := (.node gPool3p4_pool4_part_0173
    gPool3p4_pool4_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0176 : BasePool := (.leaf ⟨((5185, -3298, 4114), (-670,
    5311,
    5102), (-5230, -3950, 3425)), 3, 6,
    14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0177 : BasePool := (.leaf ⟨((-7135, -1178, -1546), (-230,
    -5329, 5122), (-1930, 4990, 5105)), 3, 6, 14,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0178 : BasePool := (.node gPool3p4_pool4_part_0176
    gPool3p4_pool4_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0179 : BasePool := (.node gPool3p4_pool4_part_0175
    gPool3p4_pool4_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0180 : BasePool := (.leaf ⟨((2095, -6670, 2410), (5570,
    3103,
    3746), (-4390, 754, 5903)), 3,
    6, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0181 : BasePool := (.leaf ⟨((2975, -6758, -406), (4250,
    1519,
    5858), (-5270, -2590, 4495)), 3, 6, 17,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0182 : BasePool := (.node gPool3p4_pool4_part_0180
    gPool3p4_pool4_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0183 : BasePool := (.leaf ⟨((-2975, -1618, 6574), (-5950,
    -2801, -3382), (3230, -6650, -175)), 3, 6,
    17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0184 : BasePool := (.leaf ⟨((-2975, -2974, 6082), (-3230,
    -5215, -4130), (5950, -4318, 799)), 3, 6, 17,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0185 : BasePool := (.node gPool3p4_pool4_part_0183
    gPool3p4_pool4_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0186 : BasePool := (.node gPool3p4_pool4_part_0182
    gPool3p4_pool4_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0187 : BasePool := (.node gPool3p4_pool4_part_0179
    gPool3p4_pool4_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0188 : BasePool := (.node gPool3p4_pool4_part_0172
    gPool3p4_pool4_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0189 : BasePool := (.node gPool3p4_pool4_part_0157
    gPool3p4_pool4_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0190 : BasePool := (.leaf ⟨((1615, -1258, -7106), (5270,
    -4769,
    2042), (-4930, -5510, -145)), 3, 6, 17, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0191 : BasePool := (.leaf ⟨((6545, 682, 3374), (2890, 2849,
    -6182),
    (-1870, 6790, 2255)), 3, 6, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0192 : BasePool := (.node gPool3p4_pool4_part_0190
    gPool3p4_pool4_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0193 : BasePool := (.leaf ⟨((625, 5150, 5270), (-1682,
    5249,
    -4930),
    (-7174, -782, 1615)), 4, 1, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0194 : BasePool := (.leaf ⟨((6127, -4114, 470), (-3886,
    -5423,
    3190), (-1430,
    -2890, -6655)), 4, 1, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0195 : BasePool := (.node gPool3p4_pool4_part_0193
    gPool3p4_pool4_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0196 : BasePool := (.node gPool3p4_pool4_part_0192
    gPool3p4_pool4_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0197 : BasePool := (.leaf ⟨((-1025, -5950, -4270), (-6818,
    -799,
    2750), (-2674, 4318, -5375)), 4, 1, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0198 : BasePool := (.leaf ⟨((2191, -1462, -6910), (1190,
    -7055, 1870),
    (-6962, -1666, -1855)), 4, 1, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0199 : BasePool := (.node gPool3p4_pool4_part_0197
    gPool3p4_pool4_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0200 : BasePool := (.leaf ⟨((5137, 4466, -2890), (4066,
    -5887,
    -1870), (-3430, -290, -6545)), 4, 1, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0201 : BasePool := (.leaf ⟨((145, -3190, -6670), (5542,
    -4369,
    2210),
    (-4894, -5042, 2305)), 4, 1, 6, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0202 : BasePool := (.node gPool3p4_pool4_part_0200
    gPool3p4_pool4_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0203 : BasePool := (.node gPool3p4_pool4_part_0199
    gPool3p4_pool4_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0204 : BasePool := (.node gPool3p4_pool4_part_0196
    gPool3p4_pool4_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0205 : BasePool := (.leaf ⟨((-5249, -5182, 530),
    (-4930, 5185, 1870), (-1682, 974, -7135)), 4, 1, 8, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0206 : BasePool := (.leaf ⟨((-2255, 4310, 5570), (-982,
    5599, -4730), (-6974, -2182, -1135)), 4, 1, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0207 : BasePool := (.node gPool3p4_pool4_part_0205
    gPool3p4_pool4_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0208 : BasePool := (.leaf ⟨((1183, -7006, -2050),
    (7294, 1217, 50), (290, -2030, 7105)), 4, 1, 10, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0209 : BasePool := (.leaf ⟨((5249, -4118, 3190), (-2410,
    2095, 6670), (-4618, -5774, 145)), 4, 1, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0210 : BasePool := (.node gPool3p4_pool4_part_0208
    gPool3p4_pool4_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0211 : BasePool := (.node gPool3p4_pool4_part_0207
    gPool3p4_pool4_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0212 : BasePool := (.leaf ⟨((5375, -1850,
    -4730), (4762, -559, 5630), (-1766, -7138, 785)), 4, 1, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0213 : BasePool := (.leaf ⟨((-3695, 1490, 6230),
    (-1778, 6671, -2650), (-6154, -2822, -2975)), 4, 1, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0214 : BasePool := (.node gPool3p4_pool4_part_0212
    gPool3p4_pool4_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0215 : BasePool := (.leaf ⟨((4465, 5570,
    -1930), (5518, -4801, -1090), (-2074, -782, -7055)), 4, 1, 11, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0216 : BasePool := (.leaf ⟨((-4655, 4610,
    -3430), (4418, 49, -5930), (-3674, -5782, -2785)), 4, 1, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0217 : BasePool := (.node gPool3p4_pool4_part_0215
    gPool3p4_pool4_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0218 : BasePool := (.node gPool3p4_pool4_part_0214
    gPool3p4_pool4_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0219 : BasePool := (.node gPool3p4_pool4_part_0211
    gPool3p4_pool4_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0220 : BasePool := (.node gPool3p4_pool4_part_0204
    gPool3p4_pool4_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0221 : BasePool := (.leaf ⟨((-5137, 2434, -4730), (5234,
    3487,
    -3890), (950, -6050, -4145)), 4, 1, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0222 : BasePool := (.leaf ⟨((-5887, -4466, -290), (-2066,
    3137, -6370), (3970, -4990, -3745)), 4, 1, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0223 : BasePool := (.node gPool3p4_pool4_part_0221
    gPool3p4_pool4_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0224 : BasePool := (.leaf ⟨((-7199, 518, 1610), (1610,
    4255,
    5830), (-518, 6026, -4255)), 4, 1, 14, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0225 : BasePool := (.leaf ⟨((5263, 2234, -4690), (4234,
    -5713,
    2030), (-3010, -4130, -5345)), 4, 1, 14, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0226 : BasePool := (.node gPool3p4_pool4_part_0224
    gPool3p4_pool4_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0227 : BasePool := (.node gPool3p4_pool4_part_0223
    gPool3p4_pool4_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0228 : BasePool := (.leaf ⟨((1393, 1574, -7090), (5974,
    3857,
    2030), (4130, -6110, -545)), 4, 1,
    15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0229 : BasePool := (.leaf ⟨((-5665, -470, -4730), (4618,
    1199,
    -5650), (1126, -7282, -625)), 4, 1, 15,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0230 : BasePool := (.node gPool3p4_pool4_part_0228
    gPool3p4_pool4_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0231 : BasePool := (.leaf ⟨((-1441, 6862, 2350), (2350,
    -1825,
    6770), (6862, 2066, -1825)), 4, 1,
    15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0232 : BasePool := (.leaf ⟨((-4097, -2746, 5510), (4454,
    3247,
    4930), (-4250, 6050, -145)), 4, 1, 17,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0233 : BasePool := (.node gPool3p4_pool4_part_0231
    gPool3p4_pool4_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0234 : BasePool := (.node gPool3p4_pool4_part_0230
    gPool3p4_pool4_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0235 : BasePool := (.node gPool3p4_pool4_part_0227
    gPool3p4_pool4_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0236 : BasePool := (.leaf ⟨((3247, -2254, -6250), (4046,
    -4847, 3850), (-5270, -5110,
    -895)), 4, 1, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0237 : BasePool := (.leaf ⟨((4369, -5458, -2410), (-2210,
    -4255, 5630), (-5542, -2606,
    -4145)), 4, 1, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0238 : BasePool := (.node gPool3p4_pool4_part_0236
    gPool3p4_pool4_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0239 : BasePool := (.leaf ⟨((-4097, 4250, 4454), (-5510,
    -145,
    -4930), (-2746,
    -6050, 3247)), 4, 2, 1, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0240 : BasePool := (.leaf ⟨((-4223, 5990, 986), (-4090,
    -3695,
    4930), (4486, 2270,
    5423)), 4, 2, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0241 : BasePool := (.node gPool3p4_pool4_part_0239
    gPool3p4_pool4_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0242 : BasePool := (.node gPool3p4_pool4_part_0238
    gPool3p4_pool4_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0243 : BasePool := (.leaf ⟨((5345, -4970, -1190), (4886,
    4465,
    3298),
    (-1498, -3170, 6511)), 4, 2, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0244 : BasePool := (.leaf ⟨((6607, 1370, 3026), (-3190,
    4495,
    4930), (-926,
    -5710, 4607)), 4, 2, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0245 : BasePool := (.node gPool3p4_pool4_part_0243
    gPool3p4_pool4_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0246 : BasePool := (.leaf ⟨((-3103, -3470, 5746), (-6670,
    2305, -2210),
    (-754, -6110, -4097)), 4, 2, 4, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0247 : BasePool := (.leaf ⟨((-6671, 290, -3178), (-622,
    7105,
    1954), (3130,
    2030, -6385)), 4, 2, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0248 : BasePool := (.node gPool3p4_pool4_part_0246
    gPool3p4_pool4_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0249 : BasePool := (.node gPool3p4_pool4_part_0245
    gPool3p4_pool4_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0250 : BasePool := (.node gPool3p4_pool4_part_0242
    gPool3p4_pool4_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0251 : BasePool := (.node gPool3p4_pool4_part_0235
    gPool3p4_pool4_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0252 : BasePool := (.node gPool3p4_pool4_part_0220
    gPool3p4_pool4_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0253 : BasePool := (.node gPool3p4_pool4_part_0189
    gPool3p4_pool4_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0254 : BasePool := (.node gPool3p4_pool4_part_0126
    gPool3p4_pool4_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0255 : BasePool := (.leaf ⟨((3905, -6230, 790), (154, 1025,
    7322), (-6278, -3850, 671)), 4, 2, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0256 : BasePool := (.leaf ⟨((-5759,
    2570, -3862), (-2938, -6785, -134), (-3590, 1430, 6305)), 4, 2, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0257 : BasePool := (.node gPool3p4_pool4_part_0255
    gPool3p4_pool4_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0258 : BasePool := (.leaf ⟨((4433, -3590, -4706), (1210,
    6305,
    -3670), (5794, 1430, 4367)), 4, 2, 7, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0259 : BasePool := (.leaf ⟨((-545, 2630, 6890), (-7366,
    145,
    -638), (-362, -6910, 2609)), 4, 2, 7, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0260 : BasePool := (.node gPool3p4_pool4_part_0258
    gPool3p4_pool4_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0261 : BasePool := (.node gPool3p4_pool4_part_0257
    gPool3p4_pool4_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0262 : BasePool := (.leaf ⟨((-559, -1850, 7138), (-4762,
    -5375, -1766), (5630, -4730, -785)), 4, 2, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0263 : BasePool := (.leaf ⟨((799, 7310, 782), (-3218, 1055,
    -6574), (-6610, 370, 3295)), 4, 2, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0264 : BasePool := (.node gPool3p4_pool4_part_0262
    gPool3p4_pool4_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0265 : BasePool := (.leaf ⟨((-7247, -1450, 254), (-230,
    -145,
    -7390), (1454, -7250, 97)), 4, 2, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0266 : BasePool := (.leaf ⟨((6463, 3590, -166), (-3130,
    5455,
    -3890), (-1766, 3470, 6287)), 4, 2, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0267 : BasePool := (.node gPool3p4_pool4_part_0265
    gPool3p4_pool4_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0268 : BasePool := (.node gPool3p4_pool4_part_0264
    gPool3p4_pool4_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0269 : BasePool := (.node gPool3p4_pool4_part_0261
    gPool3p4_pool4_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0270 : BasePool := (.leaf ⟨((-1441, 2350, 6862), (6862,
    -1825,
    2066), (2350, 6770, -1825)), 4, 2,
    12, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0271 : BasePool := (.leaf ⟨((-4319, 1310, 5858), (2642,
    6895,
    406), (-5390, 2330, -4495)), 4, 2, 14,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0272 : BasePool := (.node gPool3p4_pool4_part_0270
    gPool3p4_pool4_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0273 : BasePool := (.leaf ⟨((-4097, 4250, 4454), (5350,
    5105,
    50), (-3046, 3250, -5903)), 4, 2, 14,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0274 : BasePool := (.leaf ⟨((2735, -5930, -3470), (6854,
    2095,
    1822), (-478, -3890, 6271)), 4, 2, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0275 : BasePool := (.node gPool3p4_pool4_part_0273
    gPool3p4_pool4_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0276 : BasePool := (.node gPool3p4_pool4_part_0272
    gPool3p4_pool4_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0277 : BasePool := (.leaf ⟨((2353, 950, -6946), (6970,
    -1105,
    2210), (-754, -7250, -1247)), 4, 2,
    15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0278 : BasePool := (.leaf ⟨((6239, 1870, 3502), (398,
    -6785,
    2914), (3950, -2270, -5825)), 4, 2, 15,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0279 : BasePool := (.node gPool3p4_pool4_part_0277
    gPool3p4_pool4_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0280 : BasePool := (.leaf ⟨((7183, 1610, -706), (1450,
    -7105,
    -1450), (-994, 1270, -7217)), 4, 2,
    16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0281 : BasePool := (.leaf ⟨((1871, -1370, -7022), (-3722,
    -6385, 254), (-6110, 3470, -2305)), 4, 2, 16,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0282 : BasePool := (.node gPool3p4_pool4_part_0280
    gPool3p4_pool4_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0283 : BasePool := (.node gPool3p4_pool4_part_0279
    gPool3p4_pool4_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0284 : BasePool := (.node gPool3p4_pool4_part_0276
    gPool3p4_pool4_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0285 : BasePool := (.node gPool3p4_pool4_part_0269
    gPool3p4_pool4_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0286 : BasePool := (.leaf ⟨((-5887, -290, -4466), (1870,
    6545,
    -2890), (4066,
    -3430, -5137)), 4, 2, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0287 : BasePool := (.leaf ⟨((-5185, 5230, 670), (-4114,
    -3425,
    -5102), (-3298,
    -3950, 5311)), 4, 2, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0288 : BasePool := (.node gPool3p4_pool4_part_0286
    gPool3p4_pool4_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0289 : BasePool := (.leaf ⟨((-2737, 5830, 3634), (-1190,
    -4255, 5930),
    (6766, 1610, 2513)), 4, 2, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0290 : BasePool := (.leaf ⟨((-6239, 3950, 398), (-3502,
    -5825,
    2914), (1870,
    2270, 6785)), 4, 2, 18, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0291 : BasePool := (.node gPool3p4_pool4_part_0289
    gPool3p4_pool4_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0292 : BasePool := (.node gPool3p4_pool4_part_0288
    gPool3p4_pool4_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0293 : BasePool := (.leaf ⟨((3409, -70, -6562), (3338,
    6385,
    1666),
    (5650, -3730, 2975)), 4, 3, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0294 : BasePool := (.leaf ⟨((5857, 890, -4426), (-4010,
    -2305,
    -5770),
    (-2074, 6970, -1343)), 4, 3, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0295 : BasePool := (.node gPool3p4_pool4_part_0293
    gPool3p4_pool4_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0296 : BasePool := (.leaf ⟨((6769, -2650, 1358), (-1142,
    -5425,
    -4894), (2750, 4270, -5375)), 4, 3, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0297 : BasePool := (.leaf ⟨((-4913, 5270, -1666), (3430,
    4655,
    4610),
    (4334, 2290, -5537)), 4, 3, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0298 : BasePool := (.node gPool3p4_pool4_part_0296
    gPool3p4_pool4_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0299 : BasePool := (.node gPool3p4_pool4_part_0295
    gPool3p4_pool4_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0300 : BasePool := (.node gPool3p4_pool4_part_0292
    gPool3p4_pool4_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0301 : BasePool := (.leaf ⟨((3409, -5650, 3338),
    (6562, 2975, -1666), (-70, 3730, 6385)), 4, 3, 7, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0302 : BasePool := (.leaf ⟨((4831, -5410, 1442), (3058,
    4145, 5306), (-4690, -2870, 4945)), 4, 3, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0303 : BasePool := (.node gPool3p4_pool4_part_0301
    gPool3p4_pool4_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0304 : BasePool := (.leaf ⟨((3841, 1010, -6238),
    (-3662, 6305, -1234), (5150, 3730, 3775)), 4, 3, 10, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0305 : BasePool := (.leaf ⟨((4591, -3730, -4438),
    (2738, 6385, -2534), (5110, -70, 5345)), 4, 3, 10, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0306 : BasePool := (.node gPool3p4_pool4_part_0304
    gPool3p4_pool4_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0307 : BasePool := (.node gPool3p4_pool4_part_0303
    gPool3p4_pool4_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0308 : BasePool := (.leaf ⟨((6641, 3190,
    -638), (-1738, 4705, 5434), (2750, -4730, 4975)), 4, 3, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0309 : BasePool := (.leaf ⟨((5329, -4990, 1178),
    (5122, 5105, -1546), (230, 1930, 7135)), 4, 3, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0310 : BasePool := (.node gPool3p4_pool4_part_0308
    gPool3p4_pool4_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0311 : BasePool := (.leaf ⟨((-2239, 6550, 2602),
    (-502, 2575, -6914), (-7030, -2270, -335)), 4, 3, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0312 : BasePool := (.leaf ⟨((-4367, -3670, 4706),
    (1430, -6305, -3590), (5794, -1210, 4433)), 4, 3, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0313 : BasePool := (.node gPool3p4_pool4_part_0311
    gPool3p4_pool4_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0314 : BasePool := (.node gPool3p4_pool4_part_0310
    gPool3p4_pool4_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0315 : BasePool := (.node gPool3p4_pool4_part_0307
    gPool3p4_pool4_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0316 : BasePool := (.node gPool3p4_pool4_part_0300
    gPool3p4_pool4_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0317 : BasePool := (.node gPool3p4_pool4_part_0285
    gPool3p4_pool4_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0318 : BasePool := (.leaf ⟨((-1343, 6890, -2326), (-6970,
    -545, 2410), (2074, 2630, 6593)), 4, 3, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0319 : BasePool := (.leaf ⟨((-7055, -1870, 1190), (-1666,
    1855, -6962), (1462, -6910, -2191)), 4, 3, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0320 : BasePool := (.node gPool3p4_pool4_part_0318
    gPool3p4_pool4_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0321 : BasePool := (.leaf ⟨((-2975, 6770, 50), (-6766,
    -2975,
    238), (238, 50, 7391)), 4, 3, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0322 : BasePool := (.leaf ⟨((-4321, -3422, 4930), (-5630,
    4415, -1870), (-2078, -4846, -5185)), 4, 4, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0323 : BasePool := (.node gPool3p4_pool4_part_0321
    gPool3p4_pool4_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0324 : BasePool := (.node gPool3p4_pool4_part_0320
    gPool3p4_pool4_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0325 : BasePool := (.leaf ⟨((5455, -4990, 170), (622, 929,
    7310), (-4954, -5378, 1105)), 4, 4, 1,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0326 : BasePool := (.leaf ⟨((3247, 4454, -4930), (-2746,
    -4097, -5510), (-6050, 4250, -145)), 4, 4, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0327 : BasePool := (.node gPool3p4_pool4_part_0325
    gPool3p4_pool4_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0328 : BasePool := (.leaf ⟨((-5455, 790, 4930), (4838,
    2641,
    4930), (-1234, 6862, -2465)), 4, 4, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0329 : BasePool := (.leaf ⟨((-6001, 4318, -170), (1310,
    2095,
    6970), (4118, 5626, -2465)), 4, 4, 4, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0330 : BasePool := (.node gPool3p4_pool4_part_0328
    gPool3p4_pool4_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0331 : BasePool := (.node gPool3p4_pool4_part_0327
    gPool3p4_pool4_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0332 : BasePool := (.node gPool3p4_pool4_part_0324
    gPool3p4_pool4_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0333 : BasePool := (.leaf ⟨((3857, -6026, 1870), (-5974,
    -4193, -1190), (2030, -890,
    -7055)), 4, 4, 4, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0334 : BasePool := (.leaf ⟨((2239, -502, -7030), (6550,
    -2575,
    2270), (-2602, -6914,
    -335)), 4, 4, 5, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0335 : BasePool := (.node gPool3p4_pool4_part_0333
    gPool3p4_pool4_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0336 : BasePool := (.leaf ⟨((-7135, 1930, -230), (698,
    3361,
    6550), (1814, 6298,
    -3425)), 4, 4, 6, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0337 : BasePool := (.leaf ⟨((-6593, -2926, -1630), (3074,
    -3857, -5510), (1330, -5590,
    4655)), 4, 4, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0338 : BasePool := (.node gPool3p4_pool4_part_0336
    gPool3p4_pool4_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0339 : BasePool := (.node gPool3p4_pool4_part_0335
    gPool3p4_pool4_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0340 : BasePool := (.leaf ⟨((5857, -4426, 890), (2074,
    1343,
    -6970), (4010,
    5770, 2305)), 4, 4, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0341 : BasePool := (.leaf ⟨((2209, 3038, -6370), (6370,
    2015,
    3170), (3038, -6434,
    -2015)), 4, 4, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0342 : BasePool := (.node gPool3p4_pool4_part_0340
    gPool3p4_pool4_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0343 : BasePool := (.leaf ⟨((-5263, 4234, 3010), (2234,
    5713,
    -4130), (-4690,
    -2030, -5345)), 4, 4, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0344 : BasePool := (.leaf ⟨((2737, -6766, 1190), (3634,
    2513,
    5930), (-5830, -1610,
    4255)), 4, 4, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0345 : BasePool := (.node gPool3p4_pool4_part_0343
    gPool3p4_pool4_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0346 : BasePool := (.node gPool3p4_pool4_part_0342
    gPool3p4_pool4_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0347 : BasePool := (.node gPool3p4_pool4_part_0339
    gPool3p4_pool4_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0348 : BasePool := (.node gPool3p4_pool4_part_0332
    gPool3p4_pool4_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0349 : BasePool := (.leaf ⟨((1247, -5546, -4730), (6554,
    -1247, 3190), (-3190, -4730, 4705)), 4, 4, 8, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0350 : BasePool := (.leaf ⟨((1615, -1870, -6970), (6862,
    2609,
    890), (2234, -6662, 2305)), 4, 4, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0351 : BasePool := (.node gPool3p4_pool4_part_0349
    gPool3p4_pool4_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0352 : BasePool := (.leaf ⟨((4031, 2842, -5510), (2570,
    5215,
    4570), (5642, -4406, 1855)), 4, 4, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0353 : BasePool := (.leaf ⟨((4495, -5710, 1370), (1682,
    -401,
    -7190),
    (5626, 4682, 1055)), 4, 4, 10, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0354 : BasePool := (.node gPool3p4_pool4_part_0352
    gPool3p4_pool4_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0355 : BasePool := (.node gPool3p4_pool4_part_0351
    gPool3p4_pool4_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0356 : BasePool := (.leaf ⟨((4031, 2842, -5510), (-5510,
    4655, -1630), (2842, 4994, 4655)), 4, 4, 10, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0357 : BasePool := (.leaf ⟨((6385, 1370, 3470), (3722,
    -1871,
    -6110), (-254, 7022, -2305)), 4, 4, 12, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0358 : BasePool := (.node gPool3p4_pool4_part_0356
    gPool3p4_pool4_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0359 : BasePool := (.leaf ⟨((-673, -4886, -5510), (-6986,
    -1327, 2030), (-2330, 5390, -4495)), 4, 4, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0360 : BasePool := (.leaf ⟨((-1519, 5242, 4990), (-1670,
    -5215, 4970), (7042, -106, 2255)), 4, 4, 14, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0361 : BasePool := (.node gPool3p4_pool4_part_0359
    gPool3p4_pool4_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0362 : BasePool := (.node gPool3p4_pool4_part_0358
    gPool3p4_pool4_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0363 : BasePool := (.node gPool3p4_pool4_part_0355
    gPool3p4_pool4_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0364 : BasePool := (.leaf ⟨((-3745,
    -290, 6370), (-5902, -2639, -3590), (2414, -6902, 1105)), 4, 4, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0365 : BasePool := (.leaf ⟨((-2975, 6650,
    -1270), (2822, 2479, 6370), (6154, 2078, -3535)), 4, 4, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0366 : BasePool := (.node gPool3p4_pool4_part_0364
    gPool3p4_pool4_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0367 : BasePool := (.leaf ⟨((833, -4994,
    -5390), (-7106, 833, -1870), (1870, 5390, -4705)), 4, 4, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0368 : BasePool := (.leaf ⟨((-5185, -3470,
    3970), (4318, 401, 5990), (-3026, 6518, 1745)), 4, 4, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0369 : BasePool := (.node gPool3p4_pool4_part_0367
    gPool3p4_pool4_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0370 : BasePool := (.node gPool3p4_pool4_part_0366
    gPool3p4_pool4_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0371 : BasePool := (.leaf ⟨((-2095, -1310, 6970), (-6610,
    -2273, -2414), (2570, -6914, -527)), 4, 5, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0372 : BasePool := (.leaf ⟨((-6545, -3298, 986), (-3010,
    6511,
    1798), (-1670, 1190, -7105)), 4, 5, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0373 : BasePool := (.node gPool3p4_pool4_part_0371
    gPool3p4_pool4_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0374 : BasePool := (.leaf ⟨((2305, -6970, 890), (5770,
    1343,
    -4426), (4010, 2074, 5857)), 4, 5, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0375 : BasePool := (.leaf ⟨((-5345,
    1190, 4970), (5110, 1343, 5174), (-70, 7174, -1793)), 4, 5, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0376 : BasePool := (.node gPool3p4_pool4_part_0374
    gPool3p4_pool4_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0377 : BasePool := (.node gPool3p4_pool4_part_0373
    gPool3p4_pool4_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0378 : BasePool := (.node gPool3p4_pool4_part_0370
    gPool3p4_pool4_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0379 : BasePool := (.node gPool3p4_pool4_part_0363
    gPool3p4_pool4_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0380 : BasePool := (.node gPool3p4_pool4_part_0348
    gPool3p4_pool4_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0381 : BasePool := (.node gPool3p4_pool4_part_0317
    gPool3p4_pool4_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0382 : BasePool := (.leaf ⟨((-6815, -1666, -2338), (-2030,
    7055, 890), (2030, 1462, -6959)),
    4, 5, 3, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0383 : BasePool := (.leaf ⟨((5375, -362, -5066), (1850,
    7009,
    1462), (4730, -2330, 5185)), 4, 5, 4,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0384 : BasePool := (.node gPool3p4_pool4_part_0382
    gPool3p4_pool4_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0385 : BasePool := (.leaf ⟨((-4655, -1630, 5510), (-1330,
    -6593, -3074), (5590, -2926, 3857)), 4, 5,
    5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0386 : BasePool := (.leaf ⟨((6385, 2738, 2534), (-3730,
    4591,
    4438), (70, -5110, 5345)), 4, 5, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0387 : BasePool := (.node gPool3p4_pool4_part_0385
    gPool3p4_pool4_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0388 : BasePool := (.node gPool3p4_pool4_part_0384
    gPool3p4_pool4_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0389 : BasePool := (.leaf ⟨((5615, -314, -4802), (-2470,
    6145,
    -3290), (4130, 4102, 4561)), 4, 5,
    5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0390 : BasePool := (.leaf ⟨((3505, -5710, -3130), (530,
    3793,
    -6326), (6490, 2774, 2207)), 4, 5, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0391 : BasePool := (.node gPool3p4_pool4_part_0389
    gPool3p4_pool4_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0392 : BasePool := (.leaf ⟨((1855, -7150, 350), (6110,
    1393,
    -3926), (3730, 1274, 6257)), 4, 5, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0393 : BasePool := (.leaf ⟨((3905, -2354, -5822), (4370,
    -3905, 4510), (-4510, -5822, -671)), 4, 5, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0394 : BasePool := (.node gPool3p4_pool4_part_0392
    gPool3p4_pool4_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0395 : BasePool := (.node gPool3p4_pool4_part_0391
    gPool3p4_pool4_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0396 : BasePool := (.node gPool3p4_pool4_part_0388
    gPool3p4_pool4_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0397 : BasePool := (.leaf ⟨((4465, -5878, 446), (1930, 929,
    -7078), (5570, 4390, 2095)), 4,
    5, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0398 : BasePool := (.leaf ⟨((-7105, -2030, -290), (50,
    -1217,
    7294), (-2050, 7006, 1183)), 4, 5, 10,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0399 : BasePool := (.node gPool3p4_pool4_part_0397
    gPool3p4_pool4_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0400 : BasePool := (.leaf ⟨((-6545, 3230, 1190), (-2290,
    -2177, -6686), (-2570, -6286, 2927)), 4, 5,
    10, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0401 : BasePool := (.leaf ⟨((-4495, 5098, 2914), (-3190,
    961,
    -6602), (-4930, -5270, 1615)), 4, 5, 10,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0402 : BasePool := (.node gPool3p4_pool4_part_0400
    gPool3p4_pool4_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0403 : BasePool := (.node gPool3p4_pool4_part_0399
    gPool3p4_pool4_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0404 : BasePool := (.leaf ⟨((-4975, 5434, -638), (-4730,
    -4705, -3190), (-2750, -1738,
    6641)), 4, 5, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0405 : BasePool := (.leaf ⟨((-7135, -974, -1682), (1870,
    -5185, -4930), (-530, -5182,
    5249)), 4, 5, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0406 : BasePool := (.node gPool3p4_pool4_part_0404
    gPool3p4_pool4_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0407 : BasePool := (.leaf ⟨((3295, -4570, 4790), (5510,
    -1073,
    -4814), (3670, 5714,
    2927)), 4, 5, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0408 : BasePool := (.leaf ⟨((1825, -2182, -6826), (4250,
    6001,
    -782), (5770, -3730,
    2735)), 4, 5, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0409 : BasePool := (.node gPool3p4_pool4_part_0407
    gPool3p4_pool4_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0410 : BasePool := (.node gPool3p4_pool4_part_0406
    gPool3p4_pool4_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0411 : BasePool := (.node gPool3p4_pool4_part_0403
    gPool3p4_pool4_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0412 : BasePool := (.node gPool3p4_pool4_part_0396
    gPool3p4_pool4_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0413 : BasePool := (.leaf ⟨((-1025, 6986, 2198), (6230,
    -335, 3970), (3850, 2402, -5839)), 4, 5, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0414 : BasePool := (.leaf ⟨((6545, 3010, -1670), (1870,
    -97,
    7154), (2890, -6754, -847)), 4, 5, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0415 : BasePool := (.node gPool3p4_pool4_part_0413
    gPool3p4_pool4_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0416 : BasePool := (.leaf ⟨((-7055, -2158, 506), (-2210,
    6719, -2158), (170, -2210, -7055)), 4, 5, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0417 : BasePool := (.leaf ⟨((5455, -4990, 170), (4930,
    5423,
    986), (-790, -614, 7327)), 4, 6, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0418 : BasePool := (.node gPool3p4_pool4_part_0416
    gPool3p4_pool4_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0419 : BasePool := (.node gPool3p4_pool4_part_0415
    gPool3p4_pool4_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0420 : BasePool := (.leaf ⟨((-6545, 986, -3298), (3430,
    2465, -6070), (290, -6902, -2639)), 4, 6, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0421 : BasePool := (.leaf ⟨((-3745, -2414, 5902), (-6370,
    1105,
    -3590), (290, -6902, -2639)), 4, 6, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0422 : BasePool := (.node gPool3p4_pool4_part_0420
    gPool3p4_pool4_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0423 : BasePool := (.leaf ⟨((6385, -1666, 3338), (-3730,
    -2975, 5650), (70, -6562, -3409)), 4, 6, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0424 : BasePool := (.leaf ⟨((1855, -2338, -6766), (6110,
    4159,
    238), (3730, -5650, 2975)), 4, 6, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0425 : BasePool := (.node gPool3p4_pool4_part_0423
    gPool3p4_pool4_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0426 : BasePool := (.node gPool3p4_pool4_part_0422
    gPool3p4_pool4_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0427 : BasePool := (.node gPool3p4_pool4_part_0419
    gPool3p4_pool4_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0428 : BasePool := (.leaf ⟨((-1855, 7150,
    -350), (1870, 833, 7106), (6910, 1694, -2017)), 4, 6, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0429 : BasePool := (.leaf ⟨((4255, -4786, 3698),
    (-4030, -5615, -2630), (4510, -502, -5839)), 4, 6, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0430 : BasePool := (.node gPool3p4_pool4_part_0428
    gPool3p4_pool4_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0431 : BasePool := (.leaf ⟨((-4945, 5110,
    -2030), (5110, 3263, -4234), (-2030, -4234, -5713)), 4, 6, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0432 : BasePool := (.leaf ⟨((-5215, 1366,
    5062), (-1670, 6335, -3430), (-4970, -3562, -4159)), 4, 6, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0433 : BasePool := (.node gPool3p4_pool4_part_0431
    gPool3p4_pool4_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0434 : BasePool := (.node gPool3p4_pool4_part_0430
    gPool3p4_pool4_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0435 : BasePool := (.leaf ⟨((3695, -314, -6398), (3430,
    6335,
    1670), (5410, -3802, 3311)), 4, 6, 10, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0436 : BasePool := (.leaf ⟨((-5425, 4894, -1142), (-4270,
    -5375, -2750), (-2650, -1358, 6769)), 4, 6, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0437 : BasePool := (.node gPool3p4_pool4_part_0435
    gPool3p4_pool4_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0438 : BasePool := (.leaf ⟨((-7105, -50, 2050), (-2030,
    1217,
    -7006), (-290, -7294, -1183)), 4, 6, 11, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0439 : BasePool := (.leaf ⟨((-6305, -1210, -3670), (3590,
    -4433, -4706), (-1430, -5794, 4367)), 4, 6, 15,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0440 : BasePool := (.node gPool3p4_pool4_part_0438
    gPool3p4_pool4_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0441 : BasePool := (.node gPool3p4_pool4_part_0437
    gPool3p4_pool4_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0442 : BasePool := (.node gPool3p4_pool4_part_0434
    gPool3p4_pool4_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0443 : BasePool := (.node gPool3p4_pool4_part_0427
    gPool3p4_pool4_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0444 : BasePool := (.node gPool3p4_pool4_part_0412
    gPool3p4_pool4_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0445 : BasePool := (.leaf ⟨((-1855, 7126, 682), (5930,
    1135,
    4270),
    (4010, 1618, -5999)), 4, 6, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0446 : BasePool := (.leaf ⟨((-895, 3850, 6250), (6490,
    -2527,
    2486), (3430,
    5786, -3073)), 4, 6, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0447 : BasePool := (.node gPool3p4_pool4_part_0445
    gPool3p4_pool4_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0448 : BasePool := (.leaf ⟨((2575, -6778, 1454), (6550,
    1871,
    -2878),
    (2270, 2290, 6655)), 4, 6, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0449 : BasePool := (.leaf ⟨((-4895, -2050, 5150), (-5150,
    4223, -3214),
    (-2050, -5714, -4223)), 4, 6, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0450 : BasePool := (.node gPool3p4_pool4_part_0448
    gPool3p4_pool4_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0451 : BasePool := (.node gPool3p4_pool4_part_0447
    gPool3p4_pool4_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0452 : BasePool := (.leaf ⟨((-5185, 2386, 4702), (4930,
    -145, 5510), (1870, 6998, -1489)), 4, 6, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0453 : BasePool := (.leaf ⟨((7055, -890, -2030), (-1190,
    4193,
    -5974), (1870, 6026, 3857)), 4, 6, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0454 : BasePool := (.node gPool3p4_pool4_part_0452
    gPool3p4_pool4_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0455 : BasePool := (.leaf ⟨((2975, -2282, -6374), (4250,
    6049,
    -182), (5270, -3590, 3745)), 4, 6, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0456 : BasePool := (.leaf ⟨((4437, 0, 5916), (0, -7395, 0),
    (5916, 0,
    -4437)), 0, 2, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0457 : BasePool := (.node gPool3p4_pool4_part_0455
    gPool3p4_pool4_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0458 : BasePool := (.node gPool3p4_pool4_part_0454
    gPool3p4_pool4_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0459 : BasePool := (.node gPool3p4_pool4_part_0451
    gPool3p4_pool4_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0460 : BasePool := (.leaf ⟨((-7395, 0, 0), (0, 6525, 3480),
    (0,
    3480, -6525)), 0, 0, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0461 : BasePool := (.leaf ⟨((-5423, 986, -4930), (4930,
    2465,
    -4930), (986, -6902,
    -2465)), 4, 1, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0462 : BasePool := (.node gPool3p4_pool4_part_0460
    gPool3p4_pool4_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0463 : BasePool := (.leaf ⟨((-5423, 4930, -986), (-986,
    -2465,
    -6902), (-4930,
    -4930, 2465)), 1, 3, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0464 : BasePool := (.leaf ⟨((-5423, 986, 4930), (4930,
    2465,
    4930), (-986, 6902,
    -2465)), 3, 1, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0465 : BasePool := (.node gPool3p4_pool4_part_0463
    gPool3p4_pool4_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0466 : BasePool := (.node gPool3p4_pool4_part_0462
    gPool3p4_pool4_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0467 : BasePool := (.leaf ⟨((5355, -5100, 0), (-5100,
    -5355,
    0), (0, 0,
    -7395)), 0, 0, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0468 : BasePool := (.leaf ⟨((-2805, 3060, 6120), (3060,
    -5355,
    4080), (6120, 4080, 765)),
    0, 0, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0469 : BasePool := (.node gPool3p4_pool4_part_0467
    gPool3p4_pool4_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0470 : BasePool := (.leaf ⟨((-5355, -3060, 4080), (-3060,
    -2805, -6120), (4080, -6120,
    765)), 0, 0, 0, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0471 : BasePool := (.leaf ⟨((-5355, 4080, 3060), (4080,
    765,
    6120), (3060, 6120, -2805)), 0,
    0, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0472 : BasePool := (.node gPool3p4_pool4_part_0470
    gPool3p4_pool4_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0473 : BasePool := (.node gPool3p4_pool4_part_0469
    gPool3p4_pool4_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0474 : BasePool := (.node gPool3p4_pool4_part_0466
    gPool3p4_pool4_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0475 : BasePool := (.node gPool3p4_pool4_part_0459
    gPool3p4_pool4_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0476 : BasePool := (.leaf ⟨((3915, -5916, 2088), (5220,
    4437,
    2784),
    (-3480, 0, 6525)), 0, 6, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0477 : BasePool := (.leaf ⟨((-6525, 2784, 2088), (0, -4437,
    5916), (3480, 5220,
    3915)), 0, 6, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0478 : BasePool := (.node gPool3p4_pool4_part_0476
    gPool3p4_pool4_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0479 : BasePool := (.leaf ⟨((3915, 348, 6264), (-5220,
    -3915,
    3480), (3480, -6264,
    -1827)), 0, 5, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0480 : BasePool := (.leaf ⟨((435, 5220, 5220), (-7308,
    -435,
    1044), (1044, -5220, 5133)),
    0, 3, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0481 : BasePool := (.node gPool3p4_pool4_part_0479
    gPool3p4_pool4_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0482 : BasePool := (.node gPool3p4_pool4_part_0478
    gPool3p4_pool4_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0483 : BasePool := (.leaf ⟨((-5133, -5220, 1044), (-1044,
    -435, -7308), (5220,
    -5220, -435)), 0, 3, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0484 : BasePool := (.leaf ⟨((-4437, 5916, 0), (-5220,
    -3915,
    -3480), (-2784, -2088,
    6525)), 0, 4, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0485 : BasePool := (.node gPool3p4_pool4_part_0483
    gPool3p4_pool4_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0486 : BasePool := (.leaf ⟨((-4495, 5510, 2030), (-3190,
    -145,
    -6670), (-4930,
    -4930, 2465)), 1, 0, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0487 : BasePool := (.leaf ⟨((3915, -5916, -2088), (5220,
    4437,
    -2784), (3480, 0,
    6525)), 0, 5, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0488 : BasePool := (.node gPool3p4_pool4_part_0486
    gPool3p4_pool4_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0489 : BasePool := (.node gPool3p4_pool4_part_0485
    gPool3p4_pool4_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0490 : BasePool := (.node gPool3p4_pool4_part_0482
    gPool3p4_pool4_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0491 : BasePool := (.leaf ⟨((765, 4080, -6120), (2448,
    5661,
    4080),
    (6936, -2448, -765)), 0, 4, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0492 : BasePool := (.leaf ⟨((6545, -2890, -1870), (3230,
    6545,
    1190), (1190,
    -1870, 7055)), 1, 0, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0493 : BasePool := (.node gPool3p4_pool4_part_0491
    gPool3p4_pool4_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0494 : BasePool := (.leaf ⟨((2805, 6120, -3060), (-6120,
    3723,
    1836), (3060,
    1836, 6477)), 0, 6, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0495 : BasePool := (.leaf ⟨((7055, 1870, -1190), (-1190,
    6545,
    3230), (1870, -2890,
    6545)), 4, 0, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0496 : BasePool := (.node gPool3p4_pool4_part_0494
    gPool3p4_pool4_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0497 : BasePool := (.node gPool3p4_pool4_part_0493
    gPool3p4_pool4_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0498 : BasePool := (.leaf ⟨((-4437, 5916, 0), (-4284,
    -3213,
    -5100),
    (-4080, -3060, 5355)), 0, 4, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0499 : BasePool := (.leaf ⟨((7395, 0, 0), (0, 7293, -1224),
    (0, 1224, 7293)),
    0, 6, 0, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0500 : BasePool := (.node gPool3p4_pool4_part_0498
    gPool3p4_pool4_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0501 : BasePool := (.leaf ⟨((-3915, -5220, -3480), (348,
    3915,
    -6264), (6264, -3480,
    -1827)), 0, 3, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0502 : BasePool := (.leaf ⟨((-5185, 170, 5270), (-4930,
    2465,
    -4930), (-1870, -6970,
    -1615)), 1, 0, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0503 : BasePool := (.node gPool3p4_pool4_part_0501
    gPool3p4_pool4_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0504 : BasePool := (.node gPool3p4_pool4_part_0500
    gPool3p4_pool4_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0505 : BasePool := (.node gPool3p4_pool4_part_0497
    gPool3p4_pool4_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0506 : BasePool := (.node gPool3p4_pool4_part_0490
    gPool3p4_pool4_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0507 : BasePool := (.node gPool3p4_pool4_part_0475
    gPool3p4_pool4_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0508 : BasePool := (.node gPool3p4_pool4_part_0444
    gPool3p4_pool4_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0509 : BasePool := (.node gPool3p4_pool4_part_0381
    gPool3p4_pool4_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p4_pool4_part_0510 : BasePool := (.node gPool3p4_pool4_part_0254
    gPool3p4_pool4_part_0509)

/-- Generated certificate root. -/
noncomputable def pool4 : BasePool := gPool3p4_pool4_part_0510

theorem pool4_ok : poolValid 17 29 dirs17 dirs29 pool4 = true := by
  decide +kernel

end Sun273568.Quad.Geo3
