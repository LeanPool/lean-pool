/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable5

/-! # Quad Geo Pool5p43 -/

@[expose] public section

namespace Sun273568.Quad.Geo5
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool43` for the quad geo pool5p43 case. -/
noncomputable abbrev gPool5p43_pool43_part_0000 : BasePool := (.leaf ⟨((-3001, 4682, -3470), (-5770,
    -2935, 1030), (-818, 3526, 5465)), 2, 1, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0001 : BasePool := (.leaf ⟨((2235, -720, -6120), (720,
    -6435,
    1020), (-6120, -1020, -2115)), 0, 0, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0002 : BasePool := (.node gPool5p43_pool43_part_0000
    gPool5p43_pool43_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0003 : BasePool := (.leaf ⟨((-919, 6442, 790), (-6490,
    -905, -170), (-58, -806, 6505)), 4, 4, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0004 : BasePool := (.leaf ⟨((2205, -5580, 2640), (4908,
    3285,
    2844), (-3744, 1020, 5283)), 0, 2, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0005 : BasePool := (.node gPool5p43_pool43_part_0003
    gPool5p43_pool43_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0006 : BasePool := (.node gPool5p43_pool43_part_0002
    gPool5p43_pool43_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0007 : BasePool := (.leaf ⟨((-2755, -5320, -2660),
    (-5320, 3515, -1520), (2660, 1520, -5795)), 2, 0, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0008 : BasePool := (.leaf ⟨((1881, 6042, -1710), (-342,
    1881, 6270), (6270, -1710, 855)), 0, 4, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0009 : BasePool := (.node gPool5p43_pool43_part_0007
    gPool5p43_pool43_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0010 : BasePool := (.leaf ⟨((-1863, -5934, 2070), (966,
    1863, 6210), (-6210, 2070, 345)), 0, 1, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0011 : BasePool := (.leaf ⟨((345, 6210, 2070), (-2070,
    -1863,
    5934), (6210, -966, 1863)), 0, 6, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0012 : BasePool := (.node gPool5p43_pool43_part_0010
    gPool5p43_pool43_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0013 : BasePool := (.node gPool5p43_pool43_part_0009
    gPool5p43_pool43_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0014 : BasePool := (.node gPool5p43_pool43_part_0006
    gPool5p43_pool43_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0015 : BasePool := (.leaf ⟨((5175, 414, 4002),
    (-2070, 5865, 2070), (-3450, -2898, 4761)), 0, 5, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0016 : BasePool := (.leaf ⟨((-405, -180, -6540), (-4860,
    4395, 180), (4380, 4860, -405)), 0, 0, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0017 : BasePool := (.node gPool5p43_pool43_part_0015
    gPool5p43_pool43_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0018 : BasePool := (.leaf ⟨((-2875, -5704, 1472), (4600,
    -3197, -3404), (3680, -460, 5405)), 1, 6, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0019 : BasePool := (.leaf ⟨((-4715, 3220, 3220), (644,
    -4117,
    5060), (4508, 3956, 2645)), 1, 4, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0020 : BasePool := (.node gPool5p43_pool43_part_0018
    gPool5p43_pool43_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0021 : BasePool := (.node gPool5p43_pool43_part_0017
    gPool5p43_pool43_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0022 : BasePool := (.leaf ⟨((-1955, -5888, -2116),
    (3680, -2875, 4600), (-5060, 184, 4163)), 2, 6, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0023 : BasePool := (.leaf ⟨((-4669, -920, -4508), (-4600,
    805, 4600), (-92, 6440, -1219)), 4, 3, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0024 : BasePool := (.node gPool5p43_pool43_part_0022
    gPool5p43_pool43_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0025 : BasePool := (.leaf ⟨((4669, 4508, 920), (92, 1219,
    -6440), (-4600, 4600, 805)), 4, 4, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0026 : BasePool := (.leaf ⟨((989, 4048, 5060), (-4048,
    -3611, 3680),
    (5060, -3680, 1955)), 3, 4, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0027 : BasePool := (.node gPool5p43_pool43_part_0025
    gPool5p43_pool43_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0028 : BasePool := (.node gPool5p43_pool43_part_0024
    gPool5p43_pool43_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0029 : BasePool := (.node gPool5p43_pool43_part_0021
    gPool5p43_pool43_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0030 : BasePool := (.node gPool5p43_pool43_part_0014
    gPool5p43_pool43_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0031 : BasePool := (.leaf ⟨((-4163, -4600,
    -2116), (184, -2875, 5888), (-5060, 3680, 1955)), 4, 3, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0032 : BasePool := (.leaf ⟨((3285, 5580, -1020),
    (-5220, 3435, 1980), (2220, -180, 6165)), 0, 0, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0033 : BasePool := (.node gPool5p43_pool43_part_0031
    gPool5p43_pool43_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0034 : BasePool := (.leaf ⟨((5405, -460, -3680),
    (3404, 3197, 4600), (1472, -5704, 2875)), 2, 1, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0035 : BasePool := (.leaf ⟨((-5635, -1196, 3128), (-3220,
    253, -5704), (920, -6440, -805)), 3, 6, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0036 : BasePool := (.node gPool5p43_pool43_part_0034
    gPool5p43_pool43_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0037 : BasePool := (.node gPool5p43_pool43_part_0033
    gPool5p43_pool43_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0038 : BasePool := (.leaf ⟨((6371, 1472, 460),
    (-1472, 5221, 3680), (460, -3680, 5405)), 2, 4, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0039 : BasePool := (.leaf ⟨((-5405, -460, -3680), (460,
    6371, -1472), (3680, -1472, -5221)), 3, 5, 19, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0040 : BasePool := (.node gPool5p43_pool43_part_0038
    gPool5p43_pool43_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0041 : BasePool := (.leaf ⟨((4395, 3780, -3060),
    (3060, -5355, -2220), (-3780, 60, -5355)), 0, 0, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0042 : BasePool := (.leaf ⟨((-3515, -5168, 1976), (1520,
    1349, 6232), (-5320, 3800, 475)), 2, 5, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0043 : BasePool := (.node gPool5p43_pool43_part_0041
    gPool5p43_pool43_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0044 : BasePool := (.node gPool5p43_pool43_part_0040
    gPool5p43_pool43_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0045 : BasePool := (.node gPool5p43_pool43_part_0037
    gPool5p43_pool43_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0046 : BasePool := (.leaf ⟨((-6251,
    -1900, 532), (532, -3325, -5624), (1900, -5320, 3325)), 3, 2, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0047 : BasePool := (.leaf ⟨((5795, -2812,
    1216), (-2660, -5909, -988), (1520, 380, -6365)), 2, 6, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0048 : BasePool := (.node gPool5p43_pool43_part_0046
    gPool5p43_pool43_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0049 : BasePool := (.leaf ⟨((3781, 3040,
    4408), (608, -5605, 3344), (5320, -1520, -3515)), 1, 2, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0050 : BasePool := (.leaf ⟨((5909, -2812, 380),
    (2660, 5795, 1520), (-988, -1216, 6365)), 1, 4, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0051 : BasePool := (.node gPool5p43_pool43_part_0049
    gPool5p43_pool43_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0052 : BasePool := (.node gPool5p43_pool43_part_0048
    gPool5p43_pool43_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0053 : BasePool := (.leaf ⟨((5705, -610,
    3170), (-790, -6505, 170), (3130, -530, -5735)), 1, 0, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0054 : BasePool := (.leaf ⟨((-1895, -4810, -4030),
    (-6110, 455, 2330), (-1430, 4430, -4615)), 4, 0, 20, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0055 : BasePool := (.node gPool5p43_pool43_part_0053
    gPool5p43_pool43_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0056 : BasePool := (.leaf ⟨((3065, 1370, 5630),
    (1730, -6295, 590), (5530, 1210, -3305)), 1, 0, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0057 : BasePool := (.leaf ⟨((4265, 1030, 4870), (2270,
    5305, -3110), (-4430, 3710, 3095)), 4, 0, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0058 : BasePool := (.node gPool5p43_pool43_part_0056
    gPool5p43_pool43_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0059 : BasePool := (.node gPool5p43_pool43_part_0055
    gPool5p43_pool43_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0060 : BasePool := (.node gPool5p43_pool43_part_0052
    gPool5p43_pool43_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0061 : BasePool := (.node gPool5p43_pool43_part_0045
    gPool5p43_pool43_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0062 : BasePool := (.node gPool5p43_pool43_part_0030
    gPool5p43_pool43_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0063 : BasePool := (.leaf ⟨((4265, 4870, 1030), (-4430,
    3095, 3710), (2270, -3110, 5305)), 4, 0, 20, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0064 : BasePool := (.leaf ⟨((3865, 3130, 4270), (4930,
    -4055, -1490), (1930, 4090, -4745)), 1, 0, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0065 : BasePool := (.node gPool5p43_pool43_part_0063
    gPool5p43_pool43_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0066 : BasePool := (.leaf ⟨((3815, -70, 5330), (-4130,
    4105,
    3010), (-3370, -5110, 2345)), 1, 0, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0067 : BasePool := (.leaf ⟨((185, 4970, 4270), (-2030,
    4105,
    -4690), (-6230, -1190, 1655)), 2, 0, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0068 : BasePool := (.node gPool5p43_pool43_part_0066
    gPool5p43_pool43_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0069 : BasePool := (.node gPool5p43_pool43_part_0065
    gPool5p43_pool43_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0070 : BasePool := (.leaf ⟨((-2585, -4730, -3730),
    (-1730,
    -3305, 5390), (-5770, 3110, 55)), 2, 0, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0071 : BasePool := (.leaf ⟨((-4105, -5110, 70), (3010,
    -2345, 5330), (-4130, 3370, 3815)), 2, 0, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0072 : BasePool := (.node gPool5p43_pool43_part_0070
    gPool5p43_pool43_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0073 : BasePool := (.leaf ⟨((5945, -250, -2750), (2750,
    -55,
    5950), (-250, -6550, 55)), 2, 0, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0074 : BasePool := (.leaf ⟨((3305, 4970, 2710), (-5570,
    3415, 530), (-1010, -2570, 5945)), 2, 0, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0075 : BasePool := (.node gPool5p43_pool43_part_0073
    gPool5p43_pool43_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0076 : BasePool := (.node gPool5p43_pool43_part_0072
    gPool5p43_pool43_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0077 : BasePool := (.node gPool5p43_pool43_part_0069
    gPool5p43_pool43_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0078 : BasePool := (.leaf ⟨((-185, -4270, -4970), (6230,
    -1655, 1190), (-2030, -4690, 4105)), 3, 0,
    1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0079 : BasePool := (.leaf ⟨((-4345, 3730, -3190), (3530,
    5335, 1430), (3410, -770, -5545)), 3, 0, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0080 : BasePool := (.node gPool5p43_pool43_part_0078
    gPool5p43_pool43_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0081 : BasePool := (.leaf ⟨((-5335, 3130, -2170), (3470,
    2455, -4990), (-1570, -5210, -3655)), 3, 0, 4,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0082 : BasePool := (.leaf ⟨((-1175, -4570, -4550),
    (-3250,
    -3575, 4430), (-5570, 3050, -1625)), 3, 0, 10,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0083 : BasePool := (.node gPool5p43_pool43_part_0081
    gPool5p43_pool43_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0084 : BasePool := (.node gPool5p43_pool43_part_0080
    gPool5p43_pool43_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0085 : BasePool := (.leaf ⟨((2345, 5110, -3370), (-3010,
    4105, 4130), (5330, 70, 3815)), 3,
    0, 20, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0086 : BasePool := (.leaf ⟨((6025, -2050, -1570), (-2570,
    -4375, -4150), (250, 4430, -4825)), 4, 0,
    1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0087 : BasePool := (.node gPool5p43_pool43_part_0085
    gPool5p43_pool43_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0088 : BasePool := (.leaf ⟨((6265, 470, -1870), (-1630,
    -2105, -5990), (-1030, 6190, -1895)), 4,
    0, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0089 : BasePool := (.leaf ⟨((-4055, -4930, 1490), (-3130,
    3865, 4270), (-4090, 1930, -4745)), 4, 0, 4,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0090 : BasePool := (.node gPool5p43_pool43_part_0088
    gPool5p43_pool43_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0091 : BasePool := (.node gPool5p43_pool43_part_0087
    gPool5p43_pool43_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0092 : BasePool := (.node gPool5p43_pool43_part_0084
    gPool5p43_pool43_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0093 : BasePool := (.node gPool5p43_pool43_part_0077
    gPool5p43_pool43_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0094 : BasePool := (.leaf ⟨((-4055, 1490, -4930), (-4090,
    -4745, 1930),
    (-3130, 4270, 3865)), 4, 0, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0095 : BasePool := (.leaf ⟨((-5085, -1680, 3780), (-4032,
    675, -5124), (924,
    -6300, -1557)), 0, 3, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0096 : BasePool := (.node gPool5p43_pool43_part_0094
    gPool5p43_pool43_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0097 : BasePool := (.leaf ⟨((3645, 5220, -1560), (2532,
    -3285, -5076),
    (-4824, 2220, -3843)), 0, 3, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0098 : BasePool := (.leaf ⟨((5445, -2520, 2640), (-3288,
    -5445, 1584),
    (1584, -2640, -5787)), 0, 3, 19, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0099 : BasePool := (.node gPool5p43_pool43_part_0097
    gPool5p43_pool43_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0100 : BasePool := (.node gPool5p43_pool43_part_0096
    gPool5p43_pool43_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0101 : BasePool := (.leaf ⟨((505, -770, 6490), (-4730,
    -4535, -170), (4510, -4670, -905)), 1, 0, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0102 : BasePool := (.leaf ⟨((-905, -6410, -1030), (5090,
    -55,
    -4130), (4030, -1370, 4985)), 2, 0, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0103 : BasePool := (.node gPool5p43_pool43_part_0101
    gPool5p43_pool43_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0104 : BasePool := (.leaf ⟨((-5735, 170, -3170), (530,
    6505,
    -610), (3130, -790, -5705)), 3, 0, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0105 : BasePool := (.leaf ⟨((5335, -3730, -770), (3530,
    4345, 3410),
    (-1430, -3190, 5545)), 3, 0, 19, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0106 : BasePool := (.node gPool5p43_pool43_part_0104
    gPool5p43_pool43_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0107 : BasePool := (.node gPool5p43_pool43_part_0103
    gPool5p43_pool43_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0108 : BasePool := (.node gPool5p43_pool43_part_0100
    gPool5p43_pool43_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0109 : BasePool := (.leaf ⟨((-5859, 588, -2880),
    (-2412, 2709, 5460), (1680, 5940, -2205)), 0, 1, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0110 : BasePool := (.leaf ⟨((5445, -2520, -2640),
    (-3288, -5445, -1584), (-1584, 2640, -5787)), 0, 2, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0111 : BasePool := (.node gPool5p43_pool43_part_0109
    gPool5p43_pool43_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0112 : BasePool := (.leaf ⟨((-2709, -5460,
    -2412), (5940, -2205, -1680), (588, -2880, 5859)), 0, 2, 19, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0113 : BasePool := (.leaf ⟨((5691, 3240, -288),
    (3240, -5595, 1080), (288, -1080, -6459)), 0, 3, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0114 : BasePool := (.node gPool5p43_pool43_part_0112
    gPool5p43_pool43_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0115 : BasePool := (.node gPool5p43_pool43_part_0111
    gPool5p43_pool43_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0116 : BasePool := (.leaf ⟨((-6525, -180,
    -600), (372, -6165, -2196), (-504, -2220, 6147)), 0, 3, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0117 : BasePool := (.leaf ⟨((3045, 2880, 5040),
    (4032, 3045, -4176), (-4176, 5040, -357)), 0, 3, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0118 : BasePool := (.node gPool5p43_pool43_part_0116
    gPool5p43_pool43_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0119 : BasePool := (.leaf ⟨((-5205, 3780,
    -1260), (-2268, -4515, -4176), (-3276, -2880, 4893)), 0, 3, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0120 : BasePool := (.leaf ⟨((5379, -1260,
    3528), (-1260, 5205, 3780), (-3528, -3780, 4029)), 0, 3, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0121 : BasePool := (.node gPool5p43_pool43_part_0119
    gPool5p43_pool43_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0122 : BasePool := (.node gPool5p43_pool43_part_0118
    gPool5p43_pool43_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0123 : BasePool := (.node gPool5p43_pool43_part_0115
    gPool5p43_pool43_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0124 : BasePool := (.node gPool5p43_pool43_part_0108
    gPool5p43_pool43_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0125 : BasePool := (.node gPool5p43_pool43_part_0093
    gPool5p43_pool43_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0126 : BasePool := (.node gPool5p43_pool43_part_0062
    gPool5p43_pool43_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0127 : BasePool := (.leaf ⟨((4515, 3780, 2880), (-2268,
    5205, -3276), (-4176, 1260, 4893)),
    0, 3, 19, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0128 : BasePool := (.leaf ⟨((-5973, -36, 2700), (1980,
    -4515, 4320), (1836, 4752, 4125)), 0, 4,
    12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0129 : BasePool := (.node gPool5p43_pool43_part_0127
    gPool5p43_pool43_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0130 : BasePool := (.leaf ⟨((-2115, -5880, -1980),
    (-5976,
    2493, -1020), (1668, 1476, -6165)), 0,
    4, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0131 : BasePool := (.leaf ⟨((-3165, 432, -5724), (-4320,
    4125, 2700), (3780, 5076, -1707)), 0, 5, 12,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0132 : BasePool := (.node gPool5p43_pool43_part_0130
    gPool5p43_pool43_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0133 : BasePool := (.node gPool5p43_pool43_part_0129
    gPool5p43_pool43_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0134 : BasePool := (.leaf ⟨((5445, -3624, -432), (3240,
    5157, -2424), (1680, 1800, 6075)), 0,
    5, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0135 : BasePool := (.leaf ⟨((2115, 4284, 4488), (-1020,
    -4437, 4716), (6120, -2220, -765)), 0, 6, 15,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0136 : BasePool := (.node gPool5p43_pool43_part_0134
    gPool5p43_pool43_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0137 : BasePool := (.leaf ⟨((5095, -1370, 3890), (-2030,
    -6215, 470), (3590, -1570, -5255)), 2, 0,
    16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0138 : BasePool := (.leaf ⟨((4345, 4790, -1070), (610,
    -1945, -6230), (-4870, 4030, -1735)), 3, 0, 5,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0139 : BasePool := (.node gPool5p43_pool43_part_0137
    gPool5p43_pool43_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0140 : BasePool := (.node gPool5p43_pool43_part_0136
    gPool5p43_pool43_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0141 : BasePool := (.node gPool5p43_pool43_part_0133
    gPool5p43_pool43_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0142 : BasePool := (.leaf ⟨((-6501, 432, 720), (432,
    -3099,
    5760), (720, 5760,
    3045)), 0, 1, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0143 : BasePool := (.leaf ⟨((-4923, 4320, -264), (-3936,
    -4635, -2448), (-1800, -1680,
    6075)), 0, 2, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0144 : BasePool := (.node gPool5p43_pool43_part_0142
    gPool5p43_pool43_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0145 : BasePool := (.leaf ⟨((1707, 5724, 2700), (-3780,
    3165, -4320), (-5076, -432,
    4125)), 0, 4, 19, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0146 : BasePool := (.leaf ⟨((-3645, -4920, 2340), (-3240,
    4221, 3828), (-4380, 972,
    -4779)), 0, 5, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0147 : BasePool := (.node gPool5p43_pool43_part_0145
    gPool5p43_pool43_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0148 : BasePool := (.node gPool5p43_pool43_part_0144
    gPool5p43_pool43_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0149 : BasePool := (.leaf ⟨((6165, 372, 2196), (-180,
    6525,
    -600), (-2220,
    504, 6147)), 0, 5, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0150 : BasePool := (.leaf ⟨((-6165, -2196, -372), (-2220,
    6147, 504), (180, 600,
    -6525)), 0, 6, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0151 : BasePool := (.node gPool5p43_pool43_part_0149
    gPool5p43_pool43_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0152 : BasePool := (.leaf ⟨((-3645, -4068, 3624), (-4380,
    -405, -4860), (3240,
    -5124, -2493)), 0, 6, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0153 : BasePool := (.leaf ⟨((-5335, -3130, 2170), (-3470,
    2455, -4990), (1570,
    -5210, -3655)), 2, 0, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0154 : BasePool := (.node gPool5p43_pool43_part_0152
    gPool5p43_pool43_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0155 : BasePool := (.node gPool5p43_pool43_part_0151
    gPool5p43_pool43_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0156 : BasePool := (.node gPool5p43_pool43_part_0148
    gPool5p43_pool43_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0157 : BasePool := (.node gPool5p43_pool43_part_0141
    gPool5p43_pool43_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0158 : BasePool := (.leaf ⟨((5283, 3744, -1020),
    (2640, -2205, 5580), (2844, -4908, -3285)), 0, 1, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0159 : BasePool := (.leaf ⟨((-2301, -6120, 468), (1800,
    -195, 6300), (-5868, 2340, 1749)), 0, 3, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0160 : BasePool := (.node gPool5p43_pool43_part_0158
    gPool5p43_pool43_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0161 : BasePool := (.leaf ⟨((-2301, 468, -6120), (-5868,
    1749, 2340), (1800, 6300, -195)), 0, 4, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0162 : BasePool := (.leaf ⟨((3165, -1188, 5616), (3780,
    -4395,
    -3060), (4320, 4716, -1437)), 0, 5, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0163 : BasePool := (.node gPool5p43_pool43_part_0161
    gPool5p43_pool43_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0164 : BasePool := (.node gPool5p43_pool43_part_0160
    gPool5p43_pool43_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0165 : BasePool := (.leaf ⟨((3815, 2570, 4670),
    (-3962, 5209, 370), (-3566, -3038, 4585)), 1, 1, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0166 : BasePool := (.leaf ⟨((6361, -1202, 1030), (1570,
    5335, -3470), (-202, 3614, 5465)), 1, 1, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0167 : BasePool := (.node gPool5p43_pool43_part_0165
    gPool5p43_pool43_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0168 : BasePool := (.leaf ⟨((5671, -1322, 3010), (1030,
    -4985, -4130), (3122, 4046, -4105)), 1, 1, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0169 : BasePool := (.leaf ⟨((-1639, -1402, -6190), (5990,
    -2455, -1030), (-2098, -5914, 1895)), 1, 1, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0170 : BasePool := (.node gPool5p43_pool43_part_0168
    gPool5p43_pool43_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0171 : BasePool := (.node gPool5p43_pool43_part_0167
    gPool5p43_pool43_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0172 : BasePool := (.node gPool5p43_pool43_part_0164
    gPool5p43_pool43_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0173 : BasePool := (.leaf ⟨((-3095,
    -3710, -4430), (5762, -2359, -2050), (-434, -4862, 4375)), 1, 1, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0174 : BasePool := (.leaf ⟨((-1687,
    -6166, -1450), (5866, -2087, 2050), (-2390, -770, 6055)), 1, 1, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0175 : BasePool := (.node gPool5p43_pool43_part_0173
    gPool5p43_pool43_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0176 : BasePool := (.leaf ⟨((5815, -2330, 1930), (1622,
    -1129, -6250), (2554, 6022, -425)), 1, 1, 20, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0177 : BasePool := (.leaf ⟨((-5671, -3010, 1322), (-3122,
    4105, -4046), (1030, -4130, -4985)), 1, 2, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0178 : BasePool := (.node gPool5p43_pool43_part_0176
    gPool5p43_pool43_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0179 : BasePool := (.node gPool5p43_pool43_part_0175
    gPool5p43_pool43_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0180 : BasePool := (.leaf ⟨((-6505, 170, -790), (806,
    905,
    -6442), (-58, -6490, -919)), 1, 2, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0181 : BasePool := (.leaf ⟨((1687, 1450, 6166), (-2390,
    6055, -770), (-5866, -2050, 2087)), 1, 2, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0182 : BasePool := (.node gPool5p43_pool43_part_0180
    gPool5p43_pool43_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0183 : BasePool := (.leaf ⟨((-4007, -2030, 4774), (-3710,
    -3095, -4430), (3626, -5410, 743)), 1, 2, 19, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0184 : BasePool := (.leaf ⟨((-6473, 310, -986), (-1030,
    -2455, 5990), (-86, 6070, 2473)), 1, 3, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0185 : BasePool := (.node gPool5p43_pool43_part_0183
    gPool5p43_pool43_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0186 : BasePool := (.node gPool5p43_pool43_part_0182
    gPool5p43_pool43_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0187 : BasePool := (.node gPool5p43_pool43_part_0179
    gPool5p43_pool43_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0188 : BasePool := (.node gPool5p43_pool43_part_0172
    gPool5p43_pool43_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0189 : BasePool := (.node gPool5p43_pool43_part_0157
    gPool5p43_pool43_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0190 : BasePool := (.leaf ⟨((4697, -490, -4546), (4570,
    295,
    4690), (-146,
    -6530, 553)), 1, 3, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0191 : BasePool := (.leaf ⟨((-2233, -5950, -1606), (3730,
    55, -5390), (4906, -2750,
    3367)), 1, 3, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0192 : BasePool := (.node gPool5p43_pool43_part_0190
    gPool5p43_pool43_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0193 : BasePool := (.leaf ⟨((5495, -3370, 1190), (3254,
    3815, -4222), (1478, 4130,
    4871)), 1, 3, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0194 : BasePool := (.leaf ⟨((-4825, 4430, -250), (1234,
    985,
    -6362), (-4262, -4730,
    -1559)), 1, 3, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0195 : BasePool := (.node gPool5p43_pool43_part_0193
    gPool5p43_pool43_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0196 : BasePool := (.node gPool5p43_pool43_part_0192
    gPool5p43_pool43_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0197 : BasePool := (.leaf ⟨((-4633, -4030, 2294), (-4030,
    1895, -4810),
    (2294, -4810, -3817)), 1, 3, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0198 : BasePool := (.leaf ⟨((-3625, -4930, -2350), (-194,
    2935, -5858),
    (5458, -3170, -1769)), 1, 3, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0199 : BasePool := (.node gPool5p43_pool43_part_0197
    gPool5p43_pool43_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0200 : BasePool := (.leaf ⟨((-6151, -610, -2182), (-2018,
    4345,
    4474), (1030, 4870, -4265)), 1, 3, 19, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0201 : BasePool := (.leaf ⟨((4825, 1570, 4150), (-3694,
    -1975, 5042),
    (2458, -6050, -569)), 1, 3, 20, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0202 : BasePool := (.node gPool5p43_pool43_part_0200
    gPool5p43_pool43_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0203 : BasePool := (.node gPool5p43_pool43_part_0199
    gPool5p43_pool43_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0204 : BasePool := (.node gPool5p43_pool43_part_0196
    gPool5p43_pool43_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0205 : BasePool := (.leaf ⟨((-4103, -3470, 3754),
    (3250, 1945, 5350), (-3946, 5210, 503)), 1, 3, 20, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0206 : BasePool := (.leaf ⟨((6215, -1570, 1370), (-1342,
    281, 6410), (-1594, -6358, -55)), 1, 4, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0207 : BasePool := (.node gPool5p43_pool43_part_0205
    gPool5p43_pool43_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0208 : BasePool := (.leaf ⟨((-4697, 4546, 490), (-146,
    553, -6530), (-4570, -4690, -295)), 1, 4, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0209 : BasePool := (.leaf ⟨((6473, 986, -310), (-86,
    2473,
    6070), (1030, -5990, 2455)), 1, 4, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0210 : BasePool := (.node gPool5p43_pool43_part_0208
    gPool5p43_pool43_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0211 : BasePool := (.node gPool5p43_pool43_part_0207
    gPool5p43_pool43_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0212 : BasePool := (.leaf ⟨((4471, -3578, 3190),
    (4730, 2585, -3730), (778, 4846, 4345)), 1, 4, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0213 : BasePool := (.leaf ⟨((-4825, -250, 4430), (-4262,
    -1559, -4730), (1234, -6362, 985)), 1, 4, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0214 : BasePool := (.node gPool5p43_pool43_part_0212
    gPool5p43_pool43_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0215 : BasePool := (.leaf ⟨((-5545, -3190, 1430),
    (-2662, 5591, 2150), (-2266, 1238, -6025)), 1, 4, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0216 : BasePool := (.leaf ⟨((-4103, 3754, -3470),
    (-3946, 503, 5210), (3250, 5350, 1945)), 1, 4, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0217 : BasePool := (.node gPool5p43_pool43_part_0215
    gPool5p43_pool43_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0218 : BasePool := (.node gPool5p43_pool43_part_0214
    gPool5p43_pool43_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0219 : BasePool := (.node gPool5p43_pool43_part_0211
    gPool5p43_pool43_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0220 : BasePool := (.node gPool5p43_pool43_part_0204
    gPool5p43_pool43_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0221 : BasePool := (.leaf ⟨((4585, 4570, 1030), (-3098,
    4039, -4130), (-3514, 2402, 4985)), 1, 4, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0222 : BasePool := (.leaf ⟨((7,
    5074, 4150), (4274, 3143, -3850), (-4970, 2710, -3305)), 1, 4, 19, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0223 : BasePool := (.node gPool5p43_pool43_part_0221
    gPool5p43_pool43_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0224 : BasePool := (.leaf ⟨((2329,
    5878, -1730), (1910, -2455, -5770), (-5822, 1546, -2585)), 1, 4, 19, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0225 : BasePool := (.leaf ⟨((-2183,
    -5306, -3170), (2506, -3833, 4690), (-5650, 350, 3305)), 1, 4, 20, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0226 : BasePool := (.node gPool5p43_pool43_part_0224
    gPool5p43_pool43_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0227 : BasePool := (.node gPool5p43_pool43_part_0223
    gPool5p43_pool43_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0228 : BasePool := (.leaf ⟨((1655, 6314, 602), (-6230,
    1735,
    -1070), (-1190, -302, 6439)), 1, 5, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0229 : BasePool := (.leaf ⟨((2665,
    -566, 5962), (-1370, 6295, 1210), (-5830, -1738, 2441)), 1, 5, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0230 : BasePool := (.node gPool5p43_pool43_part_0228
    gPool5p43_pool43_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0231 : BasePool := (.leaf ⟨((-6505, 170, -790), (170,
    -5977,
    -2686), (-790, -2686, 5927)), 1, 5, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0232 : BasePool := (.leaf ⟨((-5705, -302, 3214), (-2510,
    -3689, -4802), (2030, -5410, 3095)), 1, 5, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0233 : BasePool := (.node gPool5p43_pool43_part_0231
    gPool5p43_pool43_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0234 : BasePool := (.node gPool5p43_pool43_part_0230
    gPool5p43_pool43_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0235 : BasePool := (.node gPool5p43_pool43_part_0227
    gPool5p43_pool43_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0236 : BasePool := (.leaf ⟨((-2585, -2078, -5654), (3730,
    4279, -3278), (4730, -4510, -505)), 1, 5,
    20, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0237 : BasePool := (.leaf ⟨((3575, -1594, 5258), (-4570,
    -4345, 1790), (3050, -4642, -3481)), 1, 5, 20,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0238 : BasePool := (.node gPool5p43_pool43_part_0236
    gPool5p43_pool43_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0239 : BasePool := (.leaf ⟨((3655, -4382, 3226), (-4990,
    -4249, -118), (2170, -2390, -5705)), 1, 6,
    1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0240 : BasePool := (.leaf ⟨((2855, 5810, -1030), (910,
    697,
    6454), (5830, -2954, -503)), 1, 6, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0241 : BasePool := (.node gPool5p43_pool43_part_0239
    gPool5p43_pool43_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0242 : BasePool := (.node gPool5p43_pool43_part_0238
    gPool5p43_pool43_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0243 : BasePool := (.leaf ⟨((2665, 5962, -566), (-5830,
    2441, -1738), (-1370, 1210, 6295)), 1, 6,
    10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0244 : BasePool := (.leaf ⟨((4615, -1514, 4402), (-2330,
    4615, 4030), (-4030, -4402, 2711)), 1, 6, 11,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0245 : BasePool := (.node gPool5p43_pool43_part_0243
    gPool5p43_pool43_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0246 : BasePool := (.leaf ⟨((-4345, 4010, -2830), (-4570,
    -1927, 4286), (1790, 4814, 4073)), 1, 6,
    12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0247 : BasePool := (.leaf ⟨((3815, 5174, -1282), (70,
    -1625,
    -6350), (-5330, 3682, -1001)), 1, 6, 18,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0248 : BasePool := (.node gPool5p43_pool43_part_0246
    gPool5p43_pool43_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0249 : BasePool := (.node gPool5p43_pool43_part_0245
    gPool5p43_pool43_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0250 : BasePool := (.node gPool5p43_pool43_part_0242
    gPool5p43_pool43_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0251 : BasePool := (.node gPool5p43_pool43_part_0235
    gPool5p43_pool43_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0252 : BasePool := (.node gPool5p43_pool43_part_0220
    gPool5p43_pool43_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0253 : BasePool := (.node gPool5p43_pool43_part_0189
    gPool5p43_pool43_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0254 : BasePool := (.node gPool5p43_pool43_part_0126
    gPool5p43_pool43_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0255 : BasePool := (.leaf ⟨((-6505, 806, -58), (170,
    905, -6490), (-790, -6442, -919)), 1, 6, 20, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0256 : BasePool := (.leaf ⟨((-5705, 3214, -302), (2030,
    3095,
    -5410), (-2510, -4802, -3689)), 1, 6, 20, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0257 : BasePool := (.node gPool5p43_pool43_part_0255
    gPool5p43_pool43_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0258 : BasePool := (.leaf ⟨((5801, -982, 2890), (-3050,
    -1625, 5570), (-118, -6274, -1895)), 2, 1, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0259 : BasePool := (.leaf ⟨((-4471, -778, -4730), (-3190,
    -4345, 3730), (-3578, 4846, 2585)), 2, 1, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0260 : BasePool := (.node gPool5p43_pool43_part_0258
    gPool5p43_pool43_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0261 : BasePool := (.node gPool5p43_pool43_part_0257
    gPool5p43_pool43_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0262 : BasePool := (.leaf ⟨((-5335, 3470, 1570),
    (-142, 2519, -6050), (-3806, -4958, -1975)), 2, 1, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0263 : BasePool := (.leaf ⟨((-2633, -4394, -4090),
    (394, -4583, 4670), (-5990, 1630, 2105)), 2, 1, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0264 : BasePool := (.node gPool5p43_pool43_part_0262
    gPool5p43_pool43_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0265 : BasePool := (.leaf ⟨((2473, -986, 5990),
    (-86, -6473, -1030), (6070, 310, -2455)), 2, 1, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0266 : BasePool := (.leaf ⟨((2791, 2038, 5570), (3130,
    -5735, 530), (5038, 2434, -3415)), 2, 1, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0267 : BasePool := (.node gPool5p43_pool43_part_0265
    gPool5p43_pool43_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0268 : BasePool := (.node gPool5p43_pool43_part_0264
    gPool5p43_pool43_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0269 : BasePool := (.node gPool5p43_pool43_part_0261
    gPool5p43_pool43_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0270 : BasePool := (.leaf ⟨((5591,
    -2662, -2150), (-3190, -5545, -1430), (-1238, 2266, -6025)), 2, 1, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0271 : BasePool := (.leaf ⟨((2743,
    1630, 5726), (2450, -6055, 550), (5426, 1910, -3143)), 2, 3, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0272 : BasePool := (.node gPool5p43_pool43_part_0270
    gPool5p43_pool43_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0273 : BasePool := (.leaf ⟨((-841,
    -3010, -5762), (-5762, -2345, 2066), (-3010, 5330, -2345)), 2, 3, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0274 : BasePool := (.leaf ⟨((5401,
    -3710, 182), (-3682, -5305, 1126), (-490, -1030, -6455)), 2, 3, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0275 : BasePool := (.node gPool5p43_pool43_part_0273
    gPool5p43_pool43_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0276 : BasePool := (.node gPool5p43_pool43_part_0272
    gPool5p43_pool43_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0277 : BasePool := (.leaf ⟨((5879, 1430, -2522), (2522,
    -5335, 2854), (-1430, -3530, -5335)), 2, 3, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0278 : BasePool := (.leaf ⟨((-2441, -6050, 638), (5038,
    -1625, 3866), (-3410, 1930, 5255)), 2, 3, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0279 : BasePool := (.node gPool5p43_pool43_part_0277
    gPool5p43_pool43_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0280 : BasePool := (.leaf ⟨((-5047, -2050, 3646), (-2510,
    6055, -70), (-3346, -1450, -5447)), 2, 3, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0281 : BasePool := (.leaf ⟨((-3449, 790, -5518), (-5482,
    695, 3526), (1010, 6470, 295)), 2, 3, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0282 : BasePool := (.node gPool5p43_pool43_part_0280
    gPool5p43_pool43_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0283 : BasePool := (.node gPool5p43_pool43_part_0279
    gPool5p43_pool43_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0284 : BasePool := (.node gPool5p43_pool43_part_0276
    gPool5p43_pool43_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0285 : BasePool := (.node gPool5p43_pool43_part_0269
    gPool5p43_pool43_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0286 : BasePool := (.leaf ⟨((-5977, 170, 2686), (170,
    -6505,
    790), (2686, 790, 5927)), 2, 3,
    13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0287 : BasePool := (.leaf ⟨((1001, 5330, 3682), (1282,
    -3815, 5174), (6350, -70, -1625)), 2, 3, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0288 : BasePool := (.node gPool5p43_pool43_part_0286
    gPool5p43_pool43_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0289 : BasePool := (.leaf ⟨((-6263, 1930, 134), (-1370,
    -4745, 4310), (1366, 4090, 4937)), 2, 3, 20, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0290 : BasePool := (.leaf ⟨((4985, -1030, -4130), (-1322,
    5671, -3010), (4046, 3122, 4105)), 2, 4, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0291 : BasePool := (.node gPool5p43_pool43_part_0289
    gPool5p43_pool43_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0292 : BasePool := (.node gPool5p43_pool43_part_0288
    gPool5p43_pool43_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0293 : BasePool := (.leaf ⟨((-6473, -986, -310), (-86,
    2473,
    -6070), (1030, -5990, -2455)), 2, 4,
    4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0294 : BasePool := (.leaf ⟨((-5335, 3530, -1430), (1622,
    -121, -6350), (-3446, -5522, -775)), 2, 4, 7,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0295 : BasePool := (.node gPool5p43_pool43_part_0293
    gPool5p43_pool43_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0296 : BasePool := (.leaf ⟨((-6025, -2050, 1570), (1342,
    919, 6350), (-2206, 6158, -425)), 2, 4, 7,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0297 : BasePool := (.leaf ⟨((5303, -154, 3850), (-154,
    -6553, -50), (3850, -50, -5305)), 2, 4, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0298 : BasePool := (.node gPool5p43_pool43_part_0296
    gPool5p43_pool43_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0299 : BasePool := (.node gPool5p43_pool43_part_0295
    gPool5p43_pool43_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0300 : BasePool := (.node gPool5p43_pool43_part_0292
    gPool5p43_pool43_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0301 : BasePool := (.leaf ⟨((1447, 5854, 2570), (1346,
    2297,
    -5990), (-6250, 1850, -695)),
    2, 4, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0302 : BasePool := (.leaf ⟨((-4697, -2954, -3490),
    (-3046,
    5753, -770), (3410, 1070, -5495)), 2, 4,
    13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0303 : BasePool := (.node gPool5p43_pool43_part_0301
    gPool5p43_pool43_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0304 : BasePool := (.leaf ⟨((-5927, 2686, -790), (-2686,
    -5977, -170), (-790, 170, 6505)), 2, 4,
    13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0305 : BasePool := (.leaf ⟨((-5593, 3374, 550), (1826,
    2057,
    5950), (2890, 5230, -2695)), 2, 4, 16,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0306 : BasePool := (.node gPool5p43_pool43_part_0304
    gPool5p43_pool43_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0307 : BasePool := (.node gPool5p43_pool43_part_0303
    gPool5p43_pool43_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0308 : BasePool := (.leaf ⟨((-4585, -370, -4670), (-3038,
    5209, 2570), (3566, 3962, -3815)),
    2, 4, 19, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0309 : BasePool := (.leaf ⟨((-2935, -5494, -2042), (4570,
    -3575, 3050), (-3670, -58, 5431)), 2, 5,
    3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0310 : BasePool := (.node gPool5p43_pool43_part_0308
    gPool5p43_pool43_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0311 : BasePool := (.leaf ⟨((6185, -1162, 1834), (70,
    5641,
    3338), (-2170, -3130, 5335)), 2, 5, 3,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0312 : BasePool := (.leaf ⟨((5495, 3254, -1478), (-3370,
    3815, -4130), (-1190, 4222, 4871)), 2, 5, 5,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0313 : BasePool := (.node gPool5p43_pool43_part_0311
    gPool5p43_pool43_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0314 : BasePool := (.node gPool5p43_pool43_part_0310
    gPool5p43_pool43_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0315 : BasePool := (.node gPool5p43_pool43_part_0307
    gPool5p43_pool43_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0316 : BasePool := (.node gPool5p43_pool43_part_0300
    gPool5p43_pool43_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0317 : BasePool := (.node gPool5p43_pool43_part_0285
    gPool5p43_pool43_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0318 : BasePool := (.leaf ⟨((5945, -2050, -1850), (-1010,
    2473,
    -5986), (2570, 5714, 1927)), 2, 5, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0319 : BasePool := (.leaf ⟨((-5945, 1450, -2350), (2710,
    1993, -5626),
    (-530, -6074, -2407)), 2, 5, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0320 : BasePool := (.node gPool5p43_pool43_part_0318
    gPool5p43_pool43_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0321 : BasePool := (.leaf ⟨((-5545, -2266, 2662), (-1430,
    6025,
    2150), (-3190, 1238, -5591)), 2, 5, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0322 : BasePool := (.leaf ⟨((-5465, 3526, 818), (1030,
    2935,
    -5770),
    (-3470, -4682, -3001)), 2, 5, 20, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0323 : BasePool := (.node gPool5p43_pool43_part_0321
    gPool5p43_pool43_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0324 : BasePool := (.node gPool5p43_pool43_part_0320
    gPool5p43_pool43_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0325 : BasePool := (.leaf ⟨((4105, -3122, 4046), (-3010,
    -5671, -1322), (4130, -1030, -4985)), 2, 6, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0326 : BasePool := (.leaf ⟨((6215, -1906, -842), (-1570,
    -6025, 2050), (-1370, -1742, -6169)), 2, 6, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0327 : BasePool := (.node gPool5p43_pool43_part_0325
    gPool5p43_pool43_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0328 : BasePool := (.leaf ⟨((6025, -2486, 698),
    (-2570, -5945, 1010), (250, -1202, -6439)), 2, 6, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0329 : BasePool := (.leaf ⟨((-5705, -302, -3214),
    (-2510, -3689, 4802), (-2030, 5410, 3095)), 2, 6, 19, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0330 : BasePool := (.node gPool5p43_pool43_part_0328
    gPool5p43_pool43_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0331 : BasePool := (.node gPool5p43_pool43_part_0327
    gPool5p43_pool43_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0332 : BasePool := (.node gPool5p43_pool43_part_0324
    gPool5p43_pool43_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0333 : BasePool := (.leaf ⟨((4105, -1190, 4970), (-1190,
    5977, 2414), (-4970, -2414, 3527)), 2, 6, 20, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0334 : BasePool := (.leaf ⟨((-5945, -2570, 1010), (1850,
    -1927, 5986), (-2050, 5714, 2473)), 2, 6, 20, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0335 : BasePool := (.node gPool5p43_pool43_part_0333
    gPool5p43_pool43_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0336 : BasePool := (.leaf ⟨((3815, 5230, -1030), (-2194,
    2695, 5558), (4858, -2890, 3319)), 3, 2, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0337 : BasePool := (.leaf ⟨((6295, 1370, 1210), (566,
    2665,
    -5962), (-1738, 5830, 2441)), 3, 2, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0338 : BasePool := (.node gPool5p43_pool43_part_0336
    gPool5p43_pool43_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0339 : BasePool := (.node gPool5p43_pool43_part_0335
    gPool5p43_pool43_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0340 : BasePool := (.leaf ⟨((2345, 370, 6110), (-4274,
    -4585, 1918), (4382, -4670, -1399)), 3, 2, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0341 : BasePool := (.leaf ⟨((-5335, 1570, 3470), (3806,
    1975, 4958), (142, 6050, -2519)), 3, 2, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0342 : BasePool := (.node gPool5p43_pool43_part_0340
    gPool5p43_pool43_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0343 : BasePool := (.leaf ⟨((-4471, -4730, -778), (3578,
    -2585, -4846), (3190, -3730, 4345)), 3, 2, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0344 : BasePool := (.leaf ⟨((-2633, -4090, -4394), (5990,
    -2105, -1630), (-394, -4670, 4583)), 3, 2, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0345 : BasePool := (.node gPool5p43_pool43_part_0343
    gPool5p43_pool43_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0346 : BasePool := (.node gPool5p43_pool43_part_0342
    gPool5p43_pool43_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0347 : BasePool := (.node gPool5p43_pool43_part_0339
    gPool5p43_pool43_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0348 : BasePool := (.node gPool5p43_pool43_part_0332
    gPool5p43_pool43_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0349 : BasePool := (.leaf ⟨((-3977, 4730, -2186), (-5210,
    -3655, 1570), (-86, 2690, 5977)),
    3, 2, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0350 : BasePool := (.leaf ⟨((2791, 5570, 2038), (-5038,
    3415, -2434), (-3130, -530, 5735)), 3, 2,
    18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0351 : BasePool := (.node gPool5p43_pool43_part_0349
    gPool5p43_pool43_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0352 : BasePool := (.leaf ⟨((5591, 3190, 1238), (-2662,
    5545, -2266), (-2150, 1430, 6025)), 3,
    2, 19, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0353 : BasePool := (.leaf ⟨((-41, 5990, 2662), (-4538,
    1895,
    -4334), (-4730, -1870, 4135)), 3, 2, 19,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0354 : BasePool := (.node gPool5p43_pool43_part_0352
    gPool5p43_pool43_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0355 : BasePool := (.node gPool5p43_pool43_part_0351
    gPool5p43_pool43_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0356 : BasePool := (.leaf ⟨((5591, -2150, -2662), (1238,
    6025, -2266), (3190, 1430, 5545)),
    3, 2, 20, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0357 : BasePool := (.leaf ⟨((-6025, 1570, -2050), (-2206,
    -425, 6158), (1342, 6350, 919)), 3, 3,
    4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0358 : BasePool := (.node gPool5p43_pool43_part_0356
    gPool5p43_pool43_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0359 : BasePool := (.leaf ⟨((985, 2270, 6070), (-3586,
    5305,
    -1402), (-5398, -3110, 2039)), 3, 3,
    12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0360 : BasePool := (.leaf ⟨((-4585, -4670, -370), (3566,
    -3815, 3962), (-3038, 2570, 5209)), 3, 3, 16,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0361 : BasePool := (.node gPool5p43_pool43_part_0359
    gPool5p43_pool43_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0362 : BasePool := (.node gPool5p43_pool43_part_0358
    gPool5p43_pool43_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0363 : BasePool := (.node gPool5p43_pool43_part_0355
    gPool5p43_pool43_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0364 : BasePool := (.leaf ⟨((-5927, -790, 2686), (-790,
    6505, 170), (-2686, -170,
    -5977)), 3, 3, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0365 : BasePool := (.leaf ⟨((-4697, -3490, -2954), (3410,
    -5495, 1070), (-3046, -770,
    5753)), 3, 3, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0366 : BasePool := (.node gPool5p43_pool43_part_0364
    gPool5p43_pool43_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0367 : BasePool := (.leaf ⟨((2951, 5782, -910), (-4550,
    1625, -4430), (-3682,
    2626, 4745)), 3, 4, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0368 : BasePool := (.leaf ⟨((-6329, 1622, -530), (310,
    3095,
    5770), (1678, 5546,
    -3065)), 3, 4, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0369 : BasePool := (.node gPool5p43_pool43_part_0367
    gPool5p43_pool43_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0370 : BasePool := (.node gPool5p43_pool43_part_0366
    gPool5p43_pool43_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0371 : BasePool := (.leaf ⟨((-6551, 218, 70), (-70,
    -3815,
    5330), (218,
    5326, 3815)), 3, 4, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0372 : BasePool := (.leaf ⟨((6263, -134, -1930), (-1366,
    -4937, -4090), (-1370,
    4310, -4745)), 3, 4, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0373 : BasePool := (.node gPool5p43_pool43_part_0371
    gPool5p43_pool43_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0374 : BasePool := (.leaf ⟨((-5977, 2686, 170), (-2686,
    -5927, -790),
    (-170, -790, 6505)), 3, 4, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0375 : BasePool := (.leaf ⟨((-4105, -4046, 3122), (4130,
    -4985, -1030),
    (3010, 1322, 5671)), 3, 5, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0376 : BasePool := (.node gPool5p43_pool43_part_0374
    gPool5p43_pool43_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0377 : BasePool := (.node gPool5p43_pool43_part_0373
    gPool5p43_pool43_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0378 : BasePool := (.node gPool5p43_pool43_part_0370
    gPool5p43_pool43_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0379 : BasePool := (.node gPool5p43_pool43_part_0363
    gPool5p43_pool43_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0380 : BasePool := (.node gPool5p43_pool43_part_0348
    gPool5p43_pool43_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0381 : BasePool := (.node gPool5p43_pool43_part_0317
    gPool5p43_pool43_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0382 : BasePool := (.leaf ⟨((-1225, -6014, -2302), (6430,
    -1015, -770), (350, -2402, 6089)), 3, 5, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0383 : BasePool := (.leaf ⟨((6215, -842, -1906), (-1370,
    -6169, -1742), (-1570, 2050, -6025)), 3, 5, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0384 : BasePool := (.node gPool5p43_pool43_part_0382
    gPool5p43_pool43_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0385 : BasePool := (.leaf ⟨((-6025, -698, 2486), (-250,
    6439, 1202), (-2570, 1010, -5945)), 3, 5, 20, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0386 : BasePool := (.leaf ⟨((5495, -1478, 3254), (-1190,
    4871, 4222), (-3370, -4130, 3815)), 3, 6, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0387 : BasePool := (.node gPool5p43_pool43_part_0385
    gPool5p43_pool43_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0388 : BasePool := (.node gPool5p43_pool43_part_0384
    gPool5p43_pool43_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0389 : BasePool := (.leaf ⟨((5945, -1850, -2050), (2570,
    1927, 5714), (-1010, -5986, 2473)), 3, 6, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0390 : BasePool := (.leaf ⟨((-5945, -2350, 1450), (-530,
    -2407, -6074), (2710, -5626, 1993)), 3, 6, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0391 : BasePool := (.node gPool5p43_pool43_part_0389
    gPool5p43_pool43_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0392 : BasePool := (.leaf ⟨((5545, -2662, 2266), (3190,
    5591, -1238), (-1430, 2150, 6025)), 3, 6, 20, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0393 : BasePool := (.leaf ⟨((-3223, -4214, 3850), (-1414,
    4873, 4150), (-5530, 1210, -3305)), 4, 1, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0394 : BasePool := (.node gPool5p43_pool43_part_0392
    gPool5p43_pool43_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0395 : BasePool := (.node gPool5p43_pool43_part_0391
    gPool5p43_pool43_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0396 : BasePool := (.node gPool5p43_pool43_part_0388
    gPool5p43_pool43_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0397 : BasePool := (.leaf ⟨((1993, 6074, -1450), (5626,
    -2407, -2350), (-2710, -530,
    -5945)), 4, 1, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0398 : BasePool := (.leaf ⟨((5335, -1570, 3470), (1202,
    6361, 1030), (-3614, -202, 5465)),
    4, 1, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0399 : BasePool := (.node gPool5p43_pool43_part_0397
    gPool5p43_pool43_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0400 : BasePool := (.leaf ⟨((4919, 442, -4310), (-4250,
    -775, -4930), (-842, 6494, -295)),
    4, 1, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0401 : BasePool := (.leaf ⟨((5977, 2186, -1570), (-86,
    3977,
    5210), (2690, -4730, 3655)), 4, 1,
    20, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0402 : BasePool := (.node gPool5p43_pool43_part_0400
    gPool5p43_pool43_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0403 : BasePool := (.node gPool5p43_pool43_part_0399
    gPool5p43_pool43_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0404 : BasePool := (.leaf ⟨((-2105, -2290, -5770),
    (-1282,
    -5801, 2770), (-6074, 2018,
    1415)), 4, 1, 20, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0405 : BasePool := (.leaf ⟨((3767, -2750, 4606), (5090,
    55,
    -4130), (1694, 5950, 2167)),
    4, 2, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0406 : BasePool := (.node gPool5p43_pool43_part_0404
    gPool5p43_pool43_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0407 : BasePool := (.leaf ⟨((5303, 3850, 154), (3850,
    -5305,
    50), (154, 50, -6553)), 4, 2,
    5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0408 : BasePool := (.leaf ⟨((-5671, 250, -3278), (2378,
    4825, -3746), (2270, -4430, -4265)), 4, 2, 6,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0409 : BasePool := (.node gPool5p43_pool43_part_0407
    gPool5p43_pool43_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0410 : BasePool := (.node gPool5p43_pool43_part_0406
    gPool5p43_pool43_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0411 : BasePool := (.node gPool5p43_pool43_part_0403
    gPool5p43_pool43_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0412 : BasePool := (.node gPool5p43_pool43_part_0396
    gPool5p43_pool43_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0413 : BasePool := (.leaf ⟨((1945, 3470, 5210), (-6046,
    2455, 622), (-1622,
    -4990, 3929)), 4, 2, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0414 : BasePool := (.leaf ⟨((-3065, -5530, 1730), (-4474,
    1015, -4682), (3682,
    -3370, -4249)), 4, 2, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0415 : BasePool := (.node gPool5p43_pool43_part_0413
    gPool5p43_pool43_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0416 : BasePool := (.leaf ⟨((1367, 250, 6406), (-6410,
    -55,
    1370), (106,
    -6550, 233)), 4, 2, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0417 : BasePool := (.leaf ⟨((2105, 5770, 2290), (-6074,
    1415, 2018), (1282, -2770,
    5801)), 4, 2, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0418 : BasePool := (.node gPool5p43_pool43_part_0416
    gPool5p43_pool43_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0419 : BasePool := (.node gPool5p43_pool43_part_0415
    gPool5p43_pool43_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0420 : BasePool := (.leaf ⟨((-5977, 1570, -2186), (2690,
    3655, -4730), (86,
    -5210, -3977)), 4, 2, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0421 : BasePool := (.leaf ⟨((4919, -4310, 442), (-842,
    -295,
    6494), (-4250, -4930,
    -775)), 4, 2, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0422 : BasePool := (.node gPool5p43_pool43_part_0420
    gPool5p43_pool43_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0423 : BasePool := (.leaf ⟨((2585, -1730, 5770), (146,
    6295,
    1822), (-6022, -590,
    2521)), 4, 3, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0424 : BasePool := (.leaf ⟨((4615, 1430, 4430), (554,
    6025,
    -2522), (-4622, 2150, 4121)),
    4, 3, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0425 : BasePool := (.node gPool5p43_pool43_part_0423
    gPool5p43_pool43_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0426 : BasePool := (.node gPool5p43_pool43_part_0422
    gPool5p43_pool43_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0427 : BasePool := (.node gPool5p43_pool43_part_0419
    gPool5p43_pool43_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0428 : BasePool := (.leaf ⟨((-5689, 3250, 202), (898,
    1175,
    6386), (3130,
    5570, -1465)), 4, 3, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0429 : BasePool := (.leaf ⟨((-4345, -4670, 1510), (4174,
    -2455, 4418), (-2582,
    3890, 4601)), 4, 3, 20, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0430 : BasePool := (.node gPool5p43_pool43_part_0428
    gPool5p43_pool43_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0431 : BasePool := (.leaf ⟨((2855, 5830, 910), (-5866,
    2695,
    1138), (638,
    -1310, 6391)), 4, 3, 20, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0432 : BasePool := (.leaf ⟨((-6103, -2270, 754), (2350,
    -5305, 3050), (-446, 3110,
    5753)), 4, 3, 20, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0433 : BasePool := (.node gPool5p43_pool43_part_0431
    gPool5p43_pool43_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0434 : BasePool := (.node gPool5p43_pool43_part_0430
    gPool5p43_pool43_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0435 : BasePool := (.leaf ⟨((-2585, -5770, 1730), (-6022,
    2521, -590),
    (-146, -1822, -6295)), 4, 4, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0436 : BasePool := (.leaf ⟨((2297, 5854, -1850), (1346,
    1447, 6250), (5990,
    -2570, -695)), 4, 4, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0437 : BasePool := (.node gPool5p43_pool43_part_0435
    gPool5p43_pool43_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0438 : BasePool := (.leaf ⟨((-1111, 2098, -6110), (-4430,
    4265, 2270),
    (4702, 4514, 695)), 4, 4, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0439 : BasePool := (.leaf ⟨((5881, -2158, -1930), (-2770,
    -5465, -2330),
    (-842, 2906, -5815)), 4, 4, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0440 : BasePool := (.node gPool5p43_pool43_part_0438
    gPool5p43_pool43_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0441 : BasePool := (.node gPool5p43_pool43_part_0437
    gPool5p43_pool43_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0442 : BasePool := (.node gPool5p43_pool43_part_0434
    gPool5p43_pool43_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0443 : BasePool := (.node gPool5p43_pool43_part_0427
    gPool5p43_pool43_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0444 : BasePool := (.node gPool5p43_pool43_part_0412
    gPool5p43_pool43_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0445 : BasePool := (.leaf ⟨((-6103,
    754, -2270), (446, -5753, -3110), (-2350, -3050, 5305)), 4, 4, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0446 : BasePool := (.leaf ⟨((2855, 910,
    5830), (-638, -6391, 1310), (5866, -1138, -2695)), 4, 4, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0447 : BasePool := (.node gPool5p43_pool43_part_0445
    gPool5p43_pool43_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0448 : BasePool := (.leaf ⟨((-4345,
    1510, -4670), (2582, -4601, -3890), (-4174, -4418, 2455)), 4, 4, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0449 : BasePool := (.leaf ⟨((-6055,
    2290, 1030), (158, 3031, -5810), (-2506, -5342, -2855)), 4, 4, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0450 : BasePool := (.node gPool5p43_pool43_part_0448
    gPool5p43_pool43_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0451 : BasePool := (.node gPool5p43_pool43_part_0447
    gPool5p43_pool43_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0452 : BasePool := (.leaf ⟨((-4039, -3098, -4130),
    (-4570,
    4585, 1030), (2402, 3514, -4985)), 4, 4, 20, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0453 : BasePool := (.leaf ⟨((6215, 154, -2078), (470,
    6265,
    1870), (2030, -1922, 5929)), 4, 5, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0454 : BasePool := (.node gPool5p43_pool43_part_0452
    gPool5p43_pool43_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0455 : BasePool := (.leaf ⟨((-1225, -1922, -6146), (6350,
    679, -1478), (1070, -6230, 1735)), 4, 5, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0456 : BasePool := (.leaf ⟨((695,
    5482, 3526), (-790, -3449, 5518), (6470, -1010, 295)), 4, 5, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0457 : BasePool := (.node gPool5p43_pool43_part_0455
    gPool5p43_pool43_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0458 : BasePool := (.node gPool5p43_pool43_part_0454
    gPool5p43_pool43_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0459 : BasePool := (.node gPool5p43_pool43_part_0451
    gPool5p43_pool43_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0460 : BasePool := (.leaf ⟨((-2455, 3130, -5210), (1910,
    -4937, -3866), (-5770, -2966, 937)), 4, 5, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0461 : BasePool := (.leaf ⟨((-1015, -6014, -2402), (6430,
    -1225, 350), (-770, -2302, 6089)), 4, 5, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0462 : BasePool := (.node gPool5p43_pool43_part_0460
    gPool5p43_pool43_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0463 : BasePool := (.leaf ⟨((-4585, -3566, -3038),
    (-4670,
    3815, 2570), (370, 3962, -5209)), 4, 5, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0464 : BasePool := (.leaf ⟨((-3815, -4222, 3254), (-4130,
    4871, 1478), (-3370, -1190, -5495)), 4, 5, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0465 : BasePool := (.node gPool5p43_pool43_part_0463
    gPool5p43_pool43_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0466 : BasePool := (.node gPool5p43_pool43_part_0462
    gPool5p43_pool43_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0467 : BasePool := (.leaf ⟨((6025, -2434, -862), (-1070,
    -4345, 4790), (-2350, -4262, -4391)), 4, 5, 8,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0468 : BasePool := (.leaf ⟨((-1945, -3470, -5210), (3250,
    4103, -3946), (5350, -3754, 503)), 4, 5, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0469 : BasePool := (.node gPool5p43_pool43_part_0467
    gPool5p43_pool43_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0470 : BasePool := (.leaf ⟨((5305, -1030, 3710), (-3850,
    -1337, 5134), (-50, -6334, -1687)), 4, 5, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0471 : BasePool := (.leaf ⟨((-6055, 2374, -818), (-70,
    1975,
    6250), (2510, 5782, -1799)), 4, 5, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0472 : BasePool := (.node gPool5p43_pool43_part_0470
    gPool5p43_pool43_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0473 : BasePool := (.node gPool5p43_pool43_part_0469
    gPool5p43_pool43_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0474 : BasePool := (.node gPool5p43_pool43_part_0466
    gPool5p43_pool43_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0475 : BasePool := (.node gPool5p43_pool43_part_0459
    gPool5p43_pool43_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0476 : BasePool := (.leaf ⟨((-1895, -1030, -6190), (3670,
    5063, -1966), (5090, -4034,
    -887)), 4, 5, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0477 : BasePool := (.leaf ⟨((5495, -2330, 2710), (3370,
    5033, -2506), (-1190, 3494, 5417)),
    4, 5, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0478 : BasePool := (.node gPool5p43_pool43_part_0476
    gPool5p43_pool43_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0479 : BasePool := (.leaf ⟨((-695, -6334, 1538), (5230,
    -1465, -3670), (3890, 838, 5209)),
    4, 5, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0480 : BasePool := (.leaf ⟨((3305, 5350, -1850), (-4730,
    1433, -4306), (-3110, 3506, 4583)), 4, 5,
    18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0481 : BasePool := (.node gPool5p43_pool43_part_0479
    gPool5p43_pool43_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0482 : BasePool := (.node gPool5p43_pool43_part_0478
    gPool5p43_pool43_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0483 : BasePool := (.leaf ⟨((695, 3526, 5482), (6470,
    295,
    -1010), (-790, 5518, -3449)),
    4, 6, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0484 : BasePool := (.leaf ⟨((-1015, -2402, -6014), (-770,
    6089, -2302), (6430, 350, -1225)), 4, 6,
    2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0485 : BasePool := (.node gPool5p43_pool43_part_0483
    gPool5p43_pool43_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0486 : BasePool := (.leaf ⟨((-2455, -5210, 3130), (-5770,
    937, -2966), (1910, -3866, -4937)), 4,
    6, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0487 : BasePool := (.leaf ⟨((5305, 3710, -1030), (-50,
    -1687, -6334), (-3850, 5134, -1337)), 4, 6, 6,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0488 : BasePool := (.node gPool5p43_pool43_part_0486
    gPool5p43_pool43_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0489 : BasePool := (.node gPool5p43_pool43_part_0485
    gPool5p43_pool43_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0490 : BasePool := (.node gPool5p43_pool43_part_0482
    gPool5p43_pool43_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0491 : BasePool := (.leaf ⟨((6025, -862, -2434), (-2350,
    -4391, -4262), (-1070, 4790,
    -4345)), 4, 6, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0492 : BasePool := (.leaf ⟨((5095, -2878, 2954), (-2290,
    -5879, -1778), (3430, 350,
    -5575)), 4, 6, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0493 : BasePool := (.node gPool5p43_pool43_part_0491
    gPool5p43_pool43_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0494 : BasePool := (.leaf ⟨((-3305, 1850, -5350), (3110,
    -4583, -3506), (-4730,
    -4306, 1433)), 4, 6, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0495 : BasePool := (.leaf ⟨((-3815, -5326, 218), (5330,
    -3815, 70), (70, 218,
    6551)), 4, 6, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0496 : BasePool := (.node gPool5p43_pool43_part_0494
    gPool5p43_pool43_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0497 : BasePool := (.node gPool5p43_pool43_part_0493
    gPool5p43_pool43_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0498 : BasePool := (.leaf ⟨((-55, -6482, -974), (5390,
    -599,
    3682), (-3730,
    -770, 5335)), 4, 6, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0499 : BasePool := (.leaf ⟨((-695, 1538, -6334), (3890,
    5209, 838), (5230, -3670,
    -1465)), 4, 6, 20, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0500 : BasePool := (.node gPool5p43_pool43_part_0498
    gPool5p43_pool43_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0501 : BasePool := (.leaf ⟨((2185, 4370, 4370), (-6118,
    2185, 874), (-874, -4370,
    4807)), 4, 3, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0502 : BasePool := (.leaf ⟨((-2755, 5320, 2660), (5320,
    3515, -1520), (-2660, 1520, -5795)),
    3, 0, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0503 : BasePool := (.node gPool5p43_pool43_part_0501
    gPool5p43_pool43_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0504 : BasePool := (.node gPool5p43_pool43_part_0500
    gPool5p43_pool43_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0505 : BasePool := (.node gPool5p43_pool43_part_0497
    gPool5p43_pool43_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0506 : BasePool := (.node gPool5p43_pool43_part_0490
    gPool5p43_pool43_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0507 : BasePool := (.node gPool5p43_pool43_part_0475
    gPool5p43_pool43_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0508 : BasePool := (.node gPool5p43_pool43_part_0444
    gPool5p43_pool43_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0509 : BasePool := (.node gPool5p43_pool43_part_0381
    gPool5p43_pool43_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p43_pool43_part_0510 : BasePool := (.node gPool5p43_pool43_part_0254
    gPool5p43_pool43_part_0509)

/-- Generated certificate root. -/
noncomputable def pool43 : BasePool := gPool5p43_pool43_part_0510

theorem pool43_ok : poolValid 19 23 dirs19 dirs23 pool43 = true := by
  decide +kernel

end Sun273568.Quad.Geo5
