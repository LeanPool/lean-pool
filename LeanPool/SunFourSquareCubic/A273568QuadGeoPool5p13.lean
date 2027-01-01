/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable5

/-! # Quad Geo Pool5p13 -/

@[expose] public section

namespace Sun273568.Quad.Geo5
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool13` for the quad geo pool5p13 case. -/
noncomputable abbrev gPool5p13_pool13_part_0000 : BasePool := (.leaf ⟨((-4823, 4430, -286), (-4270,
    -4745, -1490), (-1214, -910, 6377)), 4, 3, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0001 : BasePool := (.leaf ⟨((1961, -3890, -4898), (898,
    5255,
    -3814), (6190, 470, 2105)), 4, 3, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0002 : BasePool := (.node gPool5p13_pool13_part_0000
    gPool5p13_pool13_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0003 : BasePool := (.leaf ⟨((6263, -50, -1934), (1490,
    -4055,
    4930), (-1234, -5150, -3863)), 4, 3, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0004 : BasePool := (.leaf ⟨((5095, 2030, 3590), (-3934,
    4105, 3262),
    (-1238, -4690, 4409)), 4, 3, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0005 : BasePool := (.node gPool5p13_pool13_part_0003
    gPool5p13_pool13_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0006 : BasePool := (.node gPool5p13_pool13_part_0002
    gPool5p13_pool13_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0007 : BasePool := (.leaf ⟨((-6329, -310, -1678), (1622,
    -3095, -5546), (-530, -5770, 3065)), 4, 3, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0008 : BasePool := (.leaf ⟨((-5447, -3250, -1654), (2270,
    -695,
    -6110), (2854, -5650, 1703)), 4, 3, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0009 : BasePool := (.node gPool5p13_pool13_part_0007
    gPool5p13_pool13_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0010 : BasePool := (.leaf ⟨((-6457, -770, 826), (-770,
    -505,
    -6490), (826, -6490, 407)), 4, 3, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0011 : BasePool := (.leaf ⟨((1639, -6190, -1402), (-2098,
    -1895, 5914),
    (-5990, -1030, -2455)), 4, 3, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0012 : BasePool := (.node gPool5p13_pool13_part_0010
    gPool5p13_pool13_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0013 : BasePool := (.node gPool5p13_pool13_part_0009
    gPool5p13_pool13_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0014 : BasePool := (.node gPool5p13_pool13_part_0006
    gPool5p13_pool13_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0015 : BasePool := (.leaf ⟨((5815, -1930, 2330),
    (2554, 425, -6022), (1622, 6250, 1129)), 4, 3, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0016 : BasePool := (.leaf ⟨((-4871, 4010, 1778), (3878,
    2695, 4546), (2050, 4430, -4375)), 4, 3, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0017 : BasePool := (.node gPool5p13_pool13_part_0015
    gPool5p13_pool13_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0018 : BasePool := (.leaf ⟨((-4345, 4570, -1790),
    (1594, 3575, 5258), (4642, 3050, -3481)), 4, 3, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0019 : BasePool := (.leaf ⟨((6055, -1630, 1910), (1214,
    6265, 1498), (-2198, -1030, 6089)), 4, 3, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0020 : BasePool := (.node gPool5p13_pool13_part_0018
    gPool5p13_pool13_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0021 : BasePool := (.node gPool5p13_pool13_part_0017
    gPool5p13_pool13_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0022 : BasePool := (.leaf ⟨((4087, -4270,
    2834), (-4690, -1655, 4270), (-2066, -4690, -4087)), 4, 3, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0023 : BasePool := (.leaf ⟨((5159, 3730,
    -1562), (-3262, 5335, 1966), (2390, -770, 6055)), 4, 3, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0024 : BasePool := (.node gPool5p13_pool13_part_0022
    gPool5p13_pool13_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0025 : BasePool := (.leaf ⟨((-5977,
    -170, 2686), (-170, -6505, -790), (2686, -790, 5927)), 4, 3, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0026 : BasePool := (.leaf ⟨((-1015, 5530,
    3370), (-4474, -3065, 3682), (4682, -1730, 4249)), 4, 3, 20, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0027 : BasePool := (.node gPool5p13_pool13_part_0025
    gPool5p13_pool13_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0028 : BasePool := (.node gPool5p13_pool13_part_0024
    gPool5p13_pool13_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0029 : BasePool := (.node gPool5p13_pool13_part_0021
    gPool5p13_pool13_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0030 : BasePool := (.node gPool5p13_pool13_part_0014
    gPool5p13_pool13_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0031 : BasePool := (.leaf ⟨((5945, 2050, -1850), (1010,
    2473, 5986), (2570, -5714, 1927)), 4, 6, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0032 : BasePool := (.leaf ⟨((3305, -5390, -1730), (5650,
    3017, 1394), (-350, -2194, 6167)), 4, 6, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0033 : BasePool := (.node gPool5p13_pool13_part_0031
    gPool5p13_pool13_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0034 : BasePool := (.leaf ⟨((-3415, -2918, 4774), (4970,
    -4151, 1018), (2570, 4150, 4375)), 4, 6, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0035 : BasePool := (.leaf ⟨((-3815, 3254, -4222), (-3370,
    -5495, -1190), (-4130, 1478, 4871)), 4, 6, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0036 : BasePool := (.node gPool5p13_pool13_part_0034
    gPool5p13_pool13_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0037 : BasePool := (.node gPool5p13_pool13_part_0033
    gPool5p13_pool13_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0038 : BasePool := (.leaf ⟨((-4585, -3038, -3566), (370,
    -5209, 3962), (-4670, 2570, 3815)), 4, 6, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0039 : BasePool := (.leaf ⟨((6295, -82, 1826), (-1790,
    1049,
    6218), (-370, -6470, 985)), 4, 6, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0040 : BasePool := (.node gPool5p13_pool13_part_0038
    gPool5p13_pool13_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0041 : BasePool := (.leaf ⟨((-5705, -2902, -1414), (-790,
    4039, -5102), (3130, -4270, -3865)), 4, 6, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0042 : BasePool := (.leaf ⟨((-4105, -4886, 1498), (-70,
    1975, 6250), (-5110, 3898, -1289)), 4, 6, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0043 : BasePool := (.node gPool5p13_pool13_part_0041
    gPool5p13_pool13_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0044 : BasePool := (.node gPool5p13_pool13_part_0040
    gPool5p13_pool13_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0045 : BasePool := (.node gPool5p13_pool13_part_0037
    gPool5p13_pool13_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0046 : BasePool := (.leaf ⟨((-6055, -818, 2374), (2510,
    -1799, 5782), (-70, 6250, 1975)), 4,
    6, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0047 : BasePool := (.leaf ⟨((-5305, -50, 3850), (3710,
    1687,
    5134), (-1030, 6334, -1337)), 4, 6, 10,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0048 : BasePool := (.node gPool5p13_pool13_part_0046
    gPool5p13_pool13_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0049 : BasePool := (.leaf ⟨((-4745, -2626, -3682), (4430,
    -1625, -4550), (910, -5782, 2951)), 4, 6,
    10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0050 : BasePool := (.leaf ⟨((6055, 2450, -550), (2290,
    -5977, -1414), (-1030, 1114, -6377)), 4, 6, 11,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0051 : BasePool := (.node gPool5p13_pool13_part_0049
    gPool5p13_pool13_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0052 : BasePool := (.node gPool5p13_pool13_part_0048
    gPool5p13_pool13_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0053 : BasePool := (.leaf ⟨((5095, 530, -4090), (3890,
    -2777, 4486), (-1370, -5914, -2473)),
    4, 6, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0054 : BasePool := (.leaf ⟨((5335, 3338, -1834), (-3130,
    5641, 1162), (2170, -70, 6185)), 4, 6, 19,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0055 : BasePool := (.node gPool5p13_pool13_part_0053
    gPool5p13_pool13_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0056 : BasePool := (.leaf ⟨((6265, 686, 1802), (-1870,
    3655,
    5110), (-470, -5398, 3689)), 4, 6, 19,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0057 : BasePool := (.leaf ⟨((5095, 1370, 3890), (-4090,
    2473, 4486), (-530, -5914, 2777)), 4, 6, 20,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0058 : BasePool := (.node gPool5p13_pool13_part_0056
    gPool5p13_pool13_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0059 : BasePool := (.node gPool5p13_pool13_part_0055
    gPool5p13_pool13_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0060 : BasePool := (.node gPool5p13_pool13_part_0052
    gPool5p13_pool13_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0061 : BasePool := (.node gPool5p13_pool13_part_0045
    gPool5p13_pool13_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0062 : BasePool := (.node gPool5p13_pool13_part_0030
    gPool5p13_pool13_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0063 : BasePool := (.leaf ⟨((-5865, 2070, -2070), (2070,
    -345,
    -6210), (-2070, -6210, -345)), 0, 0, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0064 : BasePool := (.leaf ⟨((1955, 5980, 1840), (5060,
    -2645, 3220),
    (3680, 460, -5405)), 4, 0, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0065 : BasePool := (.node gPool5p13_pool13_part_0063
    gPool5p13_pool13_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0066 : BasePool := (.leaf ⟨((-5405, 3680, -460), (1840,
    1955, -5980),
    (-3220, -5060, -2645)), 4, 0, 20, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0067 : BasePool := (.leaf ⟨((-5035, 380, -4180), (4180,
    1045, -4940), (380,
    -6460, -1045)), 1, 0, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0068 : BasePool := (.node gPool5p13_pool13_part_0066
    gPool5p13_pool13_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0069 : BasePool := (.node gPool5p13_pool13_part_0065
    gPool5p13_pool13_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0070 : BasePool := (.leaf ⟨((5605, -1520, -3040), (1520,
    6365,
    -380), (3040, -380, 5795)), 2, 0, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0071 : BasePool := (.leaf ⟨((-3325, -5320, 1900), (3800,
    -475, 5320),
    (-4180, 3800, 3325)), 2, 0, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0072 : BasePool := (.node gPool5p13_pool13_part_0070
    gPool5p13_pool13_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0073 : BasePool := (.leaf ⟨((-5035, -4180, -380), (380,
    -1045, 6460),
    (-4180, 4940, 1045)), 2, 0, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0074 : BasePool := (.leaf ⟨((-5175, -2070, 3450), (-414,
    5865, 2898), (-4002,
    2070, -4761)), 0, 2, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0075 : BasePool := (.node gPool5p13_pool13_part_0073
    gPool5p13_pool13_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0076 : BasePool := (.node gPool5p13_pool13_part_0072
    gPool5p13_pool13_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0077 : BasePool := (.node gPool5p13_pool13_part_0069
    gPool5p13_pool13_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0078 : BasePool := (.leaf ⟨((-5175, 1518, -3726), (3450,
    -1449, -5382), (-2070, -6210, 345)), 0, 5, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0079 : BasePool := (.leaf ⟨((5605, -3040, 1520), (3040,
    5795,
    380), (-1520, 380, 6365)), 4, 0, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0080 : BasePool := (.node gPool5p13_pool13_part_0078
    gPool5p13_pool13_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0081 : BasePool := (.leaf ⟨((-5529, 3078, -1710), (-3078,
    -2679,
    5130), (1710, 5130, 3705)), 0, 1, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0082 : BasePool := (.leaf ⟨((3591, -3762, 3990), (-1938,
    3591, 5130),
    (-5130, -3990, 855)), 0, 1, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0083 : BasePool := (.node gPool5p13_pool13_part_0081
    gPool5p13_pool13_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0084 : BasePool := (.node gPool5p13_pool13_part_0080
    gPool5p13_pool13_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0085 : BasePool := (.leaf ⟨((-1881, -6270, -342), (-1710,
    855,
    -6270), (6042, -1710, -1881)), 0, 3, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0086 : BasePool := (.leaf ⟨((855, 3990, 5130), (5130,
    -3591,
    1938),
    (3990, 3762, -3591)), 0, 6, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0087 : BasePool := (.node gPool5p13_pool13_part_0085
    gPool5p13_pool13_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0088 : BasePool := (.leaf ⟨((4503, -1710, 4446), (4446,
    3705, -3078),
    (-1710, 5130, 3705)), 0, 3, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0089 : BasePool := (.leaf ⟨((5445, 3600, -600), (-3600,
    5475, 180), (600, 180,
    6525)), 0, 0, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0090 : BasePool := (.node gPool5p13_pool13_part_0088
    gPool5p13_pool13_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0091 : BasePool := (.node gPool5p13_pool13_part_0087
    gPool5p13_pool13_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0092 : BasePool := (.node gPool5p13_pool13_part_0084
    gPool5p13_pool13_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0093 : BasePool := (.node gPool5p13_pool13_part_0077
    gPool5p13_pool13_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0094 : BasePool := (.leaf ⟨((4395, 3060, -3780), (3780,
    -5355, 60), (-3060, -2220, -5355)), 0, 0, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0095 : BasePool := (.leaf ⟨((2645, 3220, 5060), (4508,
    -4715,
    644), (3956, 3220, -4117)), 3, 2, 20, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0096 : BasePool := (.node gPool5p13_pool13_part_0094
    gPool5p13_pool13_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0097 : BasePool := (.leaf ⟨((5405, -1472, 3404), (-3680,
    -2875,
    4600), (460, -5704, -3197)), 3, 5, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0098 : BasePool := (.leaf ⟨((-3611, -5152, 1840), (-5152,
    2461, -3220),
    (1840, -3220, -5405)), 3, 4, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0099 : BasePool := (.node gPool5p13_pool13_part_0097
    gPool5p13_pool13_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0100 : BasePool := (.node gPool5p13_pool13_part_0096
    gPool5p13_pool13_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0101 : BasePool := (.leaf ⟨((-1955, 3680, -5060), (-3680,
    3611, 4048), (5060, 4048, 989)), 3, 5, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0102 : BasePool := (.leaf ⟨((805, -5704, -3128), (-6440,
    -253,
    -1196), (920, 3220, -5635)), 3, 6, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0103 : BasePool := (.node gPool5p13_pool13_part_0101
    gPool5p13_pool13_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0104 : BasePool := (.leaf ⟨((2645, -3220, 5060), (-4508,
    -4715,
    -644), (3956, -3220, -4117)), 1, 2, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0105 : BasePool := (.leaf ⟨((1219, 5980, 2392), (5980,
    -1955, 1840),
    (2392, 1840, -5819)), 1, 2, 19, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0106 : BasePool := (.node gPool5p13_pool13_part_0104
    gPool5p13_pool13_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0107 : BasePool := (.node gPool5p13_pool13_part_0103
    gPool5p13_pool13_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0108 : BasePool := (.node gPool5p13_pool13_part_0100
    gPool5p13_pool13_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0109 : BasePool := (.leaf ⟨((5405, -3680, -460),
    (-3680, -5221, -1472), (460, 1472, -6371)), 3, 6, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0110 : BasePool := (.leaf ⟨((805, 920, 6440), (3128,
    5635, -1196), (-5704, 3220, 253)), 4, 2, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0111 : BasePool := (.node gPool5p13_pool13_part_0109
    gPool5p13_pool13_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0112 : BasePool := (.leaf ⟨((-2875, 184, -5888), (-4600,
    -4163, 2116), (-3680, 5060, 1955)), 4, 5, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0113 : BasePool := (.leaf ⟨((5957, 2024, -1840), (920,
    -5635,
    -3220), (-2576, 2668, -5405)), 1, 4, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0114 : BasePool := (.node gPool5p13_pool13_part_0112
    gPool5p13_pool13_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0115 : BasePool := (.node gPool5p13_pool13_part_0111
    gPool5p13_pool13_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0116 : BasePool := (.leaf ⟨((5405, -1840, -3220),
    (2576, 5957, 920), (2668, -2024, 5635)), 1, 4, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0117 : BasePool := (.leaf ⟨((-6371, -1472, 460), (1472,
    -5221, 3680), (-460, 3680, 5405)), 1, 4, 19, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0118 : BasePool := (.node gPool5p13_pool13_part_0116
    gPool5p13_pool13_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0119 : BasePool := (.leaf ⟨((-3611, 3680, -4048),
    (-3680, 1955, 5060), (4048, 5060, 989)), 4, 2, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0120 : BasePool := (.leaf ⟨((-6187, 2116, 460), (460,
    2645,
    -5980), (-2116, -5612, -2645)), 4, 4, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0121 : BasePool := (.node gPool5p13_pool13_part_0119
    gPool5p13_pool13_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0122 : BasePool := (.node gPool5p13_pool13_part_0118
    gPool5p13_pool13_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0123 : BasePool := (.node gPool5p13_pool13_part_0115
    gPool5p13_pool13_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0124 : BasePool := (.node gPool5p13_pool13_part_0108
    gPool5p13_pool13_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0125 : BasePool := (.node gPool5p13_pool13_part_0093
    gPool5p13_pool13_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0126 : BasePool := (.node gPool5p13_pool13_part_0062
    gPool5p13_pool13_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0127 : BasePool := (.leaf ⟨((5957, -2576, -920), (1840,
    5405, -3220), (2024, 2668, 5635)), 4, 4, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0128 : BasePool := (.leaf ⟨((3045, -720, 5760), (5040,
    3555,
    -2220), (-2880, 5460, 2205)), 0, 0, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0129 : BasePool := (.node gPool5p13_pool13_part_0127
    gPool5p13_pool13_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0130 : BasePool := (.leaf ⟨((2645, 460, 5980), (2116,
    -6187,
    -460), (5612, 2116, -2645)), 4, 1, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0131 : BasePool := (.leaf ⟨((-299,
    -2668, -5980), (-6532, -299, 460), (-460, 5980, -2645)), 4, 4, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0132 : BasePool := (.node gPool5p13_pool13_part_0130
    gPool5p13_pool13_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0133 : BasePool := (.node gPool5p13_pool13_part_0129
    gPool5p13_pool13_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0134 : BasePool := (.leaf ⟨((-3197, -5704, -460), (4600,
    -2875, 3680), (-3404, 1472, 5405)), 4, 4, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0135 : BasePool := (.leaf ⟨((3285, 5580, 1020), (-5220,
    3435, -1980), (-2220, 180, 6165)), 0, 0, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0136 : BasePool := (.node gPool5p13_pool13_part_0134
    gPool5p13_pool13_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0137 : BasePool := (.leaf ⟨((5405, -460, 3680), (3404,
    3197,
    -4600), (-1472, 5704, 2875)), 1, 1, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0138 : BasePool := (.leaf ⟨((2205,
    5580, -2640), (-5940, 1155, -2520), (-1680, 3240, 5445)), 0, 0, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0139 : BasePool := (.node gPool5p13_pool13_part_0137
    gPool5p13_pool13_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0140 : BasePool := (.node gPool5p13_pool13_part_0136
    gPool5p13_pool13_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0141 : BasePool := (.node gPool5p13_pool13_part_0133
    gPool5p13_pool13_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0142 : BasePool := (.leaf ⟨((3645, -3240, 4380), (1080,
    5595, 3240), (-5340, -1080, 3645)), 0, 0, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0143 : BasePool := (.leaf ⟨((-4163, 4600, -2116), (-184,
    -2875, -5888), (-5060, -3680, 1955)), 2, 3, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0144 : BasePool := (.node gPool5p13_pool13_part_0142
    gPool5p13_pool13_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0145 : BasePool := (.leaf ⟨((-3325, -4180, 3800), (5396,
    -1045, 3572), (-1672, 4940, 3971)), 1, 3, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0146 : BasePool := (.leaf ⟨((-1045, -6460, 380), (-380,
    -323, -6536), (6460, -1064, -323)), 1, 6, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0147 : BasePool := (.node gPool5p13_pool13_part_0145
    gPool5p13_pool13_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0148 : BasePool := (.node gPool5p13_pool13_part_0144
    gPool5p13_pool13_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0149 : BasePool := (.leaf ⟨((-3325, -5548, 1064), (1900,
    -2261, -5852), (5320, -2660, 2755)), 1, 6, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0150 : BasePool := (.leaf ⟨((6525, 600, 180), (-600,
    5445,
    3600), (180, -3600, 5475)), 0, 0, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0151 : BasePool := (.node gPool5p13_pool13_part_0149
    gPool5p13_pool13_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0152 : BasePool := (.leaf ⟨((-3285, -5220, 2220), (5580,
    -3435, 180), (1020, 1980, 6165)), 0, 0, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0153 : BasePool := (.leaf ⟨((989,
    5060, 4048), (-5060, -1955, 3680), (4048, -3680, 3611)), 2, 3, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0154 : BasePool := (.node gPool5p13_pool13_part_0152
    gPool5p13_pool13_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0155 : BasePool := (.node gPool5p13_pool13_part_0151
    gPool5p13_pool13_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0156 : BasePool := (.node gPool5p13_pool13_part_0148
    gPool5p13_pool13_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0157 : BasePool := (.node gPool5p13_pool13_part_0141
    gPool5p13_pool13_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0158 : BasePool := (.leaf ⟨((-4541, 2812, 3800), (-380,
    5035, -4180), (-4712, -3116, -3325)), 2, 1, 0,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0159 : BasePool := (.leaf ⟨((3971, 3572, -3800), (4940,
    -1045, 4180), (1672, -5396, -3325)), 2, 4, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0160 : BasePool := (.node gPool5p13_pool13_part_0158
    gPool5p13_pool13_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0161 : BasePool := (.leaf ⟨((2235, -720, 6120), (720,
    -6435,
    -1020), (6120, 1020, -2115)), 0, 0, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0162 : BasePool := (.leaf ⟨((2205, 5940, -1680), (-5580,
    1155, -3240), (-2640, 2520, 5445)), 0, 0, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0163 : BasePool := (.node gPool5p13_pool13_part_0161
    gPool5p13_pool13_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0164 : BasePool := (.node gPool5p13_pool13_part_0160
    gPool5p13_pool13_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0165 : BasePool := (.leaf ⟨((4117, 3220, -3956), (644,
    4715,
    4508), (5060, -3220, 2645)), 1, 3, 18,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0166 : BasePool := (.leaf ⟨((-5795, 3040, -380), (2128,
    4579, 4180), (2204, 3572, -5035)), 1, 1, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0167 : BasePool := (.node gPool5p13_pool13_part_0165
    gPool5p13_pool13_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0168 : BasePool := (.leaf ⟨((-5605, -3040, 1520), (3040,
    -3173, 4864), (-1520, 4864, 4123)), 1, 6, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0169 : BasePool := (.leaf ⟨((-6251, 532, -1900), (-1900,
    -3325, 5320), (-532, 5624, 3325)), 2, 1, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0170 : BasePool := (.node gPool5p13_pool13_part_0168
    gPool5p13_pool13_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0171 : BasePool := (.node gPool5p13_pool13_part_0167
    gPool5p13_pool13_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0172 : BasePool := (.node gPool5p13_pool13_part_0164
    gPool5p13_pool13_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0173 : BasePool := (.leaf ⟨((2603, 380, 6004), (2660,
    5795,
    -1520), (-5396, 3040, 2147)), 2,
    2, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0174 : BasePool := (.leaf ⟨((-931, -6460, -608), (-6308,
    1045, -1444), (1520, 380, -6365)), 2, 2, 0,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0175 : BasePool := (.node gPool5p13_pool13_part_0173
    gPool5p13_pool13_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0176 : BasePool := (.leaf ⟨((-6435, 1020, -720), (-1020,
    -2115, 6120), (720, 6120, 2235)), 0, 0, 7,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0177 : BasePool := (.leaf ⟨((-3325, 3800, -4180), (4712,
    4541, 380), (3116, -2812, -5035)), 1, 1, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0178 : BasePool := (.node gPool5p13_pool13_part_0176
    gPool5p13_pool13_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0179 : BasePool := (.node gPool5p13_pool13_part_0175
    gPool5p13_pool13_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0180 : BasePool := (.leaf ⟨((-5605, 608, 3344), (3040,
    3781,
    4408), (-1520, 5320, -3515)), 1, 5, 0,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0181 : BasePool := (.leaf ⟨((-3325, 1064, -5548), (5320,
    2755, -2660), (1900, -5852, -2261)), 1, 5, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0182 : BasePool := (.node gPool5p13_pool13_part_0180
    gPool5p13_pool13_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0183 : BasePool := (.leaf ⟨((-6365, 988, -1216), (-380,
    -5909, -2812), (-1520, -2660, 5795)), 2, 5, 0,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0184 : BasePool := (.leaf ⟨((475, -152, 6536), (3800,
    5339,
    -152), (-5320, 3800, 475)), 2, 6, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0185 : BasePool := (.node gPool5p13_pool13_part_0183
    gPool5p13_pool13_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0186 : BasePool := (.node gPool5p13_pool13_part_0182
    gPool5p13_pool13_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0187 : BasePool := (.node gPool5p13_pool13_part_0179
    gPool5p13_pool13_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0188 : BasePool := (.node gPool5p13_pool13_part_0172
    gPool5p13_pool13_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0189 : BasePool := (.node gPool5p13_pool13_part_0157
    gPool5p13_pool13_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0190 : BasePool := (.leaf ⟨((3781, -4408, 3040), (5320,
    3515, -1520), (-608,
    3344, 5605)), 3, 4, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0191 : BasePool := (.leaf ⟨((3645, 4380, 3240), (-5340,
    3645, 1080), (-1080, -3240,
    5595)), 0, 0, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0192 : BasePool := (.node gPool5p13_pool13_part_0190
    gPool5p13_pool13_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0193 : BasePool := (.leaf ⟨((2205, -2220, 5760), (-5460,
    -3555, 720), (2880, -5040,
    -3045)), 0, 0, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0194 : BasePool := (.leaf ⟨((-6251, 1900, 532), (-532,
    -3325, 5624), (1900, 5320, 3325)),
    1, 2, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0195 : BasePool := (.node gPool5p13_pool13_part_0193
    gPool5p13_pool13_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0196 : BasePool := (.node gPool5p13_pool13_part_0192
    gPool5p13_pool13_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0197 : BasePool := (.leaf ⟨((4123, -1520, 4864), (1520,
    -5605, -3040), (4864, 3040,
    -3173)), 1, 2, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0198 : BasePool := (.leaf ⟨((2603, 5396, 2660), (6004,
    -2147, -1520), (-380, 3040,
    -5795)), 1, 4, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0199 : BasePool := (.node gPool5p13_pool13_part_0197
    gPool5p13_pool13_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0200 : BasePool := (.leaf ⟨((-1045, -6460, -380), (-380,
    -323, 6536), (-6460,
    1064, -323)), 2, 5, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0201 : BasePool := (.leaf ⟨((5035, -3116, -2812), (-4180,
    -3325, -3800), (380, 4712,
    -4541)), 2, 6, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0202 : BasePool := (.node gPool5p13_pool13_part_0200
    gPool5p13_pool13_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0203 : BasePool := (.node gPool5p13_pool13_part_0199
    gPool5p13_pool13_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0204 : BasePool := (.node gPool5p13_pool13_part_0196
    gPool5p13_pool13_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0205 : BasePool := (.leaf ⟨((-3515, -5320, -1520), (1976,
    475,
    -6232), (5168, -3800, 1349)), 3, 2, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0206 : BasePool := (.leaf ⟨((-3325, -5624, 532), (-5320,
    3325, 1900),
    (-1900, 532, -6251)), 4, 6, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0207 : BasePool := (.node gPool5p13_pool13_part_0205
    gPool5p13_pool13_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0208 : BasePool := (.leaf ⟨((6525, -180, 600), (-180,
    5475,
    3600),
    (-600, -3600, 5445)), 0, 0, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0209 : BasePool := (.leaf ⟨((-3325, 1900, -5320), (-532,
    -6251, -1900),
    (-5624, -532, 3325)), 3, 1, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0210 : BasePool := (.node gPool5p13_pool13_part_0208
    gPool5p13_pool13_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0211 : BasePool := (.node gPool5p13_pool13_part_0207
    gPool5p13_pool13_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0212 : BasePool := (.leaf ⟨((-5605, -3344, 608), (1520,
    -3515,
    -5320), (3040, -4408, 3781)), 3, 5, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0213 : BasePool := (.leaf ⟨((3165, -4320, 3780), (4320,
    4635, 1680),
    (-3780, 1680, 5085)), 0, 0, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0214 : BasePool := (.node gPool5p13_pool13_part_0212
    gPool5p13_pool13_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0215 : BasePool := (.leaf ⟨((-2147, -1520, -6004),
    (-3040,
    5795,
    -380), (5396, 2660, -2603)), 2, 3, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0216 : BasePool := (.leaf ⟨((-5795, 2660, -1520), (380,
    -2603, -6004),
    (-3040, -5396, 2147)), 3, 5, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0217 : BasePool := (.node gPool5p13_pool13_part_0215
    gPool5p13_pool13_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0218 : BasePool := (.node gPool5p13_pool13_part_0214
    gPool5p13_pool13_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0219 : BasePool := (.node gPool5p13_pool13_part_0211
    gPool5p13_pool13_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0220 : BasePool := (.node gPool5p13_pool13_part_0204
    gPool5p13_pool13_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0221 : BasePool := (.leaf ⟨((985, 2830,
    5830), (4730, -4345, 1310), (4430, 4010, -2695)), 1, 0, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0222 : BasePool := (.leaf ⟨((-1735, -4030, -4870),
    (6230, -1945, -610), (-1070, -4790, 4345)), 1, 0, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0223 : BasePool := (.node gPool5p13_pool13_part_0221
    gPool5p13_pool13_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0224 : BasePool := (.leaf ⟨((1015, -770, 6430),
    (3370, -5495, -1190), (5530, 3490, -455)), 1, 0, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0225 : BasePool := (.leaf ⟨((-1625, -5570, -3050),
    (-4550, -1175, 4570), (-4430, 3250, -3575)), 1, 0, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0226 : BasePool := (.node gPool5p13_pool13_part_0224
    gPool5p13_pool13_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0227 : BasePool := (.node gPool5p13_pool13_part_0223
    gPool5p13_pool13_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0228 : BasePool := (.leaf ⟨((5575,
    3430, -350), (350, -1225, -6430), (-3430, 5450, -1225)), 1, 0, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0229 : BasePool := (.leaf ⟨((5495, -2710,
    2330), (3410, 5255, -1930), (-1070, 2830, 5815)), 1, 0, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0230 : BasePool := (.node gPool5p13_pool13_part_0228
    gPool5p13_pool13_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0231 : BasePool := (.leaf ⟨((-5945,
    2350, 1450), (-1850, -5945, 2050), (2050, 1450, 6055)), 1, 0, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0232 : BasePool := (.leaf ⟨((-3815, 1030,
    -5230), (4670, -2455, -3890), (-2570, -5990, 695)), 2, 0, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0233 : BasePool := (.node gPool5p13_pool13_part_0231
    gPool5p13_pool13_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0234 : BasePool := (.node gPool5p13_pool13_part_0230
    gPool5p13_pool13_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0235 : BasePool := (.node gPool5p13_pool13_part_0227
    gPool5p13_pool13_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0236 : BasePool := (.leaf ⟨((1015, 6430, 770), (5530,
    -455,
    -3490), (-3370, 1190, -5495)), 2, 0, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0237 : BasePool := (.leaf ⟨((-5095, -3430, 2290), (-530,
    -3065, -5770), (4090, -4670, 2105)), 2, 0, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0238 : BasePool := (.node gPool5p13_pool13_part_0236
    gPool5p13_pool13_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0239 : BasePool := (.leaf ⟨((-6025, 1070, 2350), (-2150,
    1225, -6070), (-1430, -6350, -775)), 2, 0, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0240 : BasePool := (.leaf ⟨((3865, 4270, -3130), (1930,
    -4745, -4090), (-4930, 1490, -4055)), 2, 0, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0241 : BasePool := (.node gPool5p13_pool13_part_0239
    gPool5p13_pool13_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0242 : BasePool := (.node gPool5p13_pool13_part_0238
    gPool5p13_pool13_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0243 : BasePool := (.leaf ⟨((-2455, -6070, 310), (2770,
    -1415, -5770), (5410, -2030, 3095)), 2, 0,
    13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0244 : BasePool := (.leaf ⟨((5255, -2830, 2710), (1930,
    5815, 2330), (-3410, -1070, 5495)), 2, 0, 13,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0245 : BasePool := (.node gPool5p13_pool13_part_0243
    gPool5p13_pool13_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0246 : BasePool := (.leaf ⟨((6295, -1790, -370), (1510,
    4345, 4670), (-1030, -4570, 4585)), 2, 0, 17,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0247 : BasePool := (.leaf ⟨((4745, 4310, -1370), (910,
    -2855, -5830), (-4430, 4030, -2665)), 2, 0, 17,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0248 : BasePool := (.node gPool5p13_pool13_part_0246
    gPool5p13_pool13_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0249 : BasePool := (.node gPool5p13_pool13_part_0245
    gPool5p13_pool13_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0250 : BasePool := (.node gPool5p13_pool13_part_0242
    gPool5p13_pool13_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0251 : BasePool := (.node gPool5p13_pool13_part_0235
    gPool5p13_pool13_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0252 : BasePool := (.node gPool5p13_pool13_part_0220
    gPool5p13_pool13_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0253 : BasePool := (.node gPool5p13_pool13_part_0189
    gPool5p13_pool13_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0254 : BasePool := (.node gPool5p13_pool13_part_0126
    gPool5p13_pool13_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0255 : BasePool := (.leaf ⟨((-6055, -2510, 70),
    (-2390, 5705, -2170), (770, -2030, -6185)), 4, 0, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0256 : BasePool := (.leaf ⟨((-3815, -1030, -5230),
    (-4670, -2455, 3890), (-2570, 5990, 695)), 4, 0, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0257 : BasePool := (.node gPool5p13_pool13_part_0255
    gPool5p13_pool13_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0258 : BasePool := (.leaf ⟨((-4615, -1430,
    -4430), (-4030, -1895, 4810), (-2330, 6110, 455)), 4, 0, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0259 : BasePool := (.leaf ⟨((5305, -3710,
    1030), (-3110, -3095, 4870), (-2270, -4430, -4265)), 1, 0, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0260 : BasePool := (.node gPool5p13_pool13_part_0258
    gPool5p13_pool13_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0261 : BasePool := (.node gPool5p13_pool13_part_0257
    gPool5p13_pool13_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0262 : BasePool := (.leaf ⟨((-2695, -5950, -550), (5450,
    -2695, 2450), (-2450, 550, 6055)), 1, 0, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0263 : BasePool := (.leaf ⟨((-5545, 770, 3410), (1430,
    -5335, 3530), (3190, 3730, 4345)), 1, 0, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0264 : BasePool := (.node gPool5p13_pool13_part_0262
    gPool5p13_pool13_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0265 : BasePool := (.leaf ⟨((1895, 5570, -2890), (3670,
    1465, 5230), (5090, -3130, -2695)), 1, 0, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0266 : BasePool := (.leaf ⟨((-6025, 1430, 2150), (-2350,
    -775, -6070), (-1070, -6350, 1225)), 1, 0, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0267 : BasePool := (.node gPool5p13_pool13_part_0265
    gPool5p13_pool13_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0268 : BasePool := (.node gPool5p13_pool13_part_0264
    gPool5p13_pool13_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0269 : BasePool := (.node gPool5p13_pool13_part_0261
    gPool5p13_pool13_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0270 : BasePool := (.leaf ⟨((-5305, 3050, -2350), (-50,
    -4055, -5150), (-3850, -4150, 3305)), 1, 0,
    13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0271 : BasePool := (.leaf ⟨((6185, -70, -2170), (-770,
    6055,
    -2390), (2030, 2510, 5705)), 1, 0, 16,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0272 : BasePool := (.node gPool5p13_pool13_part_0270
    gPool5p13_pool13_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0273 : BasePool := (.leaf ⟨((-5735, -530, 3130), (-170,
    6505, 790), (-3170, 610, -5705)), 1, 0, 20,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0274 : BasePool := (.leaf ⟨((3865, 4930, -1930), (3130,
    -4055, -4090), (-4270, 1490, -4745)), 2, 0, 3,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0275 : BasePool := (.node gPool5p13_pool13_part_0273
    gPool5p13_pool13_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0276 : BasePool := (.node gPool5p13_pool13_part_0272
    gPool5p13_pool13_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0277 : BasePool := (.leaf ⟨((-6215, 1570, 1370), (470,
    5255,
    -3890), (-2030, -3590, -5095)),
    2, 0, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0278 : BasePool := (.leaf ⟨((-1415, -2030, -6070), (5770,
    -3095, -310), (-2770, -5410, 2455)), 2,
    0, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0279 : BasePool := (.node gPool5p13_pool13_part_0277
    gPool5p13_pool13_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0280 : BasePool := (.leaf ⟨((-295, -4930, -4310), (4570,
    2935, -3670), (4690, -3170, 3305)),
    2, 0, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0281 : BasePool := (.leaf ⟨((55, 5770, 3110), (-3730,
    2585,
    -4730), (-5390, -1730, 3305)), 2, 0, 9,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0282 : BasePool := (.node gPool5p13_pool13_part_0280
    gPool5p13_pool13_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0283 : BasePool := (.node gPool5p13_pool13_part_0279
    gPool5p13_pool13_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0284 : BasePool := (.node gPool5p13_pool13_part_0276
    gPool5p13_pool13_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0285 : BasePool := (.node gPool5p13_pool13_part_0269
    gPool5p13_pool13_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0286 : BasePool := (.leaf ⟨((-6265, -1630, 1030), (-470,
    -2105, -6190),
    (1870, -5990, 1895)), 2, 0, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0287 : BasePool := (.leaf ⟨((2665, 5830, 1370), (4030,
    -2855, 4310), (4430,
    -910, -4745)), 2, 0, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0288 : BasePool := (.node gPool5p13_pool13_part_0286
    gPool5p13_pool13_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0289 : BasePool := (.leaf ⟨((695, 1850, 6250), (5650,
    -3305,
    350), (3250,
    5350, -1945)), 2, 0, 19, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0290 : BasePool := (.leaf ⟨((4375, 2050, 4430), (2570,
    -6025, 250), (4150, 1570,
    -4825)), 2, 0, 19, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0291 : BasePool := (.node gPool5p13_pool13_part_0289
    gPool5p13_pool13_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0292 : BasePool := (.node gPool5p13_pool13_part_0288
    gPool5p13_pool13_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0293 : BasePool := (.leaf ⟨((-5255, 2710, -2830), (3410,
    5495, -1070),
    (1930, -2330, -5815)), 2, 0, 19, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0294 : BasePool := (.leaf ⟨((505, 4510, 4730), (6490,
    -905,
    170), (770,
    4670, -4535)), 2, 0, 19, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0295 : BasePool := (.node gPool5p13_pool13_part_0293
    gPool5p13_pool13_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0296 : BasePool := (.leaf ⟨((-6295, 1210, 1370), (590,
    -3305, 5630), (1730,
    5530, 3065)), 3, 0, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0297 : BasePool := (.leaf ⟨((6295, 1370, 1210), (1730,
    -3065, -5530), (-590, 5630,
    -3305)), 3, 0, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0298 : BasePool := (.node gPool5p13_pool13_part_0296
    gPool5p13_pool13_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0299 : BasePool := (.node gPool5p13_pool13_part_0295
    gPool5p13_pool13_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0300 : BasePool := (.node gPool5p13_pool13_part_0292
    gPool5p13_pool13_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0301 : BasePool := (.leaf ⟨((-6295, 1030, -1510), (370,
    -4585,
    -4670), (-1790, -4570, 4345)), 3, 0, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0302 : BasePool := (.leaf ⟨((-6055, 1630, 1910), (1030,
    -2935,
    5770), (2290, 5630, 2455)), 3, 0, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0303 : BasePool := (.node gPool5p13_pool13_part_0301
    gPool5p13_pool13_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0304 : BasePool := (.leaf ⟨((3095, -3710, 4430), (3110,
    5305,
    2270), (-4870, 1030, 4265)), 3, 0, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0305 : BasePool := (.leaf ⟨((-6455, -490, -1030), (-1010,
    -295,
    6470), (-530, 6530, 215)), 4, 0, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0306 : BasePool := (.node gPool5p13_pool13_part_0304
    gPool5p13_pool13_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0307 : BasePool := (.node gPool5p13_pool13_part_0303
    gPool5p13_pool13_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0308 : BasePool := (.leaf ⟨((1895, 6190, 1030), (5990,
    -2105, 1630), (1870, 470, -6265)), 4, 0, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0309 : BasePool := (.leaf ⟨((6055, -1030, -2290), (1630,
    -2935,
    5630), (-1910, -5770, -2455)), 4, 0, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0310 : BasePool := (.node gPool5p13_pool13_part_0308
    gPool5p13_pool13_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0311 : BasePool := (.leaf ⟨((-3095, 2030, -5410), (-5770,
    -1415, 2770), (-310, 6070, 2455)), 4, 0, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0312 : BasePool := (.leaf ⟨((4375, 4430, -2050), (4150,
    -4825,
    -1570), (-2570, -250, -6025)), 4, 0, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0313 : BasePool := (.node gPool5p13_pool13_part_0311
    gPool5p13_pool13_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0314 : BasePool := (.node gPool5p13_pool13_part_0310
    gPool5p13_pool13_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0315 : BasePool := (.node gPool5p13_pool13_part_0307
    gPool5p13_pool13_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0316 : BasePool := (.node gPool5p13_pool13_part_0300
    gPool5p13_pool13_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0317 : BasePool := (.node gPool5p13_pool13_part_0285
    gPool5p13_pool13_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0318 : BasePool := (.leaf ⟨((-1415, -5770, -2770), (2030,
    -3095, 5410), (-6070, 310, 2455)), 4, 0, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0319 : BasePool := (.leaf ⟨((-1625, -3050, -5570),
    (-4430,
    -3575, 3250), (-4550, 4570, -1175)), 1, 0, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0320 : BasePool := (.node gPool5p13_pool13_part_0318
    gPool5p13_pool13_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0321 : BasePool := (.leaf ⟨((2455, 5410, 2770), (310,
    -3095,
    5770), (6070, -2030, -1415)), 1, 0, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0322 : BasePool := (.leaf ⟨((-5945, 2710, -530), (1010,
    3305, 5570), (2570, 4970, -3415)), 1, 0, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0323 : BasePool := (.node gPool5p13_pool13_part_0321
    gPool5p13_pool13_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0324 : BasePool := (.node gPool5p13_pool13_part_0320
    gPool5p13_pool13_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0325 : BasePool := (.leaf ⟨((2855, 5810, -1030), (-5210,
    1945, -3470), (-2770, 2330, 5465)), 1, 0, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0326 : BasePool := (.leaf ⟨((4345, -1790, 4570), (-1510,
    -6295, -1030), (4670, -370, -4585)), 1, 0, 20, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0327 : BasePool := (.node gPool5p13_pool13_part_0325
    gPool5p13_pool13_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0328 : BasePool := (.leaf ⟨((-6185, -770, 2030), (-70,
    -6055, -2510), (2170, -2390, 5705)), 2, 0, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0329 : BasePool := (.leaf ⟨((-3065, -530, -5770), (-3430,
    -5095, 2290), (-4670, 4090, 2105)), 2, 0, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0330 : BasePool := (.node gPool5p13_pool13_part_0328
    gPool5p13_pool13_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0331 : BasePool := (.node gPool5p13_pool13_part_0327
    gPool5p13_pool13_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0332 : BasePool := (.node gPool5p13_pool13_part_0324
    gPool5p13_pool13_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0333 : BasePool := (.leaf ⟨((5255, -1930, -3410), (-2830,
    -5815, -1070), (-2710, 2330, -5495)), 2,
    0, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0334 : BasePool := (.leaf ⟨((-6055, 1910, 1630), (2290,
    2455, 5630), (1030, 5770, -2935)), 2, 0, 14,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0335 : BasePool := (.node gPool5p13_pool13_part_0333
    gPool5p13_pool13_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0336 : BasePool := (.leaf ⟨((4825, 4150, -1570), (-4430,
    4375, -2050), (-250, 2570, 6025)), 2, 0,
    19, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0337 : BasePool := (.leaf ⟨((-1975, -1570, -6050), (6250,
    -425, -1930), (70, -6350, 1625)), 2, 0, 20,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0338 : BasePool := (.node gPool5p13_pool13_part_0336
    gPool5p13_pool13_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0339 : BasePool := (.node gPool5p13_pool13_part_0335
    gPool5p13_pool13_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0340 : BasePool := (.leaf ⟨((-5305, 3050, 2350), (-50,
    -4055, 5150), (3850, 4150, 3305)), 2,
    0, 20, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0341 : BasePool := (.leaf ⟨((-3815, -5230, 1030), (-2570,
    695, -5990), (4670, -3890, -2455)), 3, 0,
    3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0342 : BasePool := (.node gPool5p13_pool13_part_0340
    gPool5p13_pool13_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0343 : BasePool := (.leaf ⟨((-4745, -1930, 4090), (-4270,
    3865, -3130), (-1490, -4930, -4055)),
    3, 0, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0344 : BasePool := (.leaf ⟨((5945, -1850, -2050), (-2350,
    -5945, -1450), (-1450, 2050, -6055)), 3,
    0, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0345 : BasePool := (.node gPool5p13_pool13_part_0343
    gPool5p13_pool13_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0346 : BasePool := (.node gPool5p13_pool13_part_0342
    gPool5p13_pool13_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0347 : BasePool := (.node gPool5p13_pool13_part_0339
    gPool5p13_pool13_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0348 : BasePool := (.node gPool5p13_pool13_part_0332
    gPool5p13_pool13_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0349 : BasePool := (.leaf ⟨((5305, 3710, 1030), (3110,
    -3095, -4870),
    (-2270, 4430, -4265)), 3, 0, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0350 : BasePool := (.leaf ⟨((-6215, 1370, 1570), (-2030,
    -5095, -3590),
    (470, -3890, 5255)), 3, 0, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0351 : BasePool := (.node gPool5p13_pool13_part_0349
    gPool5p13_pool13_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0352 : BasePool := (.leaf ⟨((6505, -610, -530), (-790,
    -5705, -3130),
    (-170, 3170, -5735)), 3, 0, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0353 : BasePool := (.leaf ⟨((905, 4030, 5090), (1030,
    4985,
    -4130), (-6410,
    1370, 55)), 3, 0, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0354 : BasePool := (.node gPool5p13_pool13_part_0352
    gPool5p13_pool13_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0355 : BasePool := (.node gPool5p13_pool13_part_0351
    gPool5p13_pool13_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0356 : BasePool := (.leaf ⟨((4745, -1370, 4310), (-4430,
    -2665, 4030),
    (910, -5830, -2855)), 3, 0, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0357 : BasePool := (.leaf ⟨((-3065, -3430, -4670), (-530,
    -5095, 4090),
    (-5770, 2290, 2105)), 3, 0, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0358 : BasePool := (.node gPool5p13_pool13_part_0356
    gPool5p13_pool13_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0359 : BasePool := (.leaf ⟨((4535, -770, 4670), (4730,
    505,
    -4510),
    (170, 6490, 905)), 3, 0, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0360 : BasePool := (.leaf ⟨((775, 4250, 4930), (-4930,
    3625,
    -2350), (-4250,
    -3430, 3625)), 3, 0, 19, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0361 : BasePool := (.node gPool5p13_pool13_part_0359
    gPool5p13_pool13_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0362 : BasePool := (.node gPool5p13_pool13_part_0358
    gPool5p13_pool13_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0363 : BasePool := (.node gPool5p13_pool13_part_0355
    gPool5p13_pool13_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0364 : BasePool := (.leaf ⟨((-5575, -350, 3430), (3430,
    -1225, 5450), (350, 6430, 1225)), 4, 0, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0365 : BasePool := (.leaf ⟨((-5095, 2290, 3430), (4090,
    2105,
    4670), (530, 5770, -3065)), 4, 0, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0366 : BasePool := (.node gPool5p13_pool13_part_0364
    gPool5p13_pool13_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0367 : BasePool := (.leaf ⟨((5255, -470, -3890), (-1570,
    -6215,
    -1370), (-3590, 2030, -5095)), 4, 0, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0368 : BasePool := (.leaf ⟨((-6215, 2030, 470), (1370,
    5095,
    -3890), (-1570, -3590, -5255)), 4, 0, 19, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0369 : BasePool := (.node gPool5p13_pool13_part_0367
    gPool5p13_pool13_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0370 : BasePool := (.node gPool5p13_pool13_part_0366
    gPool5p13_pool13_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0371 : BasePool := (.leaf ⟨((4779, 972, 4380),
    (3828, -4221, -3240), (2340, 4920, -3645)), 0, 1, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0372 : BasePool := (.leaf ⟨((2787, 2016, 5580), (3600,
    -5475, 180), (4716, 2988, -3435)), 0, 1, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0373 : BasePool := (.node gPool5p13_pool13_part_0371
    gPool5p13_pool13_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0374 : BasePool := (.leaf ⟨((5931, -1692, -2220), (-708,
    4131, -5040), (2700, 4800, 3555)), 0, 1, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0375 : BasePool := (.leaf ⟨((6237, -1884, -720), (1980,
    6165,
    1020), (384, -1188, 6435)), 0, 1, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0376 : BasePool := (.node gPool5p13_pool13_part_0374
    gPool5p13_pool13_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0377 : BasePool := (.node gPool5p13_pool13_part_0373
    gPool5p13_pool13_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0378 : BasePool := (.node gPool5p13_pool13_part_0370
    gPool5p13_pool13_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0379 : BasePool := (.node gPool5p13_pool13_part_0363
    gPool5p13_pool13_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0380 : BasePool := (.node gPool5p13_pool13_part_0348
    gPool5p13_pool13_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0381 : BasePool := (.node gPool5p13_pool13_part_0317
    gPool5p13_pool13_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0382 : BasePool := (.leaf ⟨((2709, -588, 5940), (2412,
    -5859, -1680), (5460, 2880, -2205)), 0, 1, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0383 : BasePool := (.leaf ⟨((765, 6420, -1080), (3564,
    -1323, -5340), (-5448, 36, -3645)), 0, 1, 19, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0384 : BasePool := (.node gPool5p13_pool13_part_0382
    gPool5p13_pool13_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0385 : BasePool := (.leaf ⟨((1251, 2640, 5868), (-5760,
    -2205, 2220), (2868, -5580, 1899)), 0, 2, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0386 : BasePool := (.leaf ⟨((3771,
    -600, 5328), (-3240, -5445, 1680), (4272, -3600, -3429)), 0, 2, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0387 : BasePool := (.node gPool5p13_pool13_part_0385
    gPool5p13_pool13_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0388 : BasePool := (.node gPool5p13_pool13_part_0384
    gPool5p13_pool13_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0389 : BasePool := (.leaf ⟨((5157, -1800, -3624), (2424,
    6075, 432), (3240, -1680, 5445)), 0, 2, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0390 : BasePool := (.leaf ⟨((-1155, -2520, -5940), (6408,
    -1155, -756), (-756, -5940, 2667)), 0, 2, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0391 : BasePool := (.node gPool5p13_pool13_part_0389
    gPool5p13_pool13_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0392 : BasePool := (.leaf ⟨((765, 6120, 2220), (-4488,
    2115,
    -4284), (-4716, -1020, 4437)), 0, 2, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0393 : BasePool := (.leaf ⟨((5355, -3060, 2220), (-2220,
    -5661, -2448), (3060, 1248, -5661)), 0, 5, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0394 : BasePool := (.node gPool5p13_pool13_part_0392
    gPool5p13_pool13_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0395 : BasePool := (.node gPool5p13_pool13_part_0391
    gPool5p13_pool13_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0396 : BasePool := (.node gPool5p13_pool13_part_0388
    gPool5p13_pool13_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0397 : BasePool := (.leaf ⟨((-5475, -2988, 2016), (180,
    3435, 5580), (-3600, 4716, -2787)), 0, 5,
    14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0398 : BasePool := (.leaf ⟨((-6165, -1668, 1476), (1980,
    -2115, 5880), (-1020, 5976, 2493)), 0, 5, 18,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0399 : BasePool := (.node gPool5p13_pool13_part_0397
    gPool5p13_pool13_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0400 : BasePool := (.leaf ⟨((405, 5124, 4068), (4860,
    2493,
    -3624), (-4380, 3240, -3645)), 0, 6, 7,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0401 : BasePool := (.leaf ⟨((3045, -4032, 4176), (-2880,
    3045, 5040), (-5040, -4176, -357)), 0, 6, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0402 : BasePool := (.node gPool5p13_pool13_part_0400
    gPool5p13_pool13_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0403 : BasePool := (.node gPool5p13_pool13_part_0399
    gPool5p13_pool13_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0404 : BasePool := (.leaf ⟨((-3645, -1560, -5220), (1080,
    5949, -2532), (5340, -2268, -3051)), 0,
    6, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0405 : BasePool := (.leaf ⟨((6185, -2170, -70), (2030,
    5705,
    2510), (-770, -2390, 6055)), 1, 0, 19,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0406 : BasePool := (.node gPool5p13_pool13_part_0404
    gPool5p13_pool13_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0407 : BasePool := (.leaf ⟨((-2935, -1030, -5770),
    (-1630,
    -6055, 1910), (-5630, 2290, 2455)), 1, 0,
    19, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0408 : BasePool := (.leaf ⟨((1465, 3670, 5230), (5570,
    1895,
    -2890), (-3130, 5090, -2695)), 1, 0, 19,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0409 : BasePool := (.node gPool5p13_pool13_part_0407
    gPool5p13_pool13_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0410 : BasePool := (.node gPool5p13_pool13_part_0406
    gPool5p13_pool13_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0411 : BasePool := (.node gPool5p13_pool13_part_0403
    gPool5p13_pool13_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0412 : BasePool := (.node gPool5p13_pool13_part_0396
    gPool5p13_pool13_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0413 : BasePool := (.leaf ⟨((1945, 6250, 350), (3250,
    -695,
    -5650), (-5350,
    1850, -3305)), 2, 0, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0414 : BasePool := (.leaf ⟨((4585, 4570, -1030), (-4670,
    4345, -1510), (-370, 1790,
    6295)), 2, 0, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0415 : BasePool := (.node gPool5p13_pool13_part_0413
    gPool5p13_pool13_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0416 : BasePool := (.leaf ⟨((-6025, -250, -2570), (1570,
    4825, -4150), (2050,
    -4430, -4375)), 2, 0, 19, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0417 : BasePool := (.leaf ⟨((3815, 5330, 70), (-3370,
    2345,
    5110), (4130, -3010,
    4105)), 2, 0, 20, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0418 : BasePool := (.node gPool5p13_pool13_part_0416
    gPool5p13_pool13_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0419 : BasePool := (.node gPool5p13_pool13_part_0415
    gPool5p13_pool13_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0420 : BasePool := (.leaf ⟨((-4265, 2270, -4430), (-1030,
    5305, 3710),
    (4870, 3110, -3095)), 3, 0, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0421 : BasePool := (.leaf ⟨((4985, 4030, 1370), (-1030,
    -905, 6410), (4130,
    -5090, -55)), 3, 0, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0422 : BasePool := (.node gPool5p13_pool13_part_0420
    gPool5p13_pool13_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0423 : BasePool := (.leaf ⟨((455, 4810, 4430), (6110,
    -1895,
    1430), (2330,
    4030, -4615)), 3, 0, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0424 : BasePool := (.leaf ⟨((3575, 4570, 3050), (-3250,
    -1175, 5570), (4430, -4550,
    1625)), 3, 0, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0425 : BasePool := (.node gPool5p13_pool13_part_0423
    gPool5p13_pool13_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0426 : BasePool := (.node gPool5p13_pool13_part_0422
    gPool5p13_pool13_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0427 : BasePool := (.node gPool5p13_pool13_part_0419
    gPool5p13_pool13_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0428 : BasePool := (.leaf ⟨((-3065, -5770, 530), (-4670,
    2105,
    -4090), (3430, -2290, -5095)), 4, 0, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0429 : BasePool := (.leaf ⟨((-4105, -2030, 4690), (4970,
    -185, 4270),
    (-1190, 6230, 1655)), 4, 0, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0430 : BasePool := (.node gPool5p13_pool13_part_0428
    gPool5p13_pool13_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0431 : BasePool := (.leaf ⟨((-6295, -590, -1730), (-1210,
    -3305,
    5530), (-1370, 5630, 3065)), 4, 0, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0432 : BasePool := (.leaf ⟨((2345, 3370, 5110), (-5330,
    3815, -70),
    (-3010, -4130, 4105)), 4, 0, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0433 : BasePool := (.node gPool5p13_pool13_part_0431
    gPool5p13_pool13_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0434 : BasePool := (.node gPool5p13_pool13_part_0430
    gPool5p13_pool13_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0435 : BasePool := (.leaf ⟨((-4779, 3828, -2340), (-972,
    -4221, -4920), (-4380, -3240, 3645)), 0, 1, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0436 : BasePool := (.leaf ⟨((-5949, 2268, -1560), (2532,
    3051, -5220), (-1080, -5340, -3645)), 0, 1, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0437 : BasePool := (.node gPool5p13_pool13_part_0435
    gPool5p13_pool13_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0438 : BasePool := (.leaf ⟨((6435, -720, 1020),
    (-384, -6237, -1980), (1188, 1884, -6165)), 0, 1, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0439 : BasePool := (.leaf ⟨((6435, -720, -1020), (-384,
    -6237, 1980), (-1188, -1884, -6165)), 0, 1, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0440 : BasePool := (.node gPool5p13_pool13_part_0438
    gPool5p13_pool13_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0441 : BasePool := (.node gPool5p13_pool13_part_0437
    gPool5p13_pool13_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0442 : BasePool := (.node gPool5p13_pool13_part_0434
    gPool5p13_pool13_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0443 : BasePool := (.node gPool5p13_pool13_part_0427
    gPool5p13_pool13_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0444 : BasePool := (.node gPool5p13_pool13_part_0412
    gPool5p13_pool13_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0445 : BasePool := (.leaf ⟨((-6075, 1800, 1680), (2424,
    5157, 3240), (-432, 3624, -5445)), 0, 1, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0446 : BasePool := (.leaf ⟨((1155, 5940, 2520), (756,
    -2667,
    5940), (6408, -756, -1155)), 0, 1, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0447 : BasePool := (.node gPool5p13_pool13_part_0445
    gPool5p13_pool13_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0448 : BasePool := (.leaf ⟨((4395, 4860, 180), (3996,
    -3747,
    3600), (2772, -2304, -5475)), 0, 1, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0449 : BasePool := (.leaf ⟨((1923, 5364, 3240), (180,
    -3435,
    5580), (6264, -1548, -1155)), 0, 1, 19, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0450 : BasePool := (.node gPool5p13_pool13_part_0448
    gPool5p13_pool13_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0451 : BasePool := (.node gPool5p13_pool13_part_0447
    gPool5p13_pool13_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0452 : BasePool := (.leaf ⟨((3267, 4920, -2844), (1944,
    2115, 5892), (5340, -3780, -405)), 0, 2, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0453 : BasePool := (.leaf ⟨((5283, 1020, 3744), (-2844,
    -3285, 4908), (2640, -5580, -2205)), 0, 2, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0454 : BasePool := (.node gPool5p13_pool13_part_0452
    gPool5p13_pool13_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0455 : BasePool := (.leaf ⟨((5787, -2640, -1584), (-1584,
    -5445, 3288), (-2640, -2520, -5445)), 0, 2, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0456 : BasePool := (.leaf ⟨((4059, 600, 5112), (-2520,
    -5445, 2640), (4488, -3600, -3141)), 0, 2, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0457 : BasePool := (.node gPool5p13_pool13_part_0455
    gPool5p13_pool13_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0458 : BasePool := (.node gPool5p13_pool13_part_0454
    gPool5p13_pool13_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0459 : BasePool := (.node gPool5p13_pool13_part_0451
    gPool5p13_pool13_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0460 : BasePool := (.leaf ⟨((-4779, -2340, -3828),
    (-4380,
    3645, 3240), (972, 4920, -4221)),
    0, 3, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0461 : BasePool := (.leaf ⟨((-3429, -1680, -5328), (3600,
    -5445, -600), (-4272, -3240, 3771)), 0,
    3, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0462 : BasePool := (.node gPool5p13_pool13_part_0460
    gPool5p13_pool13_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0463 : BasePool := (.leaf ⟨((2115, 4920, 3780), (5112,
    -3645, 1884), (3516, 2340, -5013)), 0,
    3, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0464 : BasePool := (.leaf ⟨((1899, 2220, 5868), (-5580,
    -2205, 2640), (2868, -5760, 1251)), 0, 3, 9,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0465 : BasePool := (.node gPool5p13_pool13_part_0463
    gPool5p13_pool13_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0466 : BasePool := (.node gPool5p13_pool13_part_0462
    gPool5p13_pool13_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0467 : BasePool := (.leaf ⟨((4515, -3780, 2880), (2268,
    5205, 3276), (-4176, -1260, 4893)),
    0, 3, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0468 : BasePool := (.leaf ⟨((-1323, -6300, -1236), (2436,
    675, -6048), (5940, -1680, 2205)), 0, 3,
    17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0469 : BasePool := (.node gPool5p13_pool13_part_0467
    gPool5p13_pool13_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0470 : BasePool := (.leaf ⟨((5691, -288, 3240), (288,
    -6459,
    -1080), (3240, 1080, -5595)), 0, 4,
    3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0471 : BasePool := (.leaf ⟨((6363, 216, -1560), (-1560,
    1755, -6120), (216, 6312, 1755)), 0, 4, 5,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0472 : BasePool := (.node gPool5p13_pool13_part_0470
    gPool5p13_pool13_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0473 : BasePool := (.node gPool5p13_pool13_part_0469
    gPool5p13_pool13_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0474 : BasePool := (.node gPool5p13_pool13_part_0466
    gPool5p13_pool13_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0475 : BasePool := (.node gPool5p13_pool13_part_0459
    gPool5p13_pool13_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0476 : BasePool := (.leaf ⟨((-3909, 1512, -5040), (1512,
    -5691, -2880),
    (-5040, -2880, 3045)), 0, 4, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0477 : BasePool := (.leaf ⟨((2781, -3408, 4860), (-2592,
    4131, 4380),
    (-5340, -3780, 405)), 0, 4, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0478 : BasePool := (.node gPool5p13_pool13_part_0476
    gPool5p13_pool13_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0479 : BasePool := (.leaf ⟨((2205, 5760, -2220), (6096,
    -2403, -180),
    (-972, -2004, -6165)), 0, 4, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0480 : BasePool := (.leaf ⟨((2235, 6120, 720), (-3096,
    453,
    5760), (5328,
    -2304, 3045)), 0, 4, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0481 : BasePool := (.node gPool5p13_pool13_part_0479
    gPool5p13_pool13_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0482 : BasePool := (.node gPool5p13_pool13_part_0478
    gPool5p13_pool13_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0483 : BasePool := (.leaf ⟨((5475, -3600, -180), (-2016,
    -2787,
    -5580), (2988, 4716, -3435)), 0, 4, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0484 : BasePool := (.leaf ⟨((4293, 2976, -3960), (-4320,
    -315,
    -4920), (-2424, 5832, 1755)), 0, 4, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0485 : BasePool := (.node gPool5p13_pool13_part_0483
    gPool5p13_pool13_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0486 : BasePool := (.leaf ⟨((-405, -4860, -4380), (-5124,
    -2493, 3240), (-4068, 3624, -3645)), 0, 4, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0487 : BasePool := (.leaf ⟨((-2493, -5976, -1020),
    (-5880,
    2115, 1980), (-1476, 1668, -6165)), 0, 4, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0488 : BasePool := (.node gPool5p13_pool13_part_0486
    gPool5p13_pool13_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0489 : BasePool := (.node gPool5p13_pool13_part_0485
    gPool5p13_pool13_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0490 : BasePool := (.node gPool5p13_pool13_part_0482
    gPool5p13_pool13_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0491 : BasePool := (.leaf ⟨((4635,
    4320, -1680), (-3936, 4923, 1800), (2448, -264, 6075)), 0, 4, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0492 : BasePool := (.leaf ⟨((3747, -3996,
    3600), (-4860, -4395, 180), (2304, -2772, -5475)), 0, 4, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0493 : BasePool := (.node gPool5p13_pool13_part_0491
    gPool5p13_pool13_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0494 : BasePool := (.leaf ⟨((-4989,
    2952, -3060), (4248, 3261, -3780), (-180, -4860, -4395)), 0, 4, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0495 : BasePool := (.leaf ⟨((4611,
    -3348, 3240), (-3348, 789, 5580), (-3240, -5580, -1155)), 0, 4, 20, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0496 : BasePool := (.node gPool5p13_pool13_part_0494
    gPool5p13_pool13_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0497 : BasePool := (.node gPool5p13_pool13_part_0493
    gPool5p13_pool13_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0498 : BasePool := (.leaf ⟨((27, 4464, 4800), (1680,
    4635,
    -4320), (-6336, 1248, -1125)), 0, 4, 20, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0499 : BasePool := (.leaf ⟨((4059,
    -1512, 4920), (-3288, 4059, 3960), (-3960, -4920, 1755)), 0, 4, 20, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0500 : BasePool := (.node gPool5p13_pool13_part_0498
    gPool5p13_pool13_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0501 : BasePool := (.leaf ⟨((6435, 36, 1248), (1020,
    3627,
    -5364), (-720, 5460, 3555)), 0, 5, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0502 : BasePool := (.leaf ⟨((-1755,
    -6312, -216), (-6120, 1755, -1560), (1560, -216, -6363)), 0, 5, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0503 : BasePool := (.node gPool5p13_pool13_part_0501
    gPool5p13_pool13_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0504 : BasePool := (.node gPool5p13_pool13_part_0500
    gPool5p13_pool13_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0505 : BasePool := (.node gPool5p13_pool13_part_0497
    gPool5p13_pool13_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0506 : BasePool := (.node gPool5p13_pool13_part_0490
    gPool5p13_pool13_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0507 : BasePool := (.node gPool5p13_pool13_part_0475
    gPool5p13_pool13_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0508 : BasePool := (.node gPool5p13_pool13_part_0444
    gPool5p13_pool13_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0509 : BasePool := (.node gPool5p13_pool13_part_0381
    gPool5p13_pool13_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p13_pool13_part_0510 : BasePool := (.node gPool5p13_pool13_part_0254
    gPool5p13_pool13_part_0509)

/-- Generated certificate root. -/
noncomputable def pool13 : BasePool := gPool5p13_pool13_part_0510

theorem pool13_ok : poolValid 19 23 dirs19 dirs23 pool13 = true := by
  decide +kernel

end Sun273568.Quad.Geo5
