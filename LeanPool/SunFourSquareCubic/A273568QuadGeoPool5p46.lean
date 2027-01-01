/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable5

/-! # Quad Geo Pool5p46 -/

@[expose] public section

namespace Sun273568.Quad.Geo5
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool46` for the quad geo pool5p46 case. -/
noncomputable abbrev gPool5p46_pool46_part_0000 : BasePool := (.leaf ⟨((5575, -1778, 2954), (350,
    5879, 2878), (-3430, -2290, 5095)), 2, 6, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0001 : BasePool := (.leaf ⟨((1129, 2330, 6022), (-1622,
    -5815,
    2554), (6250, -1930, -425)), 3, 2, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0002 : BasePool := (.node gPool5p46_pool46_part_0000
    gPool5p46_pool46_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0003 : BasePool := (.leaf ⟨((4745, 3754, 2522), (-1930,
    -1625, 6050), (4090, -5122, -71)), 3, 5, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0004 : BasePool := (.leaf ⟨((1895, 2890, 5570), (5990,
    -2567,
    -706), (1870, 5294, -3383)), 3, 5, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0005 : BasePool := (.node gPool5p46_pool46_part_0003
    gPool5p46_pool46_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0006 : BasePool := (.node gPool5p46_pool46_part_0002
    gPool5p46_pool46_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0007 : BasePool := (.leaf ⟨((2665, 4430, -4030),
    (-5486, 3575, 302), (2402, 3250, 5161)), 4, 2, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0008 : BasePool := (.leaf ⟨((2951, 910, 5782), (-3682,
    -4745, 2626), (4550, -4430, -1625)), 4, 3, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0009 : BasePool := (.node gPool5p46_pool46_part_0007
    gPool5p46_pool46_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0010 : BasePool := (.leaf ⟨((-5175, 2070, 3450),
    (-3450, -5175, -2070), (2070, -3450, 5175)), 0, 0, 19, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0011 : BasePool := (.leaf ⟨((-3705, -5130, 1710),
    (-3078, 3705, 4446), (-4446, 1710, -4503)), 0, 2, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0012 : BasePool := (.node gPool5p46_pool46_part_0010
    gPool5p46_pool46_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0013 : BasePool := (.node gPool5p46_pool46_part_0009
    gPool5p46_pool46_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0014 : BasePool := (.node gPool5p46_pool46_part_0006
    gPool5p46_pool46_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0015 : BasePool := (.leaf ⟨((4761, -4002, -2070), (3450,
    5175, -2070), (2898, 414, 5865)), 0, 1, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0016 : BasePool := (.leaf ⟨((989,
    -5060, 4048), (5060, -1955, -3680), (4048, 3680, 3611)), 4, 3, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0017 : BasePool := (.node gPool5p46_pool46_part_0015
    gPool5p46_pool46_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0018 : BasePool := (.leaf ⟨((989,
    4048, -5060), (-4048, -3611, -3680), (-5060, 3680, 1955)), 4, 4, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0019 : BasePool := (.leaf ⟨((-5945, 530,
    -2710), (-2570, -3415, 4970), (-1010, 5570, 3305)), 4, 0, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0020 : BasePool := (.node gPool5p46_pool46_part_0018
    gPool5p46_pool46_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0021 : BasePool := (.node gPool5p46_pool46_part_0017
    gPool5p46_pool46_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0022 : BasePool := (.leaf ⟨((-3575, 4430, -3250), (3050,
    -1625, -5570), (-4570, -4550, -1175)), 4, 0, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0023 : BasePool := (.leaf ⟨((185, -2030, 6230), (-4970,
    -4105, -1190), (4270, -4690, -1655)), 3, 0, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0024 : BasePool := (.node gPool5p46_pool46_part_0022
    gPool5p46_pool46_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0025 : BasePool := (.leaf ⟨((4635, -1680, -4320), (2448,
    6075, 264), (3936, -1800, 4923)), 0, 2, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0026 : BasePool := (.leaf ⟨((2233, 5330, 3094), (6110,
    -2345, -370), (806, 3010, -5767)), 3, 2, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0027 : BasePool := (.node gPool5p46_pool46_part_0025
    gPool5p46_pool46_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0028 : BasePool := (.node gPool5p46_pool46_part_0024
    gPool5p46_pool46_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0029 : BasePool := (.node gPool5p46_pool46_part_0021
    gPool5p46_pool46_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0030 : BasePool := (.node gPool5p46_pool46_part_0014
    gPool5p46_pool46_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0031 : BasePool := (.leaf ⟨((-2695, -1310, 5830), (1138,
    -6391, -910), (5866, 638, 2855)),
    4, 1, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0032 : BasePool := (.leaf ⟨((1045, -4940, -4180), (4180,
    -2717, 4256), (-4940, -3344, 2717)), 2, 6,
    0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0033 : BasePool := (.node gPool5p46_pool46_part_0031
    gPool5p46_pool46_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0034 : BasePool := (.leaf ⟨((-3781, 608, 5320), (-3040,
    -5605, -1520), (4408, -3344, 3515)), 2,
    4, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0035 : BasePool := (.leaf ⟨((-295, -4690, 4570), (4310,
    3305, 3670), (-4930, 3170, 2935)), 2, 0, 4,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0036 : BasePool := (.node gPool5p46_pool46_part_0034
    gPool5p46_pool46_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0037 : BasePool := (.node gPool5p46_pool46_part_0033
    gPool5p46_pool46_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0038 : BasePool := (.leaf ⟨((-3865, -1930, 4930), (-4270,
    4745, -1490), (-3130, -4090,
    -4055)), 2, 0, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0039 : BasePool := (.leaf ⟨((-905, 4670, -4510), (170,
    -4535, -4730), (-6490, -770, 505)),
    4, 0, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0040 : BasePool := (.node gPool5p46_pool46_part_0038
    gPool5p46_pool46_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0041 : BasePool := (.leaf ⟨((-1251, -2868, -5760), (5868,
    1899, -2220), (2640, -5580,
    2205)), 0, 1, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0042 : BasePool := (.leaf ⟨((3305, 4310, 3670), (-4690,
    -295, 4570), (3170, -4930, 2935)),
    2, 0, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0043 : BasePool := (.node gPool5p46_pool46_part_0041
    gPool5p46_pool46_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0044 : BasePool := (.node gPool5p46_pool46_part_0040
    gPool5p46_pool46_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0045 : BasePool := (.node gPool5p46_pool46_part_0037
    gPool5p46_pool46_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0046 : BasePool := (.leaf ⟨((3655, 5110, -1870), (2690,
    -3655, -4730),
    (-4730, 1870, -4135)), 2, 0, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0047 : BasePool := (.leaf ⟨((-1899, 2868, 5580), (-5868,
    1251, -2640),
    (-2220, -5760, 2205)), 0, 1, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0048 : BasePool := (.node gPool5p46_pool46_part_0046
    gPool5p46_pool46_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0049 : BasePool := (.leaf ⟨((5157, 3624, 1800), (-3240,
    5445,
    -1680), (-2424, 432, 6075)), 0, 4, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0050 : BasePool := (.leaf ⟨((2263, 5650, -2434), (-3890,
    -695, -5230),
    (-4766, 3250, 3113)), 2, 3, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0051 : BasePool := (.node gPool5p46_pool46_part_0049
    gPool5p46_pool46_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0052 : BasePool := (.node gPool5p46_pool46_part_0048
    gPool5p46_pool46_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0053 : BasePool := (.leaf ⟨((-3065, 5326, 2282), (-1730,
    -3305, 5390), (5530, 1918, 2951)), 2, 6, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0054 : BasePool := (.leaf ⟨((2695, 5950, -550), (-1310,
    1177,
    6314), (5830, -2486, 1673)), 2, 6, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0055 : BasePool := (.node gPool5p46_pool46_part_0053
    gPool5p46_pool46_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0056 : BasePool := (.leaf ⟨((1721, -770, 6278), (1778,
    -6185,
    -1246), (6070, 2030, -1415)), 3, 2, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0057 : BasePool := (.leaf ⟨((-5767, 370, 3094), (3010,
    2345,
    5330),
    (-806, 6110, -2233)), 4, 2, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0058 : BasePool := (.node gPool5p46_pool46_part_0056
    gPool5p46_pool46_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0059 : BasePool := (.node gPool5p46_pool46_part_0055
    gPool5p46_pool46_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0060 : BasePool := (.node gPool5p46_pool46_part_0052
    gPool5p46_pool46_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0061 : BasePool := (.node gPool5p46_pool46_part_0045
    gPool5p46_pool46_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0062 : BasePool := (.node gPool5p46_pool46_part_0030
    gPool5p46_pool46_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0063 : BasePool := (.leaf ⟨((215,
    -530, -6530), (-5794, -3065, 58), (-3058, 5770, -569)), 4, 2, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0064 : BasePool := (.leaf ⟨((253, 5704,
    -3220), (-6440, 805, 920), (1196, 3128, 5635)), 2, 1, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0065 : BasePool := (.node gPool5p46_pool46_part_0063
    gPool5p46_pool46_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0066 : BasePool := (.leaf ⟨((-905, -4510,
    4670), (-6490, 505, -770), (170, -4730, -4535)), 4, 0, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0067 : BasePool := (.leaf ⟨((-2695, 5830, -1310),
    (4430, 985, -4730), (-4010, -2830, -4345)), 4, 0, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0068 : BasePool := (.node gPool5p46_pool46_part_0066
    gPool5p46_pool46_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0069 : BasePool := (.node gPool5p46_pool46_part_0065
    gPool5p46_pool46_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0070 : BasePool := (.leaf ⟨((-5815,
    -2830, -1070), (1930, -5255, 3410), (-2330, 2710, 5495)), 2, 0, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0071 : BasePool := (.leaf ⟨((3305, 3670,
    4310), (3170, 2935, -4930), (-4690, 4570, -295)), 3, 0, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0072 : BasePool := (.node gPool5p46_pool46_part_0070
    gPool5p46_pool46_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0073 : BasePool := (.leaf ⟨((3655,
    -1870, 5110), (-4730, -4135, 1870), (2690, -4730, -3655)), 3, 0, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0074 : BasePool := (.leaf ⟨((-2455,
    5410, -2770), (-4670, 233, 4594), (3890, 3694, 3767)), 3, 5, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0075 : BasePool := (.node gPool5p46_pool46_part_0073
    gPool5p46_pool46_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0076 : BasePool := (.node gPool5p46_pool46_part_0072
    gPool5p46_pool46_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0077 : BasePool := (.node gPool5p46_pool46_part_0069
    gPool5p46_pool46_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0078 : BasePool := (.leaf ⟨((-3065, 2282, 5326), (5530,
    2951, 1918), (-1730, 5390, -3305)), 3, 5, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0079 : BasePool := (.leaf ⟨((215, -6530, -530), (-3058,
    -569, 5770), (-5794, 58, -3065)), 4, 1, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0080 : BasePool := (.node gPool5p46_pool46_part_0078
    gPool5p46_pool46_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0081 : BasePool := (.leaf ⟨((-5767, 3094, 370), (-806,
    -2233, 6110), (3010, 5330, 2345)), 4, 1, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0082 : BasePool := (.leaf ⟨((931,
    6308, 1520), (-6460, 1045, -380), (-608, -1444, 6365)), 4, 1, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0083 : BasePool := (.node gPool5p46_pool46_part_0081
    gPool5p46_pool46_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0084 : BasePool := (.node gPool5p46_pool46_part_0080
    gPool5p46_pool46_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0085 : BasePool := (.leaf ⟨((-2695, 3130, -5090), (-5230,
    1465, 3670), (2890, 5570, 1895)), 4, 0, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0086 : BasePool := (.leaf ⟨((5595, -3240, -1080), (1080,
    3645, -5340), (3240, 4380, 3645)), 0, 0, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0087 : BasePool := (.node gPool5p46_pool46_part_0085
    gPool5p46_pool46_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0088 : BasePool := (.leaf ⟨((-765, -1080, -6420), (6120,
    2085, -1080), (2220, -6120, 765)), 0, 0, 20, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0089 : BasePool := (.leaf ⟨((3173, 3040, 4864), (-3040,
    5605, -1520), (-4864, -1520, 4123)), 4, 2, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0090 : BasePool := (.node gPool5p46_pool46_part_0088
    gPool5p46_pool46_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0091 : BasePool := (.node gPool5p46_pool46_part_0087
    gPool5p46_pool46_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0092 : BasePool := (.node gPool5p46_pool46_part_0084
    gPool5p46_pool46_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0093 : BasePool := (.node gPool5p46_pool46_part_0077
    gPool5p46_pool46_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0094 : BasePool := (.leaf ⟨((-3305, 5390, -1730), (3110,
    55,
    -5770), (-4730, -3730, -2585)),
    3, 0, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0095 : BasePool := (.leaf ⟨((295, 6530, -490), (6470,
    -215,
    1030), (1010, -530, -6455)), 4, 0, 13,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0096 : BasePool := (.node gPool5p46_pool46_part_0094
    gPool5p46_pool46_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0097 : BasePool := (.leaf ⟨((55, -250, -6550), (-2750,
    5945,
    -250), (5950, 2750, -55)), 4, 0, 15,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0098 : BasePool := (.leaf ⟨((2403, 2004, 5760), (-180,
    -6165, 2220), (6096, -972, -2205)), 0, 1, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0099 : BasePool := (.node gPool5p46_pool46_part_0097
    gPool5p46_pool46_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0100 : BasePool := (.node gPool5p46_pool46_part_0096
    gPool5p46_pool46_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0101 : BasePool := (.leaf ⟨((3285, -2220, -5220), (-5076,
    -3843, -1560), (-2532, 4824, -3645)), 0,
    1, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0102 : BasePool := (.leaf ⟨((99, 6540, 432), (-1260,
    -405,
    6420), (6432, -180, 1251)), 0, 2, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0103 : BasePool := (.node gPool5p46_pool46_part_0101
    gPool5p46_pool46_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0104 : BasePool := (.leaf ⟨((675, 1680, -6300), (-6048,
    -2205, -1236), (-2436, 5940, 1323)), 0, 3, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0105 : BasePool := (.leaf ⟨((675, -6300, 1680), (-2436,
    1323, 5940), (-6048, -1236, -2205)), 0, 4, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0106 : BasePool := (.node gPool5p46_pool46_part_0104
    gPool5p46_pool46_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0107 : BasePool := (.node gPool5p46_pool46_part_0103
    gPool5p46_pool46_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0108 : BasePool := (.node gPool5p46_pool46_part_0100
    gPool5p46_pool46_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0109 : BasePool := (.leaf ⟨((1323, -3564, -5340), (-6420,
    -765, -1080), (-36, 5448, -3645)),
    0, 4, 20, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0110 : BasePool := (.leaf ⟨((-2521, 5770, -1822), (-6022,
    -2585, 146), (-590, 1730, 6295)), 3, 3,
    7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0111 : BasePool := (.node gPool5p46_pool46_part_0109
    gPool5p46_pool46_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0112 : BasePool := (.leaf ⟨((-1349, 5168, 3800), (1520,
    -3515, 5320), (6232, 1976, -475)), 4, 1,
    0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0113 : BasePool := (.leaf ⟨((-1349, 3800, 5168), (6232,
    -475, 1976), (1520, 5320, -3515)), 4, 2, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0114 : BasePool := (.node gPool5p46_pool46_part_0112
    gPool5p46_pool46_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0115 : BasePool := (.node gPool5p46_pool46_part_0111
    gPool5p46_pool46_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0116 : BasePool := (.leaf ⟨((-2345, -6110, -370), (-790,
    695, -6470), (6070, -2270, -985)), 2, 0,
    7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0117 : BasePool := (.leaf ⟨((-185, 4270, 4970), (-6230,
    -1655, 1190), (2030, -4690, 4105)), 2, 0, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0118 : BasePool := (.node gPool5p46_pool46_part_0116
    gPool5p46_pool46_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0119 : BasePool := (.leaf ⟨((2345, 370, 6110), (-6070,
    985,
    2270), (-790, -6470, 695)), 3, 0, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0120 : BasePool := (.leaf ⟨((185, -4970, -4270), (2030,
    4105, -4690), (6230, -1190, 1655)), 3, 0, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0121 : BasePool := (.node gPool5p46_pool46_part_0119
    gPool5p46_pool46_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0122 : BasePool := (.node gPool5p46_pool46_part_0118
    gPool5p46_pool46_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0123 : BasePool := (.node gPool5p46_pool46_part_0115
    gPool5p46_pool46_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0124 : BasePool := (.node gPool5p46_pool46_part_0108
    gPool5p46_pool46_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0125 : BasePool := (.node gPool5p46_pool46_part_0093
    gPool5p46_pool46_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0126 : BasePool := (.node gPool5p46_pool46_part_0062
    gPool5p46_pool46_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0127 : BasePool := (.leaf ⟨((-455, -5530, 3490), (-6430,
    1015, 770),
    (-1190, -3370, -5495)), 3, 0, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0128 : BasePool := (.leaf ⟨((-6329, -1622, 530), (-310,
    3095, 5770),
    (-1678, 5546, -3065)), 2, 1, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0129 : BasePool := (.node gPool5p46_pool46_part_0127
    gPool5p46_pool46_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0130 : BasePool := (.leaf ⟨((805, -6440, 920), (-4600,
    -1219,
    -4508), (4600, -92, -4669)), 2, 6, 19, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0131 : BasePool := (.leaf ⟨((-215, -1030, 6470), (530,
    -6455, -1010),
    (6530, 490, 295)), 4, 0, 20, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0132 : BasePool := (.node gPool5p46_pool46_part_0130
    gPool5p46_pool46_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0133 : BasePool := (.node gPool5p46_pool46_part_0129
    gPool5p46_pool46_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0134 : BasePool := (.leaf ⟨((-2935, -3670, 4570), (-3170,
    -3305, -4690), (4930, -4310, -295)), 2, 0, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0135 : BasePool := (.leaf ⟨((-4055, -50, 5150), (3050,
    -5305,
    2350), (4150, 3850, 3305)), 2, 0, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0136 : BasePool := (.node gPool5p46_pool46_part_0134
    gPool5p46_pool46_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0137 : BasePool := (.leaf ⟨((939, -6300, -1548), (5220,
    -195,
    3960), (-3852, -1800, 4989)), 0, 2, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0138 : BasePool := (.leaf ⟨((-2235, -3096, 5328), (6120,
    -453, 2304),
    (-720, 5760, 3045)), 0, 6, 19, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0139 : BasePool := (.node gPool5p46_pool46_part_0137
    gPool5p46_pool46_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0140 : BasePool := (.node gPool5p46_pool46_part_0136
    gPool5p46_pool46_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0141 : BasePool := (.node gPool5p46_pool46_part_0133
    gPool5p46_pool46_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0142 : BasePool := (.leaf ⟨((6265, -470, -1870),
    (-154, 6215, -2078), (1922, 2030, 5929)), 2, 3, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0143 : BasePool := (.leaf ⟨((5417, 3194, -1850), (394,
    -3767, -5350), (-3670, 4310, -3305)), 2, 4, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0144 : BasePool := (.node gPool5p46_pool46_part_0142
    gPool5p46_pool46_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0145 : BasePool := (.leaf ⟨((-5255, 1570, 3590),
    (2830, -2633, 5294), (2710, 5794, 1433)), 2, 6, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0146 : BasePool := (.leaf ⟨((-3865, -5294, -58), (4930,
    -3625, 2350), (-1930, 1342, 6119)), 3, 6, 19, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0147 : BasePool := (.node gPool5p46_pool46_part_0145
    gPool5p46_pool46_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0148 : BasePool := (.node gPool5p46_pool46_part_0144
    gPool5p46_pool46_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0149 : BasePool := (.leaf ⟨((-345, -6210,
    2070), (5382, -1449, -3450), (3726, 1518, 5175)), 0, 1, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0150 : BasePool := (.leaf ⟨((4391, 4790, 862),
    (-4262, 4345, -2434), (-2350, 1070, 6025)), 2, 3, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0151 : BasePool := (.node gPool5p46_pool46_part_0149
    gPool5p46_pool46_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0152 : BasePool := (.leaf ⟨((295, -6470, 1010),
    (-4310, -953, -4846), (4930, -446, -4297)), 2, 6, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0153 : BasePool := (.leaf ⟨((697, -2170, 6146), (5110,
    -3655, -1870), (4046, 4990, 1303)), 4, 2, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0154 : BasePool := (.node gPool5p46_pool46_part_0152
    gPool5p46_pool46_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0155 : BasePool := (.node gPool5p46_pool46_part_0151
    gPool5p46_pool46_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0156 : BasePool := (.node gPool5p46_pool46_part_0148
    gPool5p46_pool46_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0157 : BasePool := (.node gPool5p46_pool46_part_0141
    gPool5p46_pool46_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0158 : BasePool := (.leaf ⟨((345, -6210, -2070), (2070,
    -1863, 5934), (-6210, -966, 1863)), 0, 6, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0159 : BasePool := (.leaf ⟨((-5465, -3470, -1030), (3614,
    -5335, -1202), (-202, -1570, 6361)), 2, 3, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0160 : BasePool := (.node gPool5p46_pool46_part_0158
    gPool5p46_pool46_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0161 : BasePool := (.leaf ⟨((-5209, -3670, -1538), (-838,
    -1465, 6334), (-3890, 5230, 695)), 2, 3, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0162 : BasePool := (.leaf ⟨((-3065, -1730, -5530),
    (-5326,
    3305, 1918), (2282, 5390, -2951)), 2, 3, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0163 : BasePool := (.node gPool5p46_pool46_part_0161
    gPool5p46_pool46_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0164 : BasePool := (.node gPool5p46_pool46_part_0160
    gPool5p46_pool46_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0165 : BasePool := (.leaf ⟨((215, -530, 6530), (-5794,
    -3065, -58), (3058, -5770, -569)), 3, 3, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0166 : BasePool := (.leaf ⟨((2935, -3670, -4570), (3170,
    -3305, 4690), (-4930, -4310, 295)), 4, 0, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0167 : BasePool := (.node gPool5p46_pool46_part_0165
    gPool5p46_pool46_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0168 : BasePool := (.leaf ⟨((-71, -5122, -4090), (-6050,
    1625, -1930), (2522, 3754, -4745)), 4, 4, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0169 : BasePool := (.leaf ⟨((-6365, -608, -1444), (1520,
    -931, -6308), (380, -6460, 1045)), 2, 5, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0170 : BasePool := (.node gPool5p46_pool46_part_0168
    gPool5p46_pool46_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0171 : BasePool := (.node gPool5p46_pool46_part_0167
    gPool5p46_pool46_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0172 : BasePool := (.node gPool5p46_pool46_part_0164
    gPool5p46_pool46_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0173 : BasePool := (.leaf ⟨((1045, 4940, -4180), (-4180,
    -2717, -4256), (-4940, 3344,
    2717)), 4, 5, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0174 : BasePool := (.leaf ⟨((-1349, 6232, 1520), (-3800,
    475, -5320), (-5168, -1976, 3515)),
    2, 4, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0175 : BasePool := (.node gPool5p46_pool46_part_0173
    gPool5p46_pool46_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0176 : BasePool := (.leaf ⟨((-5355, 3780, 60), (3060,
    4395,
    -3780), (-2220, -3060, -5355)),
    0, 0, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0177 : BasePool := (.leaf ⟨((315, 4320, -4920), (-2976,
    -4293, -3960), (-5832, 2424, 1755)), 0, 1,
    15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0178 : BasePool := (.node gPool5p46_pool46_part_0176
    gPool5p46_pool46_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0179 : BasePool := (.node gPool5p46_pool46_part_0175
    gPool5p46_pool46_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0180 : BasePool := (.leaf ⟨((-3261, 4248, 3780), (2952,
    4989, -3060), (-4860, 180,
    -4395)), 0, 4, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0181 : BasePool := (.leaf ⟨((1755, -4920, -3960), (-3960,
    -4059, 3288), (-4920, 1512,
    -4059)), 0, 5, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0182 : BasePool := (.node gPool5p46_pool46_part_0180
    gPool5p46_pool46_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0183 : BasePool := (.leaf ⟨((3415, -530, 5570), (2570,
    5945,
    -1010), (-4970,
    2710, 3305)), 2, 0, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0184 : BasePool := (.leaf ⟨((5255, -3890, 470), (-3590,
    -5095, -2030), (1570, 1370,
    -6215)), 3, 0, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0185 : BasePool := (.node gPool5p46_pool46_part_0183
    gPool5p46_pool46_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0186 : BasePool := (.node gPool5p46_pool46_part_0182
    gPool5p46_pool46_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0187 : BasePool := (.node gPool5p46_pool46_part_0179
    gPool5p46_pool46_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0188 : BasePool := (.node gPool5p46_pool46_part_0172
    gPool5p46_pool46_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0189 : BasePool := (.node gPool5p46_pool46_part_0157
    gPool5p46_pool46_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0190 : BasePool := (.leaf ⟨((405, 6420, -1260),
    (6228, -765, -1896), (-2004, -1080, -6147)), 0, 2, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0191 : BasePool := (.leaf ⟨((-6363, -1560, 216), (216,
    -1755, -6312), (1560, -6120, 1755)), 0, 2, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0192 : BasePool := (.node gPool5p46_pool46_part_0190
    gPool5p46_pool46_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0193 : BasePool := (.leaf ⟨((405, 3780, 5340), (4380,
    -4131, 2592), (4860, 3408, -2781)), 0, 5, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0194 : BasePool := (.leaf ⟨((-5735, -2822, 1454), (-170,
    3271,
    5678), (-3170, 4930, -2935)), 2, 5, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0195 : BasePool := (.node gPool5p46_pool46_part_0193
    gPool5p46_pool46_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0196 : BasePool := (.node gPool5p46_pool46_part_0192
    gPool5p46_pool46_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0197 : BasePool := (.leaf ⟨((-5705, -2390, -2170),
    (-3130, 3017, 4906), (-790, 5306, -3767)), 2, 5, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0198 : BasePool := (.leaf ⟨((55, 6550, -250), (5770,
    -167, -3106), (-3110, -194, -5767)), 2, 5, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0199 : BasePool := (.node gPool5p46_pool46_part_0197
    gPool5p46_pool46_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0200 : BasePool := (.leaf ⟨((-3865, -58, -5294),
    (-1930, 6119, 1342), (4930, 2350, -3625)), 2, 5, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0201 : BasePool := (.leaf ⟨((-5417, 1850, -3194),
    (-3670, -3305, 4310), (-394, 5350, 3767)), 3, 3, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0202 : BasePool := (.node gPool5p46_pool46_part_0200
    gPool5p46_pool46_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0203 : BasePool := (.node gPool5p46_pool46_part_0199
    gPool5p46_pool46_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0204 : BasePool := (.node gPool5p46_pool46_part_0196
    gPool5p46_pool46_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0205 : BasePool := (.leaf ⟨((-1465, 6334, -838), (5230,
    695,
    -3890), (-3670, -1538, -5209)), 3, 5, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0206 : BasePool := (.leaf ⟨((3143, -5426, -1910), (5726,
    2743, 1630), (-550, -2450, 6055)), 4, 1, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0207 : BasePool := (.node gPool5p46_pool46_part_0205
    gPool5p46_pool46_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0208 : BasePool := (.leaf ⟨((6055, 770, 2390), (1966,
    -5335,
    -3262), (1562, 3730, -5159)), 4, 2, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0209 : BasePool := (.leaf ⟨((2585,
    -4730, 3730), (3578, 4471, 3190), (-4846, 778, 4345)), 4, 4, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0210 : BasePool := (.node gPool5p46_pool46_part_0208
    gPool5p46_pool46_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0211 : BasePool := (.node gPool5p46_pool46_part_0207
    gPool5p46_pool46_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0212 : BasePool := (.leaf ⟨((5815, -706, 2942), (2830,
    -985,
    -5830), (1070, 6442, -569)), 4, 5, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0213 : BasePool := (.leaf ⟨((4669,
    -92, -4600), (4508, -1219, 4600), (-920, -6440, -805)), 2, 4, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0214 : BasePool := (.node gPool5p46_pool46_part_0212
    gPool5p46_pool46_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0215 : BasePool := (.leaf ⟨((-5495,
    3490, 770), (-1190, -455, -6430), (-3370, -5530, 1015)), 2, 0, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0216 : BasePool := (.leaf ⟨((315, -5880,
    2880), (504, -2853, -5880), (6528, 504, 315)), 0, 1, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0217 : BasePool := (.node gPool5p46_pool46_part_0215
    gPool5p46_pool46_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0218 : BasePool := (.node gPool5p46_pool46_part_0214
    gPool5p46_pool46_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0219 : BasePool := (.node gPool5p46_pool46_part_0211
    gPool5p46_pool46_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0220 : BasePool := (.node gPool5p46_pool46_part_0204
    gPool5p46_pool46_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0221 : BasePool := (.leaf ⟨((-1625, -6050, -1930),
    (-5038,
    2441, -3410), (3866, 638, -5255)), 2, 1, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0222 : BasePool := (.leaf ⟨((-4391, -862, -4790), (-2350,
    6025, 1070), (4262, 2434, -4345)), 3, 4, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0223 : BasePool := (.node gPool5p46_pool46_part_0221
    gPool5p46_pool46_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0224 : BasePool := (.leaf ⟨((-2205, -5460, 2880), (-2220,
    3555, 5040), (-5760, 720, -3045)), 0, 0, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0225 : BasePool := (.leaf ⟨((3045, 5760, 720), (-2880,
    2205,
    -5460), (-5040, 2220, 3555)), 0, 0, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0226 : BasePool := (.node gPool5p46_pool46_part_0224
    gPool5p46_pool46_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0227 : BasePool := (.node gPool5p46_pool46_part_0223
    gPool5p46_pool46_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0228 : BasePool := (.leaf ⟨((-3285, 1020, -5580), (2844,
    -5283, -2640), (-4908, -3744, 2205)), 0, 1, 11,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0229 : BasePool := (.leaf ⟨((-5205, -3780, -1260), (2268,
    -4515, 4176), (-3276, 2880, 4893)), 0, 3, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0230 : BasePool := (.node gPool5p46_pool46_part_0228
    gPool5p46_pool46_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0231 : BasePool := (.leaf ⟨((675, -6300, -1680), (-2436,
    1323, -5940), (6048, 1236, -2205)), 0, 4, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0232 : BasePool := (.leaf ⟨((1155, -2520, 5940), (-2520,
    5379, 2772), (-5940, -2772, -21)), 0, 5, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0233 : BasePool := (.node gPool5p46_pool46_part_0231
    gPool5p46_pool46_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0234 : BasePool := (.node gPool5p46_pool46_part_0230
    gPool5p46_pool46_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0235 : BasePool := (.node gPool5p46_pool46_part_0227
    gPool5p46_pool46_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0236 : BasePool := (.leaf ⟨((-1225, 6014, 2302), (-6430,
    -1015, -770), (-350, -2402, 6089)),
    2, 5, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0237 : BasePool := (.leaf ⟨((-5209, -1538, -3670), (3890,
    -695, -5230), (838, -6334, 1465)), 3, 4,
    5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0238 : BasePool := (.node gPool5p46_pool46_part_0236
    gPool5p46_pool46_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0239 : BasePool := (.leaf ⟨((-3065, -5530, -1730),
    (-2282,
    2951, -5390), (5326, -1918, -3305)), 3,
    4, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0240 : BasePool := (.leaf ⟨((5865, -414, -2898), (-2070,
    -5175, -3450), (-2070, 4002, -4761)), 0, 6,
    17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0241 : BasePool := (.node gPool5p46_pool46_part_0239
    gPool5p46_pool46_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0242 : BasePool := (.node gPool5p46_pool46_part_0238
    gPool5p46_pool46_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0243 : BasePool := (.leaf ⟨((4761, 4002, 2070), (-3450,
    5175, -2070), (-2898, 414,
    5865)), 0, 4, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0244 : BasePool := (.leaf ⟨((2645, 5980, 460), (460, 299,
    -6532), (-5980, 2668, -299)), 4,
    6, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0245 : BasePool := (.node gPool5p46_pool46_part_0243
    gPool5p46_pool46_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0246 : BasePool := (.leaf ⟨((-4693, -3724, 2660), (-3724,
    893, -5320), (2660, -5320, -2755)),
    1, 1, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0247 : BasePool := (.leaf ⟨((-5795, -2204, -2128), (-380,
    5035, -4180), (3040, -3572, -4579)), 2,
    6, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0248 : BasePool := (.node gPool5p46_pool46_part_0246
    gPool5p46_pool46_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0249 : BasePool := (.node gPool5p46_pool46_part_0245
    gPool5p46_pool46_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0250 : BasePool := (.node gPool5p46_pool46_part_0242
    gPool5p46_pool46_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0251 : BasePool := (.node gPool5p46_pool46_part_0235
    gPool5p46_pool46_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0252 : BasePool := (.node gPool5p46_pool46_part_0220
    gPool5p46_pool46_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0253 : BasePool := (.node gPool5p46_pool46_part_0189
    gPool5p46_pool46_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0254 : BasePool := (.node gPool5p46_pool46_part_0126
    gPool5p46_pool46_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0255 : BasePool := (.leaf ⟨((-6295, 1730,
    590), (1370, 3065, 5630), (1210, 5530, -3305)), 1, 0, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0256 : BasePool := (.leaf ⟨((-2781, 2592, 5340),
    (-3408, 4131, -3780), (-4860, -4380, -405)), 0, 1, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0257 : BasePool := (.node gPool5p46_pool46_part_0255
    gPool5p46_pool46_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0258 : BasePool := (.leaf ⟨((2345, -790,
    -6070), (-6110, -695, -2270), (-370, 6470, -985)), 1, 0, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0259 : BasePool := (.leaf ⟨((3305, 5570, 1010),
    (4970, -3415, 2570), (2710, -530, -5945)), 1, 0, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0260 : BasePool := (.node gPool5p46_pool46_part_0258
    gPool5p46_pool46_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0261 : BasePool := (.node gPool5p46_pool46_part_0257
    gPool5p46_pool46_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0262 : BasePool := (.leaf ⟨((-4105,
    1190, 4970), (4690, -1655, 4270), (2030, 6230, 185)), 1, 0, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0263 : BasePool := (.leaf ⟨((-4535, -770,
    -4670), (-4730, 505, 4510), (-170, 6490, -905)), 1, 0, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0264 : BasePool := (.node gPool5p46_pool46_part_0262
    gPool5p46_pool46_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0265 : BasePool := (.leaf ⟨((-3415,
    -4970, 2570), (-5570, 3305, -1010), (-530, -2710, -5945)), 3, 0, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0266 : BasePool := (.leaf ⟨((-4135,
    -4730, -1870), (-1870, 3655, -5110), (4730, -2690, -3655)), 3, 0, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0267 : BasePool := (.node gPool5p46_pool46_part_0265
    gPool5p46_pool46_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0268 : BasePool := (.node gPool5p46_pool46_part_0264
    gPool5p46_pool46_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0269 : BasePool := (.node gPool5p46_pool46_part_0261
    gPool5p46_pool46_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0270 : BasePool := (.leaf ⟨((3771, -4272, -3240), (-5328,
    -3429, -1680), (-600, 3600, -5445)), 0, 1, 3,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0271 : BasePool := (.leaf ⟨((-5445, 3240, -1680), (-3624,
    -5157, 1800), (-432, 2424, 6075)), 0, 1, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0272 : BasePool := (.node gPool5p46_pool46_part_0270
    gPool5p46_pool46_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0273 : BasePool := (.leaf ⟨((-4893, 4176, -1260), (-2880,
    -4515, -3780), (-3276, -2268, 5205)), 0, 1, 14,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0274 : BasePool := (.leaf ⟨((4779, 4380, 972), (2340,
    -3645,
    4920), (3828, -3240, -4221)), 0, 2, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0275 : BasePool := (.node gPool5p46_pool46_part_0273
    gPool5p46_pool46_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0276 : BasePool := (.node gPool5p46_pool46_part_0272
    gPool5p46_pool46_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0277 : BasePool := (.leaf ⟨((-5379, 2772, 2520), (2772,
    -21,
    5940), (2520, 5940, -1155)), 0, 4, 1,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0278 : BasePool := (.leaf ⟨((-3305, -5390, 1730), (-3110,
    55, -5770), (4730, -3730, -2585)), 2, 0, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0279 : BasePool := (.node gPool5p46_pool46_part_0277
    gPool5p46_pool46_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0280 : BasePool := (.leaf ⟨((5335, -1430, 3530), (770,
    -5545, -3410), (3730, 3190, -4345)), 2, 0, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0281 : BasePool := (.leaf ⟨((-2855, -5210, -2770),
    (-5810,
    1945, 2330), (-1030, 3470, -5465)), 2, 0, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0282 : BasePool := (.node gPool5p46_pool46_part_0280
    gPool5p46_pool46_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0283 : BasePool := (.node gPool5p46_pool46_part_0279
    gPool5p46_pool46_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0284 : BasePool := (.node gPool5p46_pool46_part_0276
    gPool5p46_pool46_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0285 : BasePool := (.node gPool5p46_pool46_part_0269
    gPool5p46_pool46_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0286 : BasePool := (.leaf ⟨((6185, -2170, 70), (2030,
    5705,
    -2510), (770, 2390,
    6055)), 2, 0, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0287 : BasePool := (.leaf ⟨((-425, 6350, -1570), (1930,
    1625, 6050), (6250, -70, -1975)),
    4, 0, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0288 : BasePool := (.node gPool5p46_pool46_part_0286
    gPool5p46_pool46_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0289 : BasePool := (.leaf ⟨((-6025, -2570, 250), (2050,
    -4375, 4430), (-1570, 4150, 4825)),
    4, 0, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0290 : BasePool := (.leaf ⟨((-3747, -5220, -1296),
    (-3204,
    3435, -4572), (4320, -1980, -4515)), 0,
    2, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0291 : BasePool := (.node gPool5p46_pool46_part_0289
    gPool5p46_pool46_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0292 : BasePool := (.node gPool5p46_pool46_part_0288
    gPool5p46_pool46_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0293 : BasePool := (.leaf ⟨((-2235, -6120, 720), (-4248,
    2085, 4536), (-4464, 1080,
    -4677)), 0, 2, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0294 : BasePool := (.leaf ⟨((-4131, -3780, -3408), (4380,
    -405, -4860), (2592, -5340,
    2781)), 0, 2, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0295 : BasePool := (.node gPool5p46_pool46_part_0293
    gPool5p46_pool46_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0296 : BasePool := (.leaf ⟨((-765, -6420, 1080), (6228,
    -405, 2004), (-1896, 1260,
    6147)), 0, 2, 19, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0297 : BasePool := (.leaf ⟨((5379, -2520, -2772), (2520,
    -1155, 5940), (-2772, -5940,
    21)), 0, 3, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0298 : BasePool := (.node gPool5p46_pool46_part_0296
    gPool5p46_pool46_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0299 : BasePool := (.node gPool5p46_pool46_part_0295
    gPool5p46_pool46_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0300 : BasePool := (.node gPool5p46_pool46_part_0292
    gPool5p46_pool46_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0301 : BasePool := (.leaf ⟨((-4059, -4488, -2520),
    (-5112,
    3141,
    2640), (-600, 3600, -5445)), 0, 4, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0302 : BasePool := (.leaf ⟨((-6525, -216, 588), (-600,
    387,
    -6516),
    (180, -6540, -405)), 0, 6, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0303 : BasePool := (.node gPool5p46_pool46_part_0301
    gPool5p46_pool46_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0304 : BasePool := (.leaf ⟨((-5255, -3590, -1570),
    (-3890,
    5095,
    1370), (470, 2030, -6215)), 2, 0, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0305 : BasePool := (.leaf ⟨((3045, -2880, -5040), (-4032,
    3045,
    -4176), (4176, 5040, -357)), 0, 2, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0306 : BasePool := (.node gPool5p46_pool46_part_0304
    gPool5p46_pool46_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0307 : BasePool := (.node gPool5p46_pool46_part_0303
    gPool5p46_pool46_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0308 : BasePool := (.leaf ⟨((-3305, -5390, -1730),
    (1918, -2951, 5530), (-5326, 2282, 3065)), 1, 1, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0309 : BasePool := (.leaf ⟨((5273, -3886, -250), (3614,
    4727, 2750), (-1450, -2350, 5945)), 1, 1, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0310 : BasePool := (.node gPool5p46_pool46_part_0308
    gPool5p46_pool46_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0311 : BasePool := (.leaf ⟨((-4937, -3866, -1910),
    (2966, -937, -5770), (3130, -5210, 2455)), 1, 1, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0312 : BasePool := (.leaf ⟨((3049, 5782, 490), (-490,
    -295, 6530), (5782, -3074, 295)), 1, 1, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0313 : BasePool := (.node gPool5p46_pool46_part_0311
    gPool5p46_pool46_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0314 : BasePool := (.node gPool5p46_pool46_part_0310
    gPool5p46_pool46_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0315 : BasePool := (.node gPool5p46_pool46_part_0307
    gPool5p46_pool46_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0316 : BasePool := (.node gPool5p46_pool46_part_0300
    gPool5p46_pool46_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0317 : BasePool := (.node gPool5p46_pool46_part_0285
    gPool5p46_pool46_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0318 : BasePool := (.leaf ⟨((-4615, 1430, 4430), (-4282,
    -3751, -3250), (1826, -5182, 3575)), 1, 1, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0319 : BasePool := (.leaf ⟨((5753, 2954, 1070), (-3046,
    4697, 3410), (770, -3490, 5495)), 1, 1, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0320 : BasePool := (.node gPool5p46_pool46_part_0318
    gPool5p46_pool46_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0321 : BasePool := (.leaf ⟨((5593, -3326, 790), (574,
    2407,
    6070), (-3370, -5110, 2345)), 1, 1, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0322 : BasePool := (.leaf ⟨((-6185, 2170, 70), (-602,
    -1511,
    -6350), (-2086, -5998, 1625)), 1, 1, 19, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0323 : BasePool := (.node gPool5p46_pool46_part_0321
    gPool5p46_pool46_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0324 : BasePool := (.node gPool5p46_pool46_part_0320
    gPool5p46_pool46_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0325 : BasePool := (.leaf ⟨((-3047, -4670, -3446),
    (-1310,
    4345, -4730), (5654, -1510, -2953)), 1, 2, 3,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0326 : BasePool := (.leaf ⟨((1799, 5090, -3718), (5918,
    -2695, -826), (-2170, -3130, -5335)), 1, 2, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0327 : BasePool := (.node gPool5p46_pool46_part_0325
    gPool5p46_pool46_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0328 : BasePool := (.leaf ⟨((905, 4670, -4510), (-5294,
    -2105, -3242), (-3758, 4090, 3481)), 1, 2, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0329 : BasePool := (.leaf ⟨((5161, -2330, -3302), (3802,
    4615, 2686), (1370, -4030, 4985)), 1, 2, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0330 : BasePool := (.node gPool5p46_pool46_part_0328
    gPool5p46_pool46_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0331 : BasePool := (.node gPool5p46_pool46_part_0327
    gPool5p46_pool46_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0332 : BasePool := (.node gPool5p46_pool46_part_0324
    gPool5p46_pool46_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0333 : BasePool := (.leaf ⟨((2039, 3110, -5398), (-1402,
    -5305, -3586), (-6070, 2270,
    -985)), 1, 2, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0334 : BasePool := (.leaf ⟨((-167, 6550, -194), (-5770,
    -55,
    3110), (3106, 250, 5767)), 1,
    3, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0335 : BasePool := (.node gPool5p46_pool46_part_0333
    gPool5p46_pool46_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0336 : BasePool := (.leaf ⟨((5977, 2290, 1414), (2450,
    -6055, -550), (1114, 1030, -6377)), 1,
    3, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0337 : BasePool := (.leaf ⟨((5335, 3130, 2170), (826,
    2695,
    -5918), (-3718, 5090, 1799)), 1, 3, 6,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0338 : BasePool := (.node gPool5p46_pool46_part_0336
    gPool5p46_pool46_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0339 : BasePool := (.node gPool5p46_pool46_part_0335
    gPool5p46_pool46_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0340 : BasePool := (.leaf ⟨((3481, -1790, -5258), (4642,
    4345, 1594), (3050, -4570, 3575)),
    1, 3, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0341 : BasePool := (.leaf ⟨((3767, 2750, -4606), (-5090,
    55,
    -4130), (-1694, 5950, 2167)), 1, 3, 8,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0342 : BasePool := (.node gPool5p46_pool46_part_0340
    gPool5p46_pool46_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0343 : BasePool := (.leaf ⟨((5431, -3410, -1358), (3058,
    5545, -1694), (2030, 770, 6185)), 1, 3, 9,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0344 : BasePool := (.leaf ⟨((3815, 4130, -3370), (4306,
    55,
    4942), (3142, -5090, -2681)), 1, 3, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0345 : BasePool := (.node gPool5p46_pool46_part_0343
    gPool5p46_pool46_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0346 : BasePool := (.node gPool5p46_pool46_part_0342
    gPool5p46_pool46_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0347 : BasePool := (.node gPool5p46_pool46_part_0339
    gPool5p46_pool46_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0348 : BasePool := (.node gPool5p46_pool46_part_0332
    gPool5p46_pool46_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0349 : BasePool := (.leaf ⟨((697, 5110, -4046), (-2170,
    -3655, -4990), (-6146, 1870,
    1303)), 1, 3, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0350 : BasePool := (.leaf ⟨((-3767, -4310, -3194), (5350,
    -3305, -1850), (-394, -3670,
    5417)), 1, 3, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0351 : BasePool := (.node gPool5p46_pool46_part_0349
    gPool5p46_pool46_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0352 : BasePool := (.leaf ⟨((-1129, -6250, 1622), (6022,
    -425, 2554), (-2330,
    1930, 5815)), 1, 3, 20, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0353 : BasePool := (.leaf ⟨((6169, -1742, -1370), (-2050,
    -6025, -1570), (-842, 1906,
    -6215)), 1, 4, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0354 : BasePool := (.node gPool5p46_pool46_part_0352
    gPool5p46_pool46_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0355 : BasePool := (.node gPool5p46_pool46_part_0351
    gPool5p46_pool46_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0356 : BasePool := (.leaf ⟨((5977, -2186, 1570), (86,
    3977,
    5210), (-2690,
    -4730, 3655)), 1, 4, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0357 : BasePool := (.leaf ⟨((4345, -3410, -3530), (-4898,
    -2711, -3410), (314, 4898,
    -4345)), 1, 4, 19, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0358 : BasePool := (.node gPool5p46_pool46_part_0356
    gPool5p46_pool46_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0359 : BasePool := (.leaf ⟨((-5161, -502, 4010), (-2710,
    5255, -2830), (-2998,
    -3886, -4345)), 1, 4, 20, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0360 : BasePool := (.leaf ⟨((775, 1762, -6266), (6350,
    -1591, 338), (-1430, -6110,
    -1895)), 1, 6, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0361 : BasePool := (.node gPool5p46_pool46_part_0359
    gPool5p46_pool46_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0362 : BasePool := (.node gPool5p46_pool46_part_0358
    gPool5p46_pool46_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0363 : BasePool := (.node gPool5p46_pool46_part_0355
    gPool5p46_pool46_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0364 : BasePool := (.leaf ⟨((-4535, -2186, 4198), (-170,
    -5735,
    -3170), (4730, -2302, 3911)), 1, 6, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0365 : BasePool := (.leaf ⟨((-775, -6358, 1394), (4250,
    569,
    4958),
    (-4930, 1490, 4055)), 1, 6, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0366 : BasePool := (.node gPool5p46_pool46_part_0364
    gPool5p46_pool46_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0367 : BasePool := (.leaf ⟨((-4985, -4046, -1322),
    (-4130,
    4105,
    3010), (-1030, 3122, -5671)), 1, 6, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0368 : BasePool := (.leaf ⟨((5545, 2266, 2662), (-1430,
    6025,
    -2150), (-3190, 1238, 5591)), 1, 6, 19, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0369 : BasePool := (.node gPool5p46_pool46_part_0367
    gPool5p46_pool46_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0370 : BasePool := (.node gPool5p46_pool46_part_0366
    gPool5p46_pool46_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0371 : BasePool := (.leaf ⟨((-5255, 2830, 2710),
    (-1570, 2633, -5794), (-3590, -5294, -1433)), 1, 6, 20, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0372 : BasePool := (.leaf ⟨((4265, 2270, -4430),
    (3278, -5671, 250), (-3746, -2378, -4825)), 2, 1, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0373 : BasePool := (.node gPool5p46_pool46_part_0371
    gPool5p46_pool46_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0374 : BasePool := (.leaf ⟨((4583, 4394, 1630),
    (394, -2633, 5990), (4670, -4090, -2105)), 2, 1, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0375 : BasePool := (.leaf ⟨((-6089, -2402, 350), (-770,
    1015, -6430), (2302, -6014, -1225)), 2, 1, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0376 : BasePool := (.node gPool5p46_pool46_part_0374
    gPool5p46_pool46_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0377 : BasePool := (.node gPool5p46_pool46_part_0373
    gPool5p46_pool46_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0378 : BasePool := (.node gPool5p46_pool46_part_0370
    gPool5p46_pool46_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0379 : BasePool := (.node gPool5p46_pool46_part_0363
    gPool5p46_pool46_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0380 : BasePool := (.node gPool5p46_pool46_part_0348
    gPool5p46_pool46_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0381 : BasePool := (.node gPool5p46_pool46_part_0317
    gPool5p46_pool46_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0382 : BasePool := (.leaf ⟨((-1465, -3670, 5230), (-838,
    -5209, -3890), (6334, -1538, 695)), 2, 1, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0383 : BasePool := (.leaf ⟨((2935, -3170, -4930), (1454,
    5735, -2822), (5678, 170, 3271)), 2, 3, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0384 : BasePool := (.node gPool5p46_pool46_part_0382
    gPool5p46_pool46_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0385 : BasePool := (.leaf ⟨((-3977, -4730, 2186), (5210,
    -3655, 1570), (86, 2690, 5977)), 2, 3, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0386 : BasePool := (.leaf ⟨((5623, -1010, -3214), (2350,
    -3305, 5150), (-2414, -5570, -2473)), 2, 3, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0387 : BasePool := (.node gPool5p46_pool46_part_0385
    gPool5p46_pool46_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0388 : BasePool := (.node gPool5p46_pool46_part_0384
    gPool5p46_pool46_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0389 : BasePool := (.leaf ⟨((4073, 2450, -4514), (-5090,
    2695, -3130), (686, 5450, 3577)), 2, 3, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0390 : BasePool := (.leaf ⟨((-1625, 70, 6350), (-2086,
    6185,
    -602), (-5998, -2170, -1511)), 2, 3, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0391 : BasePool := (.node gPool5p46_pool46_part_0389
    gPool5p46_pool46_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0392 : BasePool := (.leaf ⟨((-5161, -3250, -2402), (-302,
    -3575, 5486), (-4030, 4430, 2665)), 2, 3, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0393 : BasePool := (.leaf ⟨((3449, 5210, -1982), (218,
    -2455, -6074), (-5570, 3130, -1465)), 2, 3, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0394 : BasePool := (.node gPool5p46_pool46_part_0392
    gPool5p46_pool46_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0395 : BasePool := (.node gPool5p46_pool46_part_0391
    gPool5p46_pool46_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0396 : BasePool := (.node gPool5p46_pool46_part_0388
    gPool5p46_pool46_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0397 : BasePool := (.leaf ⟨((-6313, 1034, -1430), (-1034,
    2137, 6110), (1430, 6110, -1895)),
    2, 4, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0398 : BasePool := (.leaf ⟨((-2567, -5294, -2890), (-706,
    3383, -5570), (5990, -1870, -1895)), 2, 4,
    5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0399 : BasePool := (.node gPool5p46_pool46_part_0397
    gPool5p46_pool46_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0400 : BasePool := (.leaf ⟨((5063, -334, 4150), (-2834,
    -5063, 3050), (3050, -4150, -4055)), 2,
    4, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0401 : BasePool := (.leaf ⟨((-6391, 638, -1310), (-910,
    2855, 5830), (1138, 5866, -2695)), 2, 4, 17,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0402 : BasePool := (.node gPool5p46_pool46_part_0400
    gPool5p46_pool46_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0403 : BasePool := (.node gPool5p46_pool46_part_0399
    gPool5p46_pool46_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0404 : BasePool := (.leaf ⟨((-5161, 3998, -590), (1630,
    2935, 5630), (3698, 4286, -3305)),
    2, 4, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0405 : BasePool := (.leaf ⟨((3095, 1622, -5546), (-310,
    6329, 1678), (5770, -530, 3065)), 2, 6, 6,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0406 : BasePool := (.node gPool5p46_pool46_part_0404
    gPool5p46_pool46_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0407 : BasePool := (.leaf ⟨((5705, 2978, 1246), (-610,
    3479,
    -5522), (-3170, 4690, 3305)), 2, 6, 8,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0408 : BasePool := (.leaf ⟨((-2345, -5762, 2066), (-3010,
    -841, -5762), (5330, -3010, -2345)), 2, 6, 9,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0409 : BasePool := (.node gPool5p46_pool46_part_0407
    gPool5p46_pool46_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0410 : BasePool := (.node gPool5p46_pool46_part_0406
    gPool5p46_pool46_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0411 : BasePool := (.node gPool5p46_pool46_part_0403
    gPool5p46_pool46_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0412 : BasePool := (.node gPool5p46_pool46_part_0396
    gPool5p46_pool46_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0413 : BasePool := (.leaf ⟨((3065, 4298, 3886), (3430,
    -4889, 2702), (4670,
    770, -4535)), 2, 6, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0414 : BasePool := (.leaf ⟨((-1735, -4594, 4342), (4030,
    2665, 4430), (-4870, 3842,
    2119)), 2, 6, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0415 : BasePool := (.node gPool5p46_pool46_part_0413
    gPool5p46_pool46_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0416 : BasePool := (.leaf ⟨((-4375, 434, -4862), (-4430,
    -3095, 3710), (-2050,
    5762, 2359)), 2, 6, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0417 : BasePool := (.leaf ⟨((5095, -3890, 1370), (530,
    2777,
    5914), (-4090, -4486,
    2473)), 2, 6, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0418 : BasePool := (.node gPool5p46_pool46_part_0416
    gPool5p46_pool46_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0419 : BasePool := (.node gPool5p46_pool46_part_0415
    gPool5p46_pool46_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0420 : BasePool := (.leaf ⟨((-1945, -5810, 2330), (5902,
    -889, 2710),
    (-2086, 2902, 5495)), 3, 1, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0421 : BasePool := (.leaf ⟨((1415, -2030, -6070), (5678,
    -2471, 2150), (-2954,
    -5722, 1225)), 3, 1, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0422 : BasePool := (.node gPool5p46_pool46_part_0420
    gPool5p46_pool46_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0423 : BasePool := (.leaf ⟨((5495, -1190, -3370), (-1478,
    4871, -4130),
    (3254, 4222, 3815)), 3, 1, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0424 : BasePool := (.leaf ⟨((-1415, -2770, 5770), (2018,
    -5801, -2290),
    (6074, 1282, 2105)), 3, 1, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0425 : BasePool := (.node gPool5p46_pool46_part_0423
    gPool5p46_pool46_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0426 : BasePool := (.node gPool5p46_pool46_part_0422
    gPool5p46_pool46_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0427 : BasePool := (.node gPool5p46_pool46_part_0419
    gPool5p46_pool46_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0428 : BasePool := (.leaf ⟨((2759, 4270, -4138),
    (-5362, -185, -3766), (-2570, 4970, 3415)), 3, 2, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0429 : BasePool := (.leaf ⟨((-3911, 4730, 2302), (-4198,
    -4535, 2186), (3170, -170, 5735)), 3, 2, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0430 : BasePool := (.node gPool5p46_pool46_part_0428
    gPool5p46_pool46_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0431 : BasePool := (.leaf ⟨((1735, 6230, -1070), (-6314,
    1655, -602), (-302, 1190, 6439)), 3, 2, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0432 : BasePool := (.leaf ⟨((-5305, 1030, 3710), (1126,
    6455,
    -182), (-3682, 490, -5401)), 3, 2, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0433 : BasePool := (.node gPool5p46_pool46_part_0431
    gPool5p46_pool46_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0434 : BasePool := (.node gPool5p46_pool46_part_0430
    gPool5p46_pool46_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0435 : BasePool := (.leaf ⟨((4007, -2030, -4774),
    (-3710, 3095, -4430), (3626, 5410, 743)), 3, 2, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0436 : BasePool := (.leaf ⟨((-313, 6190, -2134), (-2290,
    -2105, -5770), (-6134, 470, 2263)), 3, 2, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0437 : BasePool := (.node gPool5p46_pool46_part_0435
    gPool5p46_pool46_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0438 : BasePool := (.leaf ⟨((2759, 310, -5938), (5462,
    2455, 2666), (2350, -6070, 775)), 3, 2, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0439 : BasePool := (.leaf ⟨((-3689, -5410, -302), (-4802,
    3095,
    3214), (-2510, 2030, -5705)), 3, 2, 19, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0440 : BasePool := (.node gPool5p46_pool46_part_0438
    gPool5p46_pool46_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0441 : BasePool := (.node gPool5p46_pool46_part_0437
    gPool5p46_pool46_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0442 : BasePool := (.node gPool5p46_pool46_part_0434
    gPool5p46_pool46_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0443 : BasePool := (.node gPool5p46_pool46_part_0427
    gPool5p46_pool46_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0444 : BasePool := (.node gPool5p46_pool46_part_0412
    gPool5p46_pool46_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0445 : BasePool := (.leaf ⟨((3767, -2750, -4606), (5090,
    55,
    4130), (-1694, -5950, 2167)), 3, 3, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0446 : BasePool := (.leaf ⟨((-4615,
    -2330, -4030), (-1514, -4615, 4402), (-4402, 4030, 2711)), 3, 3, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0447 : BasePool := (.node gPool5p46_pool46_part_0445
    gPool5p46_pool46_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0448 : BasePool := (.leaf ⟨((3575, 4570, 3050), (-5494,
    2935, 2042), (58, -3670, 5431)), 3, 3, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0449 : BasePool := (.leaf ⟨((5255,
    1930, 3410), (-470, -5353, 3754), (3890, -3254, -4153)), 3, 6, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0450 : BasePool := (.node gPool5p46_pool46_part_0448
    gPool5p46_pool46_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0451 : BasePool := (.node gPool5p46_pool46_part_0447
    gPool5p46_pool46_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0452 : BasePool := (.leaf ⟨((-5735, 2186, 2302), (170,
    -4535, 4730), (3170, 4198, 3911)), 3, 6, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0453 : BasePool := (.leaf ⟨((-6055,
    2050, -1450), (2510, 5047, -3346), (70, -3646, -5447)), 3, 6, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0454 : BasePool := (.node gPool5p46_pool46_part_0452
    gPool5p46_pool46_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0455 : BasePool := (.leaf ⟨((-5545,
    -770, 3410), (-3410, -217, -5594), (770, -6506, -217)), 3, 6, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0456 : BasePool := (.leaf ⟨((-1465, -6074,
    1982), (-3130, 2455, 5210), (-5570, 218, -3449)), 3, 6, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0457 : BasePool := (.node gPool5p46_pool46_part_0455
    gPool5p46_pool46_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0458 : BasePool := (.node gPool5p46_pool46_part_0454
    gPool5p46_pool46_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0459 : BasePool := (.node gPool5p46_pool46_part_0451
    gPool5p46_pool46_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0460 : BasePool := (.leaf ⟨((-3865, -4502, 2786), (3130,
    839, 5698), (-4270, 4690, 1655)), 3, 6, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0461 : BasePool := (.leaf ⟨((-5575, -2534, -2338),
    (-3430,
    3625, 4250), (-350, 4838, -4409)), 3, 6, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0462 : BasePool := (.node gPool5p46_pool46_part_0460
    gPool5p46_pool46_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0463 : BasePool := (.leaf ⟨((-1015, -3242, 5606), (5530,
    2519, 2458), (-3370, 5110, 2345)), 3, 6, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0464 : BasePool := (.leaf ⟨((1625, 5782, -2626), (-4550,
    2951, 3682), (4430, 910, 4745)), 3, 6, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0465 : BasePool := (.node gPool5p46_pool46_part_0463
    gPool5p46_pool46_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0466 : BasePool := (.node gPool5p46_pool46_part_0462
    gPool5p46_pool46_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0467 : BasePool := (.leaf ⟨((-1625, -2086, 5998), (-70,
    -6185, -2170), (6350, -602, 1511)), 3, 6, 19, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0468 : BasePool := (.leaf ⟨((5735, -170, -3170), (2822,
    3271, 4930), (1454, -5678, 2935)), 4, 1, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0469 : BasePool := (.node gPool5p46_pool46_part_0467
    gPool5p46_pool46_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0470 : BasePool := (.leaf ⟨((6439, 602, 1070), (1190,
    -1655,
    -6230), (-302, 6314, -1735)), 4, 1, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0471 : BasePool := (.leaf ⟨((-5753, 446, 3110), (754,
    -6103,
    2270), (3050, 2350, 5305)), 4, 1, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0472 : BasePool := (.node gPool5p46_pool46_part_0470
    gPool5p46_pool46_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0473 : BasePool := (.node gPool5p46_pool46_part_0469
    gPool5p46_pool46_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0474 : BasePool := (.node gPool5p46_pool46_part_0466
    gPool5p46_pool46_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0475 : BasePool := (.node gPool5p46_pool46_part_0459
    gPool5p46_pool46_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0476 : BasePool := (.leaf ⟨((-3095, -5410, 2030), (4802,
    -3689, -2510), (3214, 302, 5705)),
    4, 1, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0477 : BasePool := (.leaf ⟨((5801, 118, -3050), (2890,
    1895,
    5570), (982, -6274, 1625)), 4, 1, 20,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0478 : BasePool := (.node gPool5p46_pool46_part_0476
    gPool5p46_pool46_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0479 : BasePool := (.leaf ⟨((-3815, -3370, 4130), (3254,
    -5495, -1478), (4222, 1190, 4871)), 4, 2,
    10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0480 : BasePool := (.leaf ⟨((6151, -1030, 2018), (-2182,
    -4265, 4474), (610, -4870, -4345)), 4, 2, 11,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0481 : BasePool := (.node gPool5p46_pool46_part_0479
    gPool5p46_pool46_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0482 : BasePool := (.node gPool5p46_pool46_part_0478
    gPool5p46_pool46_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0483 : BasePool := (.leaf ⟨((1447, 2570, -5854), (-6250,
    -695, -1850), (-1346, 5990, 2297)),
    4, 2, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0484 : BasePool := (.leaf ⟨((-5753, 3050, -754), (3110,
    5305, -2270), (-446, -2350, -6103)), 4, 2,
    16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0485 : BasePool := (.node gPool5p46_pool46_part_0483
    gPool5p46_pool46_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0486 : BasePool := (.leaf ⟨((5207, -1850, 3526), (-250,
    -5945, -2750), (3974, 2050, -4793)), 4,
    2, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0487 : BasePool := (.leaf ⟨((-5705, 2030, 2510), (-3214,
    -3095, -4802), (-302, -5410, 3689)), 4, 2,
    16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0488 : BasePool := (.node gPool5p46_pool46_part_0486
    gPool5p46_pool46_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0489 : BasePool := (.node gPool5p46_pool46_part_0485
    gPool5p46_pool46_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0490 : BasePool := (.node gPool5p46_pool46_part_0482
    gPool5p46_pool46_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0491 : BasePool := (.leaf ⟨((-6473, -1030, 86), (310,
    -2455,
    -6070), (986,
    -5990, 2473)), 4, 2, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0492 : BasePool := (.leaf ⟨((3767, 5350, 394), (4310,
    -3305,
    3670), (3194, -1850,
    -5417)), 4, 3, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0493 : BasePool := (.node gPool5p46_pool46_part_0491
    gPool5p46_pool46_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0494 : BasePool := (.leaf ⟨((-1399, -530, 6382), (-5518,
    3415, -926), (-3250,
    -5570, -1175)), 4, 3, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0495 : BasePool := (.leaf ⟨((1609, 3410, -5362), (238,
    5495,
    3566), (6350, -1070,
    1225)), 4, 3, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0496 : BasePool := (.node gPool5p46_pool46_part_0494
    gPool5p46_pool46_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0497 : BasePool := (.node gPool5p46_pool46_part_0493
    gPool5p46_pool46_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0498 : BasePool := (.leaf ⟨((2167, 1694, -5950), (4606,
    3767, 2750), (4130,
    -5090, 55)), 4, 4, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0499 : BasePool := (.leaf ⟨((233, 6406, -1370), (-106,
    -1367, -6410), (-6550, 250,
    55)), 4, 4, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0500 : BasePool := (.node gPool5p46_pool46_part_0498
    gPool5p46_pool46_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0501 : BasePool := (.leaf ⟨((2665, 4430, -4030), (-3842,
    -2119, -4870), (-4594,
    4342, 1735)), 4, 4, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0502 : BasePool := (.leaf ⟨((-569, -2458, 6050), (-4150,
    4825, 1570), (-5042, -3694,
    -1975)), 4, 4, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0503 : BasePool := (.node gPool5p46_pool46_part_0501
    gPool5p46_pool46_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0504 : BasePool := (.node gPool5p46_pool46_part_0500
    gPool5p46_pool46_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0505 : BasePool := (.node gPool5p46_pool46_part_0497
    gPool5p46_pool46_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0506 : BasePool := (.node gPool5p46_pool46_part_0490
    gPool5p46_pool46_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0507 : BasePool := (.node gPool5p46_pool46_part_0475
    gPool5p46_pool46_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0508 : BasePool := (.node gPool5p46_pool46_part_0444
    gPool5p46_pool46_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0509 : BasePool := (.node gPool5p46_pool46_part_0381
    gPool5p46_pool46_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p46_pool46_part_0510 : BasePool := (.node gPool5p46_pool46_part_0254
    gPool5p46_pool46_part_0509)

/-- Generated certificate root. -/
noncomputable def pool46 : BasePool := gPool5p46_pool46_part_0510

theorem pool46_ok : poolValid 19 23 dirs19 dirs23 pool46 = true := by
  decide +kernel

end Sun273568.Quad.Geo5
