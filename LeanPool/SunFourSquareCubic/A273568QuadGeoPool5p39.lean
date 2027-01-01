/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable5

/-! # Quad Geo Pool5p39 -/

@[expose] public section

namespace Sun273568.Quad.Geo5
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool39` for the quad geo pool5p39 case. -/
noncomputable abbrev gPool5p39_pool39_part_0000 : BasePool := (.leaf ⟨((-55, -2750, 5950), (5090,
    -3767, -1694), (4130, 4606, 2167)), 4, 6, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0001 : BasePool := (.leaf ⟨((2695, -1138, -5866), (1310,
    6391,
    -638), (5830, -910, 2855)), 4, 6, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0002 : BasePool := (.node gPool5p39_pool39_part_0000
    gPool5p39_pool39_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0003 : BasePool := (.leaf ⟨((-2855, 4310, -4030), (-5210,
    -3943, -526), (-2770, 2974, 5143)), 4, 6, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0004 : BasePool := (.leaf ⟨((5495, 2974, -1982), (-770,
    4535,
    4670), (3490, -3682, 4151)), 4, 6, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0005 : BasePool := (.node gPool5p39_pool39_part_0003
    gPool5p39_pool39_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0006 : BasePool := (.node gPool5p39_pool39_part_0002
    gPool5p39_pool39_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0007 : BasePool := (.leaf ⟨((4345, 4670, -1510),
    (1310, -3047, -5654), (-4730, 3446, -2953)), 4, 6, 20, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0008 : BasePool := (.leaf ⟨((-2755, -2660, -5320),
    (2660, -5795, 1520), (-5320, -1520, 3515)), 3, 0, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0009 : BasePool := (.node gPool5p39_pool39_part_0007
    gPool5p39_pool39_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0010 : BasePool := (.leaf ⟨((-4541, 3800,
    -2812), (4712, 3325, -3116), (-380, -4180, -5035)), 4, 3, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0011 : BasePool := (.leaf ⟨((5945, -2570,
    -1010), (530, 3415, -5570), (2710, 4970, 3305)), 4, 0, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0012 : BasePool := (.node gPool5p39_pool39_part_0010
    gPool5p39_pool39_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0013 : BasePool := (.node gPool5p39_pool39_part_0009
    gPool5p39_pool39_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0014 : BasePool := (.node gPool5p39_pool39_part_0006
    gPool5p39_pool39_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0015 : BasePool := (.leaf ⟨((-405, -5892, 2844), (-3780,
    -2115, -4920), (5340, -1944, -3267)), 0, 5, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0016 : BasePool := (.leaf ⟨((3655, 2170, 4990), (-1570,
    -5335, 3470), (5210, -3130, -2455)), 1, 0, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0017 : BasePool := (.node gPool5p39_pool39_part_0015
    gPool5p39_pool39_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0018 : BasePool := (.leaf ⟨((-1895, 6190, -1030), (5990,
    2105, 1630), (1870, -470, -6265)), 2, 0, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0019 : BasePool := (.leaf ⟨((6055, -2450, -550), (-550,
    -2695, 5950), (-2450, -5450, -2695)), 2, 0, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0020 : BasePool := (.node gPool5p39_pool39_part_0018
    gPool5p39_pool39_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0021 : BasePool := (.node gPool5p39_pool39_part_0017
    gPool5p39_pool39_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0022 : BasePool := (.leaf ⟨((5705, -2510, -2030), (2390,
    6055, -770), (2170, -70, 6185)), 4, 0, 19, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0023 : BasePool := (.leaf ⟨((-765, 1080, -6420), (-1896,
    6147, 1260), (6228, 2004, -405)), 0, 1, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0024 : BasePool := (.node gPool5p39_pool39_part_0022
    gPool5p39_pool39_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0025 : BasePool := (.leaf ⟨((981, -2700, -5892), (5460,
    3555, -720), (3492, -4800, 2781)), 0, 2, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0026 : BasePool := (.leaf ⟨((-357, 4176, 5040), (-5040,
    3045, -2880), (-4176, -4032, 3045)), 0, 4, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0027 : BasePool := (.node gPool5p39_pool39_part_0025
    gPool5p39_pool39_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0028 : BasePool := (.node gPool5p39_pool39_part_0024
    gPool5p39_pool39_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0029 : BasePool := (.node gPool5p39_pool39_part_0021
    gPool5p39_pool39_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0030 : BasePool := (.node gPool5p39_pool39_part_0014
    gPool5p39_pool39_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0031 : BasePool := (.leaf ⟨((4515, 2880, 3780), (-4176,
    4893, 1260), (-2268, -3276, 5205)),
    0, 4, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0032 : BasePool := (.leaf ⟨((3095, 3710, 4430), (-3110,
    5305, -2270), (-4870, -1030, 4265)), 1, 0,
    13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0033 : BasePool := (.node gPool5p39_pool39_part_0031
    gPool5p39_pool39_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0034 : BasePool := (.leaf ⟨((-453, 3096, 5760), (-6120,
    -2235, 720), (2304, -5328, 3045)), 0, 1,
    5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0035 : BasePool := (.leaf ⟨((-4029, 3528, 3780), (-3528,
    -5379, 1260), (3780, -1260, 5205)), 0, 1, 5,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0036 : BasePool := (.node gPool5p39_pool39_part_0034
    gPool5p39_pool39_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0037 : BasePool := (.node gPool5p39_pool39_part_0033
    gPool5p39_pool39_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0038 : BasePool := (.leaf ⟨((3267, -5340, 1944), (2844,
    -405, -5892), (4920, 3780, 2115)),
    0, 3, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0039 : BasePool := (.leaf ⟨((3555, -2220, 5040), (-2700,
    -5931, -708), (4800, -1692, -4131)), 0, 5,
    19, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0040 : BasePool := (.node gPool5p39_pool39_part_0038
    gPool5p39_pool39_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0041 : BasePool := (.leaf ⟨((3045, 720, -5760), (720,
    -6501,
    -432), (-5760, -432, -3099)), 0, 6,
    15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0042 : BasePool := (.leaf ⟨((-1337, 1030, 6334), (-3850,
    -5305, 50), (5134, -3710, 1687)), 1, 2, 4,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0043 : BasePool := (.node gPool5p39_pool39_part_0041
    gPool5p39_pool39_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0044 : BasePool := (.node gPool5p39_pool39_part_0040
    gPool5p39_pool39_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0045 : BasePool := (.node gPool5p39_pool39_part_0037
    gPool5p39_pool39_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0046 : BasePool := (.leaf ⟨((-3049, -490, -5782), (5782,
    295, -3074), (490, -6530,
    295)), 1, 2, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0047 : BasePool := (.leaf ⟨((-1289, 610, -6398), (6098,
    -1945, -1414), (-2030, -6230,
    -185)), 1, 3, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0048 : BasePool := (.node gPool5p39_pool39_part_0046
    gPool5p39_pool39_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0049 : BasePool := (.leaf ⟨((2951, 2282, 5390), (5530,
    -3065, -1730), (1918, 5326,
    -3305)), 1, 4, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0050 : BasePool := (.leaf ⟨((-3143, 5074, 2710), (-4274,
    7,
    -4970), (-3850, -4150, 3305)),
    1, 4, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0051 : BasePool := (.node gPool5p39_pool39_part_0049
    gPool5p39_pool39_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0052 : BasePool := (.node gPool5p39_pool39_part_0048
    gPool5p39_pool39_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0053 : BasePool := (.leaf ⟨((3625, 2350, 4930), (-5458,
    1769, 3170), (-194, -5858,
    2935)), 1, 4, 19, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0054 : BasePool := (.leaf ⟨((1927, -4286, -4570), (4814,
    4073, -1790), (4010, -2830,
    4345)), 2, 4, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0055 : BasePool := (.node gPool5p39_pool39_part_0053
    gPool5p39_pool39_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0056 : BasePool := (.leaf ⟨((4103, 146, 5110), (-146,
    6553,
    -70), (-5110, -70,
    4105)), 2, 4, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0057 : BasePool := (.leaf ⟨((5335, 142, 3806), (3470,
    2519,
    -4958), (-1570, 6050, 1975)),
    2, 5, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0058 : BasePool := (.node gPool5p39_pool39_part_0056
    gPool5p39_pool39_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0059 : BasePool := (.node gPool5p39_pool39_part_0055
    gPool5p39_pool39_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0060 : BasePool := (.node gPool5p39_pool39_part_0052
    gPool5p39_pool39_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0061 : BasePool := (.node gPool5p39_pool39_part_0045
    gPool5p39_pool39_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0062 : BasePool := (.node gPool5p39_pool39_part_0030
    gPool5p39_pool39_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0063 : BasePool := (.leaf ⟨((5209, 3038, -2570), (370,
    -4585, -4670), (-3962, 3566, -3815)), 3, 4, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0064 : BasePool := (.leaf ⟨((-6055, -1214, 2198), (-1630,
    6265, -1030), (-1910, -1498, -6089)), 3, 5, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0065 : BasePool := (.node gPool5p39_pool39_part_0063
    gPool5p39_pool39_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0066 : BasePool := (.leaf ⟨((55, -6358, 1594), (6410,
    -281, -1342), (1370, 1570, 6215)), 3, 6, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0067 : BasePool := (.leaf ⟨((295, 4310, -4930), (-842,
    4919,
    4250), (6494, 442, 775)), 4, 1, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0068 : BasePool := (.node gPool5p39_pool39_part_0066
    gPool5p39_pool39_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0069 : BasePool := (.node gPool5p39_pool39_part_0065
    gPool5p39_pool39_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0070 : BasePool := (.leaf ⟨((-2665, -1370, 5830), (5882,
    601, 2830), (-1126, 6382, 985)), 4, 1, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0071 : BasePool := (.leaf ⟨((3047, -1310, -5654), (-4670,
    -4345,
    -1510), (-3446, 4730, -2953)), 4, 2, 19, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0072 : BasePool := (.node gPool5p39_pool39_part_0070
    gPool5p39_pool39_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0073 : BasePool := (.leaf ⟨((-1289, -5110, -3898), (1498,
    -4105, 4886), (-6250, 70, 1975)), 4, 3, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0074 : BasePool := (.leaf ⟨((5545, -3190, 1430), (1430,
    -377,
    -6386), (3190, 5714, 377)), 4, 5, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0075 : BasePool := (.node gPool5p39_pool39_part_0073
    gPool5p39_pool39_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0076 : BasePool := (.node gPool5p39_pool39_part_0072
    gPool5p39_pool39_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0077 : BasePool := (.node gPool5p39_pool39_part_0069
    gPool5p39_pool39_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0078 : BasePool := (.leaf ⟨((55, -6410, 1370),
    (5090, 905, 4030), (-4130, 1030, 4985)), 2, 0, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0079 : BasePool := (.leaf ⟨((-4745, -1370, -4310),
    (-3386,
    -3065, 4702), (-2998, 5630, 1511)), 1, 2, 19, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0080 : BasePool := (.node gPool5p39_pool39_part_0078
    gPool5p39_pool39_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0081 : BasePool := (.leaf ⟨((2935, -3670, -4570),
    (-2042, -5431, 3050), (-5494, 58, -3575)), 4, 1, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0082 : BasePool := (.leaf ⟨((-3065, 530, -5770), (-5794,
    -215, 3058), (58, 6530, 569)), 4, 2, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0083 : BasePool := (.node gPool5p39_pool39_part_0081
    gPool5p39_pool39_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0084 : BasePool := (.node gPool5p39_pool39_part_0080
    gPool5p39_pool39_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0085 : BasePool := (.leaf ⟨((-2681, -3490, -4858),
    (5858, -455, -2906), (1210, -5530, 3305)), 4, 2, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0086 : BasePool := (.leaf ⟨((-2455, -4670, 3890),
    (-1030, -3815, -5230), (5990, -2570, 695)), 3, 0, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0087 : BasePool := (.node gPool5p39_pool39_part_0085
    gPool5p39_pool39_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0088 : BasePool := (.leaf ⟨((-3751, -5182,
    -1430), (3250, -3575, 4430), (-4282, 1826, 4615)), 2, 4, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0089 : BasePool := (.leaf ⟨((-985, 2830, -5830),
    (6382, -601, -1370), (-1126, -5882, -2665)), 3, 4, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0090 : BasePool := (.node gPool5p39_pool39_part_0088
    gPool5p39_pool39_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0091 : BasePool := (.node gPool5p39_pool39_part_0087
    gPool5p39_pool39_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0092 : BasePool := (.node gPool5p39_pool39_part_0084
    gPool5p39_pool39_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0093 : BasePool := (.node gPool5p39_pool39_part_0077
    gPool5p39_pool39_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0094 : BasePool := (.leaf ⟨((-1975, -6050, 1570), (5042,
    -569, 4150), (-3694, 2458, 4825)), 4, 1, 19, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0095 : BasePool := (.leaf ⟨((-985, -4730, -4430), (2966,
    3655, -4562), (5762, -2690, 1591)), 4, 2, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0096 : BasePool := (.node gPool5p39_pool39_part_0094
    gPool5p39_pool39_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0097 : BasePool := (.leaf ⟨((-475, -3800, 5320), (5320,
    -3325, -1900), (3800, 4180, 3325)), 4, 0, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0098 : BasePool := (.leaf ⟨((-3705, 5130, 1710), (3078,
    3705, -4446), (-4446, -1710, -4503)), 0, 2, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0099 : BasePool := (.node gPool5p39_pool39_part_0097
    gPool5p39_pool39_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0100 : BasePool := (.node gPool5p39_pool39_part_0096
    gPool5p39_pool39_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0101 : BasePool := (.leaf ⟨((-4265, -4870, 1030), (842,
    631,
    6470), (-4906, 4342, 215)), 3, 1, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0102 : BasePool := (.leaf ⟨((-1955, -3680, 5060), (-5888,
    2875, -184), (-2116, -4600, -4163)), 2, 2, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0103 : BasePool := (.node gPool5p39_pool39_part_0101
    gPool5p39_pool39_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0104 : BasePool := (.leaf ⟨((5035, -4180, 380), (3572,
    4579,
    3040), (-2204, -2128, 5795)), 4, 4, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0105 : BasePool := (.leaf ⟨((3197, 4600, -3404), (-5704,
    2875, -1472), (460, 3680, 5405)), 4, 2, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0106 : BasePool := (.node gPool5p39_pool39_part_0104
    gPool5p39_pool39_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0107 : BasePool := (.node gPool5p39_pool39_part_0103
    gPool5p39_pool39_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0108 : BasePool := (.node gPool5p39_pool39_part_0100
    gPool5p39_pool39_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0109 : BasePool := (.leaf ⟨((5035, -4180, -380), (-3116,
    -3325, -4712), (2812, 3800,
    -4541)), 3, 3, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0110 : BasePool := (.leaf ⟨((-695, -5230, 3890), (2570,
    -3815, -4670), (5990, 1030,
    2455)), 4, 0, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0111 : BasePool := (.node gPool5p39_pool39_part_0109
    gPool5p39_pool39_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0112 : BasePool := (.leaf ⟨((-5465, -3470, -1030),
    (-2330,
    1945, 5810), (-2770,
    5210, -2855)), 2, 0, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0113 : BasePool := (.leaf ⟨((6165, -2220, 180), (-2196,
    -6147, -600), (372, 504,
    -6525)), 0, 4, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0114 : BasePool := (.node gPool5p39_pool39_part_0112
    gPool5p39_pool39_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0115 : BasePool := (.node gPool5p39_pool39_part_0111
    gPool5p39_pool39_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0116 : BasePool := (.leaf ⟨((-2853, 504, 5880), (-5880,
    315,
    -2880), (-504,
    -6528, 315)), 0, 4, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0117 : BasePool := (.leaf ⟨((5735, 170, -3170), (2186,
    4535,
    4198), (2302, -4730,
    3911)), 2, 2, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0118 : BasePool := (.node gPool5p39_pool39_part_0116
    gPool5p39_pool39_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0119 : BasePool := (.leaf ⟨((2345, 5330, 3010), (2066,
    2345,
    -5762), (-5762, 3010,
    -841)), 2, 2, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0120 : BasePool := (.leaf ⟨((-3865, -4270, 3130), (2786,
    1655, 5698), (-4502, 4690, 839)),
    2, 2, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0121 : BasePool := (.node gPool5p39_pool39_part_0119
    gPool5p39_pool39_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0122 : BasePool := (.node gPool5p39_pool39_part_0118
    gPool5p39_pool39_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0123 : BasePool := (.node gPool5p39_pool39_part_0115
    gPool5p39_pool39_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0124 : BasePool := (.node gPool5p39_pool39_part_0108
    gPool5p39_pool39_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0125 : BasePool := (.node gPool5p39_pool39_part_0093
    gPool5p39_pool39_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0126 : BasePool := (.node gPool5p39_pool39_part_0062
    gPool5p39_pool39_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0127 : BasePool := (.leaf ⟨((3095, -310, 5770),
    (-1622, -6329, 530), (5546, -1678, -3065)), 2, 4, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0128 : BasePool := (.leaf ⟨((6215, 2030, -470), (-2078,
    5929, -1870), (-154, 1922, 6265)), 2, 4, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0129 : BasePool := (.node gPool5p39_pool39_part_0127
    gPool5p39_pool39_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0130 : BasePool := (.leaf ⟨((4151, -4970, -1018),
    (2918, 3415, -4774), (4150, 2570, 4375)), 3, 3, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0131 : BasePool := (.leaf ⟨((-4889, 770, -4298), (2702,
    -4535, -3886), (-3430, -4670, 3065)), 3, 3, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0132 : BasePool := (.node gPool5p39_pool39_part_0130
    gPool5p39_pool39_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0133 : BasePool := (.node gPool5p39_pool39_part_0129
    gPool5p39_pool39_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0134 : BasePool := (.leaf ⟨((3815, 5278,
    746), (5230, -3529, -1778), (-1030, 1630, -6265)), 3, 6, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0135 : BasePool := (.leaf ⟨((-2057, 3374,
    -5230), (1826, 5593, 2890), (5950, -550, -2695)), 4, 1, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0136 : BasePool := (.node gPool5p39_pool39_part_0134
    gPool5p39_pool39_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0137 : BasePool := (.leaf ⟨((253, 3220,
    5704), (1196, -5635, 3128), (6440, 920, -805)), 1, 2, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0138 : BasePool := (.leaf ⟨((3515, 1520, -5320),
    (-3344, 5605, -608), (4408, 3040, 3781)), 1, 3, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0139 : BasePool := (.node gPool5p39_pool39_part_0137
    gPool5p39_pool39_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0140 : BasePool := (.node gPool5p39_pool39_part_0136
    gPool5p39_pool39_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0141 : BasePool := (.node gPool5p39_pool39_part_0133
    gPool5p39_pool39_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0142 : BasePool := (.leaf ⟨((-2695, -1310, 5830), (-4010,
    -4345, -2830), (4430, -4730, 985)), 4, 0, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0143 : BasePool := (.leaf ⟨((-1975, -70, 6250), (6050,
    1625,
    1930), (-1570, 6350, -425)), 2, 0, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0144 : BasePool := (.node gPool5p39_pool39_part_0142
    gPool5p39_pool39_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0145 : BasePool := (.leaf ⟨((-4937, 3250, -2834), (4030,
    1945, -4790), (-1534, -5350, -3463)), 1, 3, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0146 : BasePool := (.leaf ⟨((-2935, -1030, -5770),
    (-3526,
    5465, 818), (4682, 3470, -3001)), 1, 3, 19, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0147 : BasePool := (.node gPool5p39_pool39_part_0145
    gPool5p39_pool39_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0148 : BasePool := (.node gPool5p39_pool39_part_0144
    gPool5p39_pool39_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0149 : BasePool := (.leaf ⟨((-4985, 4030, -1370), (3922,
    3529, -3890), (-1654, -3778, -5095)), 1, 4, 11,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0150 : BasePool := (.leaf ⟨((-505, 6446, -1078), (770,
    -1015, -6430), (-6490, -622, -679)), 1, 6, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0151 : BasePool := (.node gPool5p39_pool39_part_0149
    gPool5p39_pool39_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0152 : BasePool := (.leaf ⟨((3575, 5258, -1594), (3050,
    -3481, -4642), (-4570, 1790, -4345)), 1, 6, 15,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0153 : BasePool := (.leaf ⟨((905, -4510, -4670), (3758,
    -3481, 4090), (-5294, -3242, 2105)), 2, 1, 1,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0154 : BasePool := (.node gPool5p39_pool39_part_0152
    gPool5p39_pool39_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0155 : BasePool := (.node gPool5p39_pool39_part_0151
    gPool5p39_pool39_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0156 : BasePool := (.node gPool5p39_pool39_part_0148
    gPool5p39_pool39_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0157 : BasePool := (.node gPool5p39_pool39_part_0141
    gPool5p39_pool39_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0158 : BasePool := (.leaf ⟨((-1799, -818, -6250), (-2510,
    6055, -70), (5782,
    2374, -1975)), 2, 4, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0159 : BasePool := (.leaf ⟨((2105, -2290, 5770), (-1282,
    5801, 2770), (-6074,
    -2018, 1415)), 2, 4, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0160 : BasePool := (.node gPool5p39_pool39_part_0158
    gPool5p39_pool39_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0161 : BasePool := (.leaf ⟨((5879, 2290, -1778), (2878,
    -5095, 2954), (-350,
    -3430, -5575)), 4, 2, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0162 : BasePool := (.leaf ⟨((-2407, 5110, -3326), (-6070,
    -2345, 790), (-574, 3370,
    5593)), 4, 2, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0163 : BasePool := (.node gPool5p39_pool39_part_0161
    gPool5p39_pool39_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0164 : BasePool := (.node gPool5p39_pool39_part_0160
    gPool5p39_pool39_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0165 : BasePool := (.leaf ⟨((-4697, -4570, 146), (-490,
    295,
    -6530), (4546,
    -4690, -553)), 4, 3, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0166 : BasePool := (.leaf ⟨((3689, -470, 5398), (1802,
    6265,
    -686), (-5110, 1870,
    3655)), 4, 3, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0167 : BasePool := (.node gPool5p39_pool39_part_0165
    gPool5p39_pool39_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0168 : BasePool := (.leaf ⟨((-55, -6410, -1370), (-6358,
    -281, 1570), (-1594,
    1342, -6215)), 4, 4, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0169 : BasePool := (.leaf ⟨((503, -2954, 5830), (-6454,
    697,
    910), (-1030, -5810,
    -2855)), 4, 4, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0170 : BasePool := (.node gPool5p39_pool39_part_0168
    gPool5p39_pool39_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0171 : BasePool := (.node gPool5p39_pool39_part_0167
    gPool5p39_pool39_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0172 : BasePool := (.node gPool5p39_pool39_part_0164
    gPool5p39_pool39_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0173 : BasePool := (.leaf ⟨((-2633, 4394, -4090), (-394,
    -4583,
    -4670), (-5990, -1630, 2105)), 4, 4, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0174 : BasePool := (.leaf ⟨((-2455, -1910, 5770), (5878,
    -2329,
    1730), (1546, 5822, 2585)), 4, 4, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0175 : BasePool := (.node gPool5p39_pool39_part_0173
    gPool5p39_pool39_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0176 : BasePool := (.leaf ⟨((6361, -1570, 202), (1202,
    5335,
    3614), (-1030, -3470, 5465)), 3, 3, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0177 : BasePool := (.leaf ⟨((3305, -1210, -5530), (4858,
    -2681,
    3490), (-2906, -5858, -455)), 1, 1, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0178 : BasePool := (.node gPool5p39_pool39_part_0176
    gPool5p39_pool39_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0179 : BasePool := (.node gPool5p39_pool39_part_0175
    gPool5p39_pool39_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0180 : BasePool := (.leaf ⟨((-3767, -2770, -4594),
    (-3890, -2455, 4670), (-3694, 5410, -233)), 4, 3, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0181 : BasePool := (.leaf ⟨((5035, 380, -4180), (-2812,
    -4541, -3800), (-3116, 4712, -3325)), 4, 1, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0182 : BasePool := (.node gPool5p39_pool39_part_0180
    gPool5p39_pool39_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0183 : BasePool := (.leaf ⟨((1513, 6266, 1190),
    (1366, -1513, 6230), (6230, -1190, -1655)), 4, 4, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0184 : BasePool := (.leaf ⟨((-2875, -4600, 3680), (184,
    -4163, -5060), (5888, -2116, 1955)), 1, 1, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0185 : BasePool := (.node gPool5p39_pool39_part_0183
    gPool5p39_pool39_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0186 : BasePool := (.node gPool5p39_pool39_part_0182
    gPool5p39_pool39_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0187 : BasePool := (.node gPool5p39_pool39_part_0179
    gPool5p39_pool39_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0188 : BasePool := (.node gPool5p39_pool39_part_0172
    gPool5p39_pool39_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0189 : BasePool := (.node gPool5p39_pool39_part_0157
    gPool5p39_pool39_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0190 : BasePool := (.leaf ⟨((1771, 3772, -5060), (-5428,
    -1771, -3220), (-3220, 5060, 2645)), 1, 4, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0191 : BasePool := (.leaf ⟨((-5405, -3680, 460), (3680,
    -5221, 1472), (-460, 1472, 6371)), 1, 5, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0192 : BasePool := (.node gPool5p39_pool39_part_0190
    gPool5p39_pool39_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0193 : BasePool := (.leaf ⟨((-3515, 1976, 5168), (-5320,
    475, -3800), (-1520, -6232, 1349)), 4, 5, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0194 : BasePool := (.leaf ⟨((2603, -380, 6004), (-2660,
    5795, 1520), (-5396, -3040, 2147)), 4, 2, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0195 : BasePool := (.node gPool5p39_pool39_part_0193
    gPool5p39_pool39_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0196 : BasePool := (.node gPool5p39_pool39_part_0192
    gPool5p39_pool39_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0197 : BasePool := (.leaf ⟨((-931, -6460, 608), (-6308,
    1045, 1444), (-1520, -380, -6365)), 1, 3, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0198 : BasePool := (.leaf ⟨((-1975, -6050, 1570), (70,
    1625,
    6350), (-6250, 1930, -425)), 4, 0, 19, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0199 : BasePool := (.node gPool5p39_pool39_part_0197
    gPool5p39_pool39_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0200 : BasePool := (.leaf ⟨((1225, 6070, -2150), (6350,
    -775, 1430), (1070, -2350, -6025)), 1, 0, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0201 : BasePool := (.leaf ⟨((1735, 1070, 6230), (4870,
    -4345, -610), (4030, 4790, -1945)), 4, 0, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0202 : BasePool := (.node gPool5p39_pool39_part_0200
    gPool5p39_pool39_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0203 : BasePool := (.node gPool5p39_pool39_part_0199
    gPool5p39_pool39_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0204 : BasePool := (.node gPool5p39_pool39_part_0196
    gPool5p39_pool39_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0205 : BasePool := (.leaf ⟨((4105, -3010, 4130), (5110,
    2345, -3370), (70, 5330, 3815)), 4, 0, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0206 : BasePool := (.leaf ⟨((5335, 1570, -3470), (2170,
    3655, 4990), (3130, -5210, 2455)), 1, 0, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0207 : BasePool := (.node gPool5p39_pool39_part_0205
    gPool5p39_pool39_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0208 : BasePool := (.leaf ⟨((455, 2330, 6110), (4430,
    -4615,
    1430), (4810, 4030, -1895)), 1, 0, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0209 : BasePool := (.leaf ⟨((5705, -2030, -2510), (2170,
    6185, -70), (2390, -770, 6055)), 4, 0, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0210 : BasePool := (.node gPool5p39_pool39_part_0208
    gPool5p39_pool39_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0211 : BasePool := (.node gPool5p39_pool39_part_0207
    gPool5p39_pool39_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0212 : BasePool := (.leaf ⟨((-4345, -2830, 4010), (-4730,
    985, -4430), (1310, -5830, -2695)), 1, 0, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0213 : BasePool := (.leaf ⟨((-2855, 910, 5830), (4310,
    4745,
    1370), (-4030, 4430, -2665)), 1, 0, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0214 : BasePool := (.node gPool5p39_pool39_part_0212
    gPool5p39_pool39_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0215 : BasePool := (.leaf ⟨((5305, -2270, -3110), (-1030,
    4265, -4870), (3710, 4430, 3095)), 1, 0, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0216 : BasePool := (.leaf ⟨((-3305, 590, -5630), (-1210,
    6295, 1370), (5530, 1730, -3065)), 3, 0, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0217 : BasePool := (.node gPool5p39_pool39_part_0215
    gPool5p39_pool39_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0218 : BasePool := (.node gPool5p39_pool39_part_0214
    gPool5p39_pool39_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0219 : BasePool := (.node gPool5p39_pool39_part_0211
    gPool5p39_pool39_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0220 : BasePool := (.node gPool5p39_pool39_part_0204
    gPool5p39_pool39_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0221 : BasePool := (.leaf ⟨((-3305, 3110, -4730), (-5390,
    -55, 3730), (1730, 5770,
    2585)), 3, 0, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0222 : BasePool := (.leaf ⟨((-3305, 3170, 4690), (3670,
    -2935, 4570), (4310, 4930, -295)),
    3, 0, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0223 : BasePool := (.node gPool5p39_pool39_part_0221
    gPool5p39_pool39_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0224 : BasePool := (.leaf ⟨((-3655, -4730, 2690), (1870,
    -4135, -4730), (5110, -1870,
    3655)), 3, 0, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0225 : BasePool := (.leaf ⟨((455, -2330, -6110), (-4430,
    -4615, 1430), (-4810, 4030,
    -1895)), 4, 0, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0226 : BasePool := (.node gPool5p39_pool39_part_0224
    gPool5p39_pool39_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0227 : BasePool := (.node gPool5p39_pool39_part_0223
    gPool5p39_pool39_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0228 : BasePool := (.leaf ⟨((-4059, 2520, 4488), (600,
    -5445, 3600),
    (5112, 2640, 3141)), 0, 2, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0229 : BasePool := (.leaf ⟨((2235, 720, -6120), (5328,
    3045,
    2304), (3096,
    -5760, 453)), 0, 2, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0230 : BasePool := (.node gPool5p39_pool39_part_0228
    gPool5p39_pool39_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0231 : BasePool := (.leaf ⟨((2883, 1980, 5544), (-4356,
    -3435, 3492), (3960,
    -5220, -195)), 0, 2, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0232 : BasePool := (.leaf ⟨((3555, 2220, 5040), (-3852,
    -3285, 4164), (3936, -5220,
    -477)), 0, 2, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0233 : BasePool := (.node gPool5p39_pool39_part_0231
    gPool5p39_pool39_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0234 : BasePool := (.node gPool5p39_pool39_part_0230
    gPool5p39_pool39_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0235 : BasePool := (.node gPool5p39_pool39_part_0227
    gPool5p39_pool39_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0236 : BasePool := (.leaf ⟨((-2085, -1080, 6120), (-2808,
    -5595,
    -1944), (5544, -3240, 1317)), 0, 2, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0237 : BasePool := (.leaf ⟨((2235, -720, 6120), (-5328,
    3045, 2304),
    (-3096, -5760, 453)), 0, 3, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0238 : BasePool := (.node gPool5p39_pool39_part_0236
    gPool5p39_pool39_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0239 : BasePool := (.leaf ⟨((-387, 3060, -5784), (-2316,
    5355,
    2988), (6120, 2220, 765)), 0, 3, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0240 : BasePool := (.leaf ⟨((1557, -6300, 924), (5124,
    675,
    -4032),
    (3780, 1680, 5085)), 0, 3, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0241 : BasePool := (.node gPool5p39_pool39_part_0239
    gPool5p39_pool39_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0242 : BasePool := (.node gPool5p39_pool39_part_0238
    gPool5p39_pool39_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0243 : BasePool := (.leaf ⟨((6165, 1980, -1020), (-1668,
    2115,
    -5976), (-1476, 5880, 2493)), 0, 3, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0244 : BasePool := (.leaf ⟨((1625, -70, 6350), (6050,
    -1975,
    -1570),
    (1930, 6250, -425)), 1, 0, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0245 : BasePool := (.node gPool5p39_pool39_part_0243
    gPool5p39_pool39_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0246 : BasePool := (.leaf ⟨((-2855, -5830, 910), (4030,
    -2665,
    -4430), (4310, -1370, 4745)), 3, 0, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0247 : BasePool := (.leaf ⟨((-5973, 1836, 1980), (2700,
    4125, 4320),
    (-36, 4752, -4515)), 0, 1, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0248 : BasePool := (.node gPool5p39_pool39_part_0246
    gPool5p39_pool39_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0249 : BasePool := (.node gPool5p39_pool39_part_0245
    gPool5p39_pool39_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0250 : BasePool := (.node gPool5p39_pool39_part_0242
    gPool5p39_pool39_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0251 : BasePool := (.node gPool5p39_pool39_part_0235
    gPool5p39_pool39_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0252 : BasePool := (.node gPool5p39_pool39_part_0220
    gPool5p39_pool39_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0253 : BasePool := (.node gPool5p39_pool39_part_0189
    gPool5p39_pool39_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0254 : BasePool := (.node gPool5p39_pool39_part_0126
    gPool5p39_pool39_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0255 : BasePool := (.leaf ⟨((3771, 5328, -600), (4272,
    -3429, -3600), (-3240, 1680, -5445)), 0, 1, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0256 : BasePool := (.leaf ⟨((4611, 3240, -3348), (-3240,
    -1155, -5580), (-3348, 5580, 789)), 0, 3, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0257 : BasePool := (.node gPool5p39_pool39_part_0255
    gPool5p39_pool39_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0258 : BasePool := (.leaf ⟨((-2301, 1800, 5868), (-6120,
    -195, -2340), (-468, -6300, 1749)), 0, 3, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0259 : BasePool := (.leaf ⟨((-4221, -972, 4920), (-3828,
    4779, -2340), (-3240, -4380, -3645)), 0, 4, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0260 : BasePool := (.node gPool5p39_pool39_part_0258
    gPool5p39_pool39_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0261 : BasePool := (.node gPool5p39_pool39_part_0257
    gPool5p39_pool39_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0262 : BasePool := (.leaf ⟨((3627, 5364, -1020), (-5460,
    3555, -720), (-36, 1248, 6435)), 0, 4, 12,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0263 : BasePool := (.leaf ⟨((3555, -5040, 2220), (-3936,
    -477, 5220), (-3852, -4164, -3285)), 0, 4, 13,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0264 : BasePool := (.node gPool5p39_pool39_part_0262
    gPool5p39_pool39_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0265 : BasePool := (.leaf ⟨((-4635, -4464, 1248), (1680,
    27,
    6336), (-4320, 4800, 1125)), 0, 5, 1,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0266 : BasePool := (.leaf ⟨((1755, 2424, 5832), (3960,
    4293,
    -2976), (-4920, 4320, -315)), 0, 5, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0267 : BasePool := (.node gPool5p39_pool39_part_0265
    gPool5p39_pool39_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0268 : BasePool := (.node gPool5p39_pool39_part_0264
    gPool5p39_pool39_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0269 : BasePool := (.node gPool5p39_pool39_part_0261
    gPool5p39_pool39_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0270 : BasePool := (.leaf ⟨((-3645, -5448, 36), (-1080,
    765,
    6420), (-5340, 3564, -1323)),
    0, 5, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0271 : BasePool := (.leaf ⟨((-1125, 1248, -6336), (4320,
    -4635, -1680), (-4800, -4464, -27)), 0,
    5, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0272 : BasePool := (.node gPool5p39_pool39_part_0270
    gPool5p39_pool39_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0273 : BasePool := (.leaf ⟨((-695, 3250, 5650), (6250,
    1945,
    -350), (-1850, 5350, -3305)), 1,
    0, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0274 : BasePool := (.leaf ⟨((-5495, 1190, 3370), (-3490,
    -455, -5530), (-770, -6430, 1015)), 3, 0,
    11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0275 : BasePool := (.node gPool5p39_pool39_part_0273
    gPool5p39_pool39_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0276 : BasePool := (.node gPool5p39_pool39_part_0272
    gPool5p39_pool39_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0277 : BasePool := (.leaf ⟨((4265, 4870, -1030), (-4430,
    3095, -3710), (-2270, 3110,
    5305)), 3, 0, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0278 : BasePool := (.leaf ⟨((5733, 1344, -2880), (2880,
    315,
    5880), (1344, -6408, -315)),
    0, 1, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0279 : BasePool := (.node gPool5p39_pool39_part_0277
    gPool5p39_pool39_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0280 : BasePool := (.leaf ⟨((939, -1548, -6300), (-3852,
    4989, -1800), (5220, 3960, -195)),
    0, 1, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0281 : BasePool := (.leaf ⟨((-4515, -4320, 1980), (-1296,
    3747, 5220), (-4572, 3204, -3435)), 0, 1,
    8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0282 : BasePool := (.node gPool5p39_pool39_part_0280
    gPool5p39_pool39_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0283 : BasePool := (.node gPool5p39_pool39_part_0279
    gPool5p39_pool39_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0284 : BasePool := (.node gPool5p39_pool39_part_0276
    gPool5p39_pool39_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0285 : BasePool := (.node gPool5p39_pool39_part_0269
    gPool5p39_pool39_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0286 : BasePool := (.leaf ⟨((6165, 1020, -1980), (1476,
    2493, 5880),
    (1668, -5976, 2115)), 0, 1, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0287 : BasePool := (.leaf ⟨((-4437, 2220, -4284), (-4716,
    -765, 4488), (1020,
    6120, 2115)), 0, 3, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0288 : BasePool := (.node gPool5p39_pool39_part_0286
    gPool5p39_pool39_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0289 : BasePool := (.leaf ⟨((1251, -5868, 2640), (-2868,
    1899, 5580), (-5760,
    -2220, -2205)), 0, 4, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0290 : BasePool := (.leaf ⟨((-3435, -2988, 4716), (180,
    5475, 3600), (-5580, 2016,
    -2787)), 0, 5, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0291 : BasePool := (.node gPool5p39_pool39_part_0289
    gPool5p39_pool39_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0292 : BasePool := (.node gPool5p39_pool39_part_0288
    gPool5p39_pool39_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0293 : BasePool := (.leaf ⟨((1755, -1560, 6120), (6120,
    1989, -1248),
    (-1560, 6048, 1989)), 0, 5, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0294 : BasePool := (.leaf ⟨((-5209, -3670, 1538), (-838,
    -1465, -6334),
    (3890, -5230, 695)), 1, 2, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0295 : BasePool := (.node gPool5p39_pool39_part_0293
    gPool5p39_pool39_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0296 : BasePool := (.leaf ⟨((-4345, 1070, 4790), (2434,
    6025, 862),
    (-4262, 2350, -4391)), 1, 2, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0297 : BasePool := (.leaf ⟨((-3353, 2290, 5146), (-2030,
    5095, -3590),
    (-5254, -3430, -1897)), 1, 2, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0298 : BasePool := (.node gPool5p39_pool39_part_0296
    gPool5p39_pool39_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0299 : BasePool := (.node gPool5p39_pool39_part_0295
    gPool5p39_pool39_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0300 : BasePool := (.node gPool5p39_pool39_part_0292
    gPool5p39_pool39_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0301 : BasePool := (.leaf ⟨((-2393, -590, -6074),
    (5150, 3305, -2350), (3274, -5630, -743)), 1, 2, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0302 : BasePool := (.leaf ⟨((905, -4030, 5090), (5746,
    -1895, -2522), (3022, 4810, 3271)), 1, 2, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0303 : BasePool := (.node gPool5p39_pool39_part_0301
    gPool5p39_pool39_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0304 : BasePool := (.leaf ⟨((6263, 1370, -1366), (-1930,
    4745, -4090), (134, 4310, 4937)), 1, 2, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0305 : BasePool := (.leaf ⟨((2633, -2830, 5294), (1570,
    -5255,
    -3590), (5794, 2710, -1433)), 1, 2, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0306 : BasePool := (.node gPool5p39_pool39_part_0304
    gPool5p39_pool39_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0307 : BasePool := (.node gPool5p39_pool39_part_0303
    gPool5p39_pool39_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0308 : BasePool := (.leaf ⟨((-3001, -5770, 818),
    (4682, -2935, -3526), (3470, -1030, 5465)), 1, 3, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0309 : BasePool := (.leaf ⟨((-5689, -3130, -898), (202,
    1465, -6386), (3250, -5570, -1175)), 1, 3, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0310 : BasePool := (.node gPool5p39_pool39_part_0308
    gPool5p39_pool39_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0311 : BasePool := (.leaf ⟨((-985, 6470, -370),
    (-3494, -215, 5542), (5458, 1030, 3481)), 1, 3, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0312 : BasePool := (.leaf ⟨((-3863, -5150, 1234), (4930,
    -4055, -1490), (1934, 50, 6263)), 1, 3, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0313 : BasePool := (.node gPool5p39_pool39_part_0311
    gPool5p39_pool39_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0314 : BasePool := (.node gPool5p39_pool39_part_0310
    gPool5p39_pool39_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0315 : BasePool := (.node gPool5p39_pool39_part_0307
    gPool5p39_pool39_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0316 : BasePool := (.node gPool5p39_pool39_part_0300
    gPool5p39_pool39_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0317 : BasePool := (.node gPool5p39_pool39_part_0285
    gPool5p39_pool39_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0318 : BasePool := (.leaf ⟨((-55, -3730, 5390), (-974,
    5335,
    3682), (-6482, -770, -599)), 1, 3, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0319 : BasePool := (.leaf ⟨((-1433, 2710, 5794), (3590,
    5255, -1570), (-5294, 2830, -2633)), 1, 3, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0320 : BasePool := (.node gPool5p39_pool39_part_0318
    gPool5p39_pool39_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0321 : BasePool := (.leaf ⟨((-5927, 790, 2686), (790,
    6505,
    -170), (-2686, 170, -5977)), 1, 3, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0322 : BasePool := (.leaf ⟨((-905, -170, 6490), (-806,
    6505,
    58), (-6442, -790, -919)), 1, 3, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0323 : BasePool := (.node gPool5p39_pool39_part_0321
    gPool5p39_pool39_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0324 : BasePool := (.node gPool5p39_pool39_part_0320
    gPool5p39_pool39_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0325 : BasePool := (.leaf ⟨((-2329, 1730, -5878), (-5822,
    -2585, 1546), (-1910, 5770, 2455)), 1, 3, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0326 : BasePool := (.leaf ⟨((-2233, -1606, -5950), (4906,
    3367, -2750), (3730, -5390, 55)), 1, 4, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0327 : BasePool := (.node gPool5p39_pool39_part_0325
    gPool5p39_pool39_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0328 : BasePool := (.leaf ⟨((-4391, 2638, 4090), (530,
    5735,
    -3130), (-4838, -1766, -4055)), 1, 4, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0329 : BasePool := (.leaf ⟨((-6473, -86, 1030), (-986,
    2473,
    -5990), (-310, -6070, -2455)), 1, 4, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0330 : BasePool := (.node gPool5p39_pool39_part_0328
    gPool5p39_pool39_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0331 : BasePool := (.node gPool5p39_pool39_part_0327
    gPool5p39_pool39_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0332 : BasePool := (.node gPool5p39_pool39_part_0324
    gPool5p39_pool39_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0333 : BasePool := (.leaf ⟨((3095, 3110, -4870), (-5770,
    1367, -2794), (-310, 5606, 3383)), 1, 5,
    9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0334 : BasePool := (.leaf ⟨((-3815, 3142, 4306), (3370,
    -2681, 4942), (4130, 5090, -55)), 1, 5, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0335 : BasePool := (.node gPool5p39_pool39_part_0333
    gPool5p39_pool39_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0336 : BasePool := (.leaf ⟨((-6505, -58, 806), (-790,
    -919,
    -6442), (170, -6490, 905)), 1, 5, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0337 : BasePool := (.leaf ⟨((3815, 218, -5326), (70,
    -6551,
    -218), (-5330, 70, -3815)), 1, 5, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0338 : BasePool := (.node gPool5p39_pool39_part_0336
    gPool5p39_pool39_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0339 : BasePool := (.node gPool5p39_pool39_part_0335
    gPool5p39_pool39_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0340 : BasePool := (.leaf ⟨((-6025, 26, 2582), (-2570,
    -695,
    -5990), (250, -6518, 649)), 1, 6, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0341 : BasePool := (.leaf ⟨((-6295, -1822, 146), (590,
    -2521, -6022), (1730, -5770, 2585)), 1, 6, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0342 : BasePool := (.node gPool5p39_pool39_part_0340
    gPool5p39_pool39_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0343 : BasePool := (.leaf ⟨((-3305, 4150, 3850), (1210,
    4873, -4214), (-5530, -1414, -3223)), 1, 6, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0344 : BasePool := (.leaf ⟨((-5447, -3346, 1450), (3646,
    -5047, 2050), (70, 2510, 6055)), 3, 1, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0345 : BasePool := (.node gPool5p39_pool39_part_0343
    gPool5p39_pool39_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0346 : BasePool := (.node gPool5p39_pool39_part_0342
    gPool5p39_pool39_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0347 : BasePool := (.node gPool5p39_pool39_part_0339
    gPool5p39_pool39_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0348 : BasePool := (.node gPool5p39_pool39_part_0332
    gPool5p39_pool39_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0349 : BasePool := (.leaf ⟨((4249, -118, 4990), (-2390,
    5705, 2170), (-4382, -3226, 3655)),
    3, 1, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0350 : BasePool := (.leaf ⟨((-295, -1010, 6470), (-5518,
    -3449, -790), (3526, -5482, -695)), 3, 1,
    6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0351 : BasePool := (.node gPool5p39_pool39_part_0349
    gPool5p39_pool39_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0352 : BasePool := (.leaf ⟨((-985, -4430, 4730), (5762,
    1591, 2690), (-2966, 4562, 3655)), 3, 1,
    8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0353 : BasePool := (.leaf ⟨((1897, -5254, 3430), (-5146,
    -3353, -2290), (3590, -2030, -5095)), 3, 1, 11,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0354 : BasePool := (.node gPool5p39_pool39_part_0352
    gPool5p39_pool39_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0355 : BasePool := (.node gPool5p39_pool39_part_0351
    gPool5p39_pool39_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0356 : BasePool := (.leaf ⟨((-4409, 1238, 4690), (3590,
    5095, 2030), (-3262, 3934, -4105)),
    3, 1, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0357 : BasePool := (.leaf ⟨((2809, 5762, -1370), (2290,
    -2455, -5630), (-5462, 1934, -3065)), 3,
    1, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0358 : BasePool := (.node gPool5p39_pool39_part_0356
    gPool5p39_pool39_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0359 : BasePool := (.leaf ⟨((-313, 6466, -1030), (-866,
    -1063, -6410), (-6490, -170, 905)),
    3, 1, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0360 : BasePool := (.leaf ⟨((4375, -2050, -4430), (1778,
    -4871, 4010), (-4546, -3878, -2695)), 3,
    1, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0361 : BasePool := (.node gPool5p39_pool39_part_0359
    gPool5p39_pool39_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0362 : BasePool := (.node gPool5p39_pool39_part_0358
    gPool5p39_pool39_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0363 : BasePool := (.node gPool5p39_pool39_part_0355
    gPool5p39_pool39_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0364 : BasePool := (.leaf ⟨((1511, 2998, 5630), (4310,
    -4745, 1370), (4702,
    3386, -3065)), 3, 1, 19, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0365 : BasePool := (.leaf ⟨((3655, -1570, -5210), (-5294,
    425, -3842), (1258, 6350,
    -1031)), 3, 2, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0366 : BasePool := (.node gPool5p39_pool39_part_0364
    gPool5p39_pool39_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0367 : BasePool := (.leaf ⟨((-2105, -1630, -5990), (5234,
    2935, -2638), (3338,
    -5630, 359)), 3, 2, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0368 : BasePool := (.leaf ⟨((695, -2270, 6110), (4514,
    -4265, -2098), (4702, 4430,
    1111)), 3, 2, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0369 : BasePool := (.node gPool5p39_pool39_part_0367
    gPool5p39_pool39_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0370 : BasePool := (.node gPool5p39_pool39_part_0366
    gPool5p39_pool39_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0371 : BasePool := (.leaf ⟨((2711, 4030, -4402), (-4402,
    4615, 1514),
    (4030, 2330, 4615)), 3, 2, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0372 : BasePool := (.leaf ⟨((2087, 4810, -3934), (-5530,
    -455, -3490), (-2834,
    4430, 3913)), 3, 2, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0373 : BasePool := (.node gPool5p39_pool39_part_0371
    gPool5p39_pool39_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0374 : BasePool := (.leaf ⟨((1639, 4670, -4298), (-4802,
    3815, 2314), (4150,
    2570, 4375)), 3, 2, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0375 : BasePool := (.leaf ⟨((2519, 5530, -2458), (-3242,
    -1015, -5606), (-5110, 3370,
    2345)), 3, 2, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0376 : BasePool := (.node gPool5p39_pool39_part_0374
    gPool5p39_pool39_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0377 : BasePool := (.node gPool5p39_pool39_part_0373
    gPool5p39_pool39_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0378 : BasePool := (.node gPool5p39_pool39_part_0370
    gPool5p39_pool39_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0379 : BasePool := (.node gPool5p39_pool39_part_0363
    gPool5p39_pool39_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0380 : BasePool := (.node gPool5p39_pool39_part_0348
    gPool5p39_pool39_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0381 : BasePool := (.node gPool5p39_pool39_part_0317
    gPool5p39_pool39_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0382 : BasePool := (.leaf ⟨((-4615, -4430,
    1430), (1826, -3575, -5182), (4282, -3250, 3751)), 3, 2, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0383 : BasePool := (.leaf ⟨((-5353, -530,
    3746), (1010, -6455, 530), (3646, 1010, 5353)), 3, 2, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0384 : BasePool := (.node gPool5p39_pool39_part_0382
    gPool5p39_pool39_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0385 : BasePool := (.leaf ⟨((-1769, -2350,
    -5858), (-5458, 3625, 194), (3170, 4930, -2935)), 3, 3, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0386 : BasePool := (.leaf ⟨((2809, -2290, -5462),
    (-5762, -2455, -1934), (-1370, 5630, -3065)), 3, 3, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0387 : BasePool := (.node gPool5p39_pool39_part_0385
    gPool5p39_pool39_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0388 : BasePool := (.node gPool5p39_pool39_part_0384
    gPool5p39_pool39_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0389 : BasePool := (.leaf ⟨((1625,
    70, 6350), (-5174, 3815, 1282), (-3682, -5330, 1001)), 3, 3, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0390 : BasePool := (.leaf ⟨((-4103, 3470,
    3754), (-3250, 1945, -5350), (-3946, -5210, 503)), 3, 3, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0391 : BasePool := (.node gPool5p39_pool39_part_0389
    gPool5p39_pool39_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0392 : BasePool := (.leaf ⟨((-313,
    1030, -6466), (6490, 905, -170), (866, -6410, -1063)), 3, 3, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0393 : BasePool := (.leaf ⟨((-2519, 3470,
    -4958), (-142, 5335, 3806), (6050, 1570, -1975)), 3, 3, 19, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0394 : BasePool := (.node gPool5p39_pool39_part_0392
    gPool5p39_pool39_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0395 : BasePool := (.node gPool5p39_pool39_part_0391
    gPool5p39_pool39_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0396 : BasePool := (.node gPool5p39_pool39_part_0388
    gPool5p39_pool39_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0397 : BasePool := (.leaf ⟨((-6265, -470, 1870), (-1802,
    3689, -5110), (-686, -5398, -3655)), 4, 1, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0398 : BasePool := (.leaf ⟨((1799, 5782, -2510), (-6250,
    1975, 70), (818, 2374, 6055)), 4, 1, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0399 : BasePool := (.node gPool5p39_pool39_part_0397
    gPool5p39_pool39_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0400 : BasePool := (.leaf ⟨((3817, 3806, -3730), (-5294,
    2183, -3190), (-610, 4870, 4345)), 4, 1, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0401 : BasePool := (.leaf ⟨((1465, -3130, 5570), (202,
    -5689, -3250), (6386, 898, -1175)), 4, 1, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0402 : BasePool := (.node gPool5p39_pool39_part_0400
    gPool5p39_pool39_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0403 : BasePool := (.node gPool5p39_pool39_part_0399
    gPool5p39_pool39_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0404 : BasePool := (.leaf ⟨((4633, 2294, -4030), (2294,
    3817, 4810), (4030, -4810, 1895)), 4, 1, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0405 : BasePool := (.leaf ⟨((1801, -1030, 6218), (5482,
    -2935, -2074), (3110, 5770, 55)), 4, 2, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0406 : BasePool := (.node gPool5p39_pool39_part_0404
    gPool5p39_pool39_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0407 : BasePool := (.leaf ⟨((-905, -1030, 6410), (-1654,
    6295, 778), (-6278, -1510, -1129)), 4, 2, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0408 : BasePool := (.leaf ⟨((3223, -3850, 4214), (5530,
    3305, -1210), (-1414, 4150, 4873)), 4, 2, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0409 : BasePool := (.node gPool5p39_pool39_part_0407
    gPool5p39_pool39_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0410 : BasePool := (.node gPool5p39_pool39_part_0406
    gPool5p39_pool39_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0411 : BasePool := (.node gPool5p39_pool39_part_0403
    gPool5p39_pool39_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0412 : BasePool := (.node gPool5p39_pool39_part_0396
    gPool5p39_pool39_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0413 : BasePool := (.leaf ⟨((1591, 6350, 338), (1762,
    -775,
    6266), (6110, -1430, -1895)), 4,
    2, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0414 : BasePool := (.leaf ⟨((3817, -3730, 3806), (-610,
    4345, 4870), (-5294, -3190, 2183)), 4, 2, 10,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0415 : BasePool := (.node gPool5p39_pool39_part_0413
    gPool5p39_pool39_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0416 : BasePool := (.leaf ⟨((3479, 4690, -2978), (-5522,
    3305, -1246), (610, 3170, 5705)), 4, 2, 14,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0417 : BasePool := (.leaf ⟨((-2633, -1570, -5794), (2830,
    5255, -2710), (5294, -3590, -1433)), 4, 2, 14,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0418 : BasePool := (.node gPool5p39_pool39_part_0416
    gPool5p39_pool39_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0419 : BasePool := (.node gPool5p39_pool39_part_0415
    gPool5p39_pool39_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0420 : BasePool := (.leaf ⟨((4375, 4430, -2050), (4546,
    -2695, 3878), (1778, -4010, -4871)),
    4, 2, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0421 : BasePool := (.leaf ⟨((3817, -610, 5294), (3730,
    -4345, -3190), (3806, 4870, -2183)), 4, 3,
    1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0422 : BasePool := (.node gPool5p39_pool39_part_0420
    gPool5p39_pool39_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0423 : BasePool := (.leaf ⟨((-2681, -3370, -4942),
    (-3142,
    -3815, 4306), (-5090, 4130, -55)), 4,
    3, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0424 : BasePool := (.leaf ⟨((-2407, -530, -6074), (-2350,
    -5945, 1450), (-5626, 2710, 1993)), 4, 3, 3,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0425 : BasePool := (.node gPool5p39_pool39_part_0423
    gPool5p39_pool39_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0426 : BasePool := (.node gPool5p39_pool39_part_0422
    gPool5p39_pool39_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0427 : BasePool := (.node gPool5p39_pool39_part_0419
    gPool5p39_pool39_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0428 : BasePool := (.leaf ⟨((5161, -2710, -2998), (-502,
    -5255, 3886), (-4010, -2830,
    -4345)), 4, 3, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0429 : BasePool := (.leaf ⟨((-55, -1370, -6410), (1594,
    6215, -1342), (6358, -1570, 281)),
    4, 3, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0430 : BasePool := (.node gPool5p39_pool39_part_0428
    gPool5p39_pool39_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0431 : BasePool := (.leaf ⟨((-2537, 350, -6034), (-5810,
    -1945, 2330), (-1666, 6250,
    1063)), 4, 3, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0432 : BasePool := (.leaf ⟨((-5705, -2170, 2390), (-3226,
    3655, -4382), (118, -4990,
    -4249)), 4, 3, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0433 : BasePool := (.node gPool5p39_pool39_part_0431
    gPool5p39_pool39_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0434 : BasePool := (.node gPool5p39_pool39_part_0430
    gPool5p39_pool39_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0435 : BasePool := (.leaf ⟨((2951, -4550, 3682), (5782,
    1625, -2626),
    (910, 4430, 4745)), 4, 3, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0436 : BasePool := (.leaf ⟨((-3863, -4930, 1934), (-5150,
    4055, 50), (-1234,
    -1490, -6263)), 4, 3, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0437 : BasePool := (.node gPool5p39_pool39_part_0435
    gPool5p39_pool39_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0438 : BasePool := (.leaf ⟨((-953, -4846, 4310), (446,
    4297,
    4930), (-6470,
    1010, -295)), 4, 4, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0439 : BasePool := (.leaf ⟨((-6263, 734, 1790), (-866,
    -6487, -370), (1730, -590,
    6295)), 4, 4, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0440 : BasePool := (.node gPool5p39_pool39_part_0438
    gPool5p39_pool39_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0441 : BasePool := (.node gPool5p39_pool39_part_0437
    gPool5p39_pool39_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0442 : BasePool := (.node gPool5p39_pool39_part_0434
    gPool5p39_pool39_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0443 : BasePool := (.node gPool5p39_pool39_part_0427
    gPool5p39_pool39_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0444 : BasePool := (.node gPool5p39_pool39_part_0412
    gPool5p39_pool39_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0445 : BasePool := (.leaf ⟨((-4153, 3754, -3410),
    (3254, 5353, 1930), (3890, -470, -5255)), 4, 4, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0446 : BasePool := (.leaf ⟨((-4583, -4306, 1850), (-3506,
    1433, -5350), (3110, -4730, -3305)), 4, 4, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0447 : BasePool := (.node gPool5p39_pool39_part_0445
    gPool5p39_pool39_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0448 : BasePool := (.leaf ⟨((6553, 146, -70), (-146,
    4103, -5110), (-70, 5110, 4105)), 4, 4, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0449 : BasePool := (.leaf ⟨((-569, 2942, -5830), (-1070,
    -5815,
    -2830), (-6442, 706, 985)), 4, 4, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0450 : BasePool := (.node gPool5p39_pool39_part_0448
    gPool5p39_pool39_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0451 : BasePool := (.node gPool5p39_pool39_part_0447
    gPool5p39_pool39_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0452 : BasePool := (.leaf ⟨((3271, 2822, -4930), (-170,
    5735, 3170), (5678, -1454, 2935)), 4, 4, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0453 : BasePool := (.leaf ⟨((-4039, 2902, 4270), (790,
    5705,
    -3130), (-5102, -1414, -3865)), 4, 4, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0454 : BasePool := (.node gPool5p39_pool39_part_0452
    gPool5p39_pool39_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0455 : BasePool := (.leaf ⟨((-1609, 5362, -3410), (-6350,
    -1225, 1070), (238, 3566, 5495)), 4, 4, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0456 : BasePool := (.leaf ⟨((-4745, -4270, 1490), (4430,
    -4823,
    286), (910, 1214, 6377)), 4, 5, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0457 : BasePool := (.node gPool5p39_pool39_part_0455
    gPool5p39_pool39_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0458 : BasePool := (.node gPool5p39_pool39_part_0454
    gPool5p39_pool39_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0459 : BasePool := (.node gPool5p39_pool39_part_0451
    gPool5p39_pool39_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0460 : BasePool := (.leaf ⟨((5255, 1930, -3410),
    (-470, -5353, -3754), (-3890, 3254, -4153)), 4, 5, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0461 : BasePool := (.leaf ⟨((-2105, 470, -6190),
    (5770, -2263, -2134), (-2290, -6134, 313)), 4, 5, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0462 : BasePool := (.node gPool5p39_pool39_part_0460
    gPool5p39_pool39_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0463 : BasePool := (.leaf ⟨((-1655, -5698,
    2786), (-4690, -839, -4502), (4270, -3130, -3865)), 4, 5, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0464 : BasePool := (.leaf ⟨((-1465, 838, 6334),
    (3670, -5209, 1538), (5230, 3890, 695)), 4, 5, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0465 : BasePool := (.node gPool5p39_pool39_part_0463
    gPool5p39_pool39_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0466 : BasePool := (.node gPool5p39_pool39_part_0462
    gPool5p39_pool39_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0467 : BasePool := (.leaf ⟨((-5945, -2662,
    734), (-2710, 5959, -338), (-530, -610, -6505)), 4, 5, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0468 : BasePool := (.leaf ⟨((-2665, -3842, 4594),
    (-4430, -2119, -4342), (4030, -4870, -1735)), 4, 5, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0469 : BasePool := (.node gPool5p39_pool39_part_0467
    gPool5p39_pool39_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0470 : BasePool := (.leaf ⟨((5495, 3370,
    -1190), (-2330, 5033, 3494), (2710, -2506, 5417)), 4, 5, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0471 : BasePool := (.leaf ⟨((4985, -1322,
    -4046), (1030, -5671, 3122), (-4130, -3010, -4105)), 4, 5, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0472 : BasePool := (.node gPool5p39_pool39_part_0470
    gPool5p39_pool39_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0473 : BasePool := (.node gPool5p39_pool39_part_0469
    gPool5p39_pool39_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0474 : BasePool := (.node gPool5p39_pool39_part_0466
    gPool5p39_pool39_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0475 : BasePool := (.node gPool5p39_pool39_part_0459
    gPool5p39_pool39_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0476 : BasePool := (.leaf ⟨((-5305, 1126, 3682), (-1030,
    -6455, 490), (3710, -182, 5401)), 4, 6, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0477 : BasePool := (.leaf ⟨((-1945, 2086, 5902), (2330,
    -5495, 2710), (5810, 2902, 889)), 4, 6, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0478 : BasePool := (.node gPool5p39_pool39_part_0476
    gPool5p39_pool39_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0479 : BasePool := (.leaf ⟨((-1465, -1982, -6074), (5570,
    -3449, -218), (-3130, -5210, 2455)), 4, 6, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0480 : BasePool := (.leaf ⟨((-1945, 3250, 5350), (-3470,
    4103, -3754), (-5210, -3946, 503)), 4, 6, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0481 : BasePool := (.node gPool5p39_pool39_part_0479
    gPool5p39_pool39_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0482 : BasePool := (.node gPool5p39_pool39_part_0478
    gPool5p39_pool39_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0483 : BasePool := (.leaf ⟨((3415, -2434, -5038), (-530,
    5735, -3130), (5570, 2038, 2791)), 4, 6,
    14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0484 : BasePool := (.leaf ⟨((4745, 910, -4430), (-1490,
    6377, -286), (4270, 1214, 4823)), 4, 6, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0485 : BasePool := (.node gPool5p39_pool39_part_0483
    gPool5p39_pool39_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0486 : BasePool := (.leaf ⟨((-985, 1126, 6382), (-5830,
    2665, -1370), (-2830, -5882, 601)), 4, 6, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0487 : BasePool := (.leaf ⟨((4715, 3220, -3220), (-644,
    -4117, -5060), (-4508, 3956, -2645)), 3, 1, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0488 : BasePool := (.node gPool5p39_pool39_part_0486
    gPool5p39_pool39_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0489 : BasePool := (.node gPool5p39_pool39_part_0485
    gPool5p39_pool39_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0490 : BasePool := (.node gPool5p39_pool39_part_0482
    gPool5p39_pool39_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0491 : BasePool := (.leaf ⟨((-1219, 4600, -4508), (6440,
    805, -920), (-92, -4600, -4669)),
    4, 3, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0492 : BasePool := (.leaf ⟨((-931, 6460, -608), (6308,
    1045,
    1444), (1520, -380, -6365)), 4, 2, 0,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0493 : BasePool := (.node gPool5p39_pool39_part_0491
    gPool5p39_pool39_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0494 : BasePool := (.leaf ⟨((5705, 2030, 2510), (-2170,
    6185, -70), (-2390, -770, 6055)), 1, 0, 13,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0495 : BasePool := (.leaf ⟨((6295, -1790, 370), (1510,
    4345,
    -4670), (1030, 4570, 4585)), 1, 0, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0496 : BasePool := (.node gPool5p39_pool39_part_0494
    gPool5p39_pool39_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0497 : BasePool := (.node gPool5p39_pool39_part_0493
    gPool5p39_pool39_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0498 : BasePool := (.leaf ⟨((-6265, -470, -1870), (-1630,
    -2105, 5990), (-1030, 6190, 1895)), 3, 0,
    2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0499 : BasePool := (.leaf ⟨((-2935, -5630, -1630), (5770,
    -2455, -1910), (1030, -2290, 6055)), 3, 0, 13,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0500 : BasePool := (.node gPool5p39_pool39_part_0498
    gPool5p39_pool39_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0501 : BasePool := (.leaf ⟨((2455, -310, 6070), (5410,
    3095,
    -2030), (-2770, 5770, 1415)), 3, 0, 18,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0502 : BasePool := (.leaf ⟨((2585, -4730, 3730), (-1730,
    3305, 5390), (-5770, -3110, 55)), 4, 0, 2,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0503 : BasePool := (.node gPool5p39_pool39_part_0501
    gPool5p39_pool39_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0504 : BasePool := (.node gPool5p39_pool39_part_0500
    gPool5p39_pool39_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0505 : BasePool := (.node gPool5p39_pool39_part_0497
    gPool5p39_pool39_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0506 : BasePool := (.node gPool5p39_pool39_part_0490
    gPool5p39_pool39_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0507 : BasePool := (.node gPool5p39_pool39_part_0475
    gPool5p39_pool39_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0508 : BasePool := (.node gPool5p39_pool39_part_0444
    gPool5p39_pool39_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0509 : BasePool := (.node gPool5p39_pool39_part_0381
    gPool5p39_pool39_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p39_pool39_part_0510 : BasePool := (.node gPool5p39_pool39_part_0254
    gPool5p39_pool39_part_0509)

/-- Generated certificate root. -/
noncomputable def pool39 : BasePool := gPool5p39_pool39_part_0510

theorem pool39_ok : poolValid 19 23 dirs19 dirs23 pool39 = true := by
  decide +kernel

end Sun273568.Quad.Geo5
