/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable5

/-! # Quad Geo Pool5p18 -/

@[expose] public section

namespace Sun273568.Quad.Geo5
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool18` for the quad geo pool5p18 case. -/
noncomputable abbrev gPool5p18_pool18Part0000 : BasePool := (.leaf ⟨((195, -1800, 6300), (-1800,
    -6075, -1680), (6300, -1680, -675)), 0, 0, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0001 : BasePool := (.leaf ⟨((-5795, 1520, -2660), (3040,
    2147,
    -5396), (-380, -6004, -2603)), 3, 6, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0002 : BasePool := (.node gPool5p18_pool18Part0000
    gPool5p18_pool18Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0003 : BasePool := (.leaf ⟨((-3325, 1900, 5320), (-532,
    -6251, 1900), (5624, 532, 3325)), 4, 1, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0004 : BasePool := (.leaf ⟨((3305, 4970, -2710), (-5570,
    3415,
    -530), (1010, 2570, 5945)), 1, 0, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0005 : BasePool := (.node gPool5p18_pool18Part0003
    gPool5p18_pool18Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0006 : BasePool := (.node gPool5p18_pool18Part0002
    gPool5p18_pool18Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0007 : BasePool := (.leaf ⟨((-6147, 2004, 1080),
    (-1260, -405, -6420), (-1896, -6228, 765)), 0, 1, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0008 : BasePool := (.leaf ⟨((4515, -4320, 1980), (4752,
    4125, -1836), (-36, 2700, 5973)), 0, 3, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0009 : BasePool := (.node gPool5p18_pool18Part0007
    gPool5p18_pool18Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0010 : BasePool := (.leaf ⟨((-4395, 4716, 1188), (-3060,
    -1437, -5616), (-3780, -4320, 3165)), 0, 5, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0011 : BasePool := (.leaf ⟨((-457, 5630, 3326), (-4990,
    -2455, 3470), (4226, -2290, 4457)), 1, 3, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0012 : BasePool := (.node gPool5p18_pool18Part0010
    gPool5p18_pool18Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0013 : BasePool := (.node gPool5p18_pool18Part0009
    gPool5p18_pool18Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0014 : BasePool := (.node gPool5p18_pool18Part0006
    gPool5p18_pool18Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0015 : BasePool := (.leaf ⟨((-4345,
    3530, 3410), (314, -4345, 4898), (4898, 3410, 2711)), 1, 3, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0016 : BasePool := (.leaf ⟨((631, 4342,
    4870), (6470, 215, -1030), (-842, 4906, -4265)), 1, 4, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0017 : BasePool := (.node gPool5p18_pool18Part0015
    gPool5p18_pool18Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0018 : BasePool := (.leaf ⟨((-4105, -70,
    -5110), (70, 6553, -146), (5110, -146, -4103)), 1, 5, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0019 : BasePool := (.leaf ⟨((-1063, -6250, 1666),
    (2330, -1945, -5810), (6034, -350, 2537)), 2, 2, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0020 : BasePool := (.node gPool5p18_pool18Part0018
    gPool5p18_pool18Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0021 : BasePool := (.node gPool5p18_pool18Part0017
    gPool5p18_pool18Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0022 : BasePool := (.leaf ⟨((-6263,
    -1790, 734), (1730, -6295, -590), (866, -370, 6487)), 2, 3, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0023 : BasePool := (.leaf ⟨((-2455, 4670,
    -3890), (5410, -233, -3694), (-2770, -4594, -3767)), 2, 5, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0024 : BasePool := (.node gPool5p18_pool18Part0022
    gPool5p18_pool18Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0025 : BasePool := (.leaf ⟨((4391,
    -530, 4838), (2638, 5735, -1766), (-4090, 3130, 4055)), 3, 2, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0026 : BasePool := (.leaf ⟨((6551, 70,
    218), (218, -3815, -5326), (70, 5330, -3815)), 3, 2, 19, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0027 : BasePool := (.node gPool5p18_pool18Part0025
    gPool5p18_pool18Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0028 : BasePool := (.node gPool5p18_pool18Part0024
    gPool5p18_pool18Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0029 : BasePool := (.node gPool5p18_pool18Part0021
    gPool5p18_pool18Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0030 : BasePool := (.node gPool5p18_pool18Part0014
    gPool5p18_pool18Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0031 : BasePool := (.leaf ⟨((-4361, 902, -4810), (4550,
    -1625, -4430), (-1802, -6286, 455)), 4, 1, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0032 : BasePool := (.leaf ⟨((-3415, -530, -5570), (-5518,
    1399, 3250), (926, 6382, -1175)), 4, 4, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0033 : BasePool := (.node gPool5p18_pool18Part0031
    gPool5p18_pool18Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0034 : BasePool := (.leaf ⟨((-5795, -2660, 1520), (2660,
    -2755, 5320), (-1520, 5320, 3515)), 2, 0, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0035 : BasePool := (.leaf ⟨((855, 6270, -1710), (-1710,
    1881, 6042), (6270, -342, 1881)), 0, 6, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0036 : BasePool := (.node gPool5p18_pool18Part0034
    gPool5p18_pool18Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0037 : BasePool := (.node gPool5p18_pool18Part0033
    gPool5p18_pool18Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0038 : BasePool := (.leaf ⟨((3815, -70, -5330), (-4130,
    4105, -3010), (3370, 5110, 2345)), 2, 0, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0039 : BasePool := (.leaf ⟨((3705, 4446, 3078), (-1710,
    4503, -4446), (-5130, 1710, 3705)), 0, 5, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0040 : BasePool := (.node gPool5p18_pool18Part0038
    gPool5p18_pool18Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0041 : BasePool := (.leaf ⟨((253, 3220, -5704), (1196,
    -5635, -3128), (-6440, -920, -805)), 2, 3, 19, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0042 : BasePool := (.leaf ⟨((2645, -2116, -5612), (-460,
    -6187, 2116), (-5980, -460, -2645)), 2, 6, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0043 : BasePool := (.node gPool5p18_pool18Part0041
    gPool5p18_pool18Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0044 : BasePool := (.node gPool5p18_pool18Part0040
    gPool5p18_pool18Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0045 : BasePool := (.node gPool5p18_pool18Part0037
    gPool5p18_pool18Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0046 : BasePool := (.leaf ⟨((-6237, -2016, -60), (1680,
    -5085, -3780), (1116, -3612, 5355)), 0, 1,
    14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0047 : BasePool := (.leaf ⟨((5661, -3060, -1248), (2220,
    5355, -3060), (2448, 2220, 5661)), 0, 3, 1,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0048 : BasePool := (.node gPool5p18_pool18Part0046
    gPool5p18_pool18Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0049 : BasePool := (.leaf ⟨((-4893, -4176, -1260), (2880,
    -4515, 3780), (-3276, 2268, 5205)), 0, 4,
    19, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0050 : BasePool := (.leaf ⟨((2755, -5320, -2660), (-1064,
    -3325, 5548), (-5852, -1900, -2261)), 3, 2, 0,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0051 : BasePool := (.node gPool5p18_pool18Part0049
    gPool5p18_pool18Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0052 : BasePool := (.node gPool5p18_pool18Part0048
    gPool5p18_pool18Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0053 : BasePool := (.leaf ⟨((3065, 1370, -5630), (1730,
    -6295, -590), (-5530, -1210,
    -3305)), 2, 0, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0054 : BasePool := (.leaf ⟨((-3305, 1730, 5390), (4730,
    -2585, 3730), (3110, 5770, 55)), 4,
    0, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0055 : BasePool := (.node gPool5p18_pool18Part0053
    gPool5p18_pool18Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0056 : BasePool := (.leaf ⟨((-2493, -1020, -5976),
    (-1476,
    -6165, 1668), (-5880, 1980, 2115)),
    0, 3, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0057 : BasePool := (.leaf ⟨((-5475, 2016, 2988), (3600,
    2787, 4716), (180, 5580, -3435)), 0, 5, 16,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0058 : BasePool := (.node gPool5p18_pool18Part0056
    gPool5p18_pool18Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0059 : BasePool := (.node gPool5p18_pool18Part0055
    gPool5p18_pool18Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0060 : BasePool := (.node gPool5p18_pool18Part0052
    gPool5p18_pool18Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0061 : BasePool := (.node gPool5p18_pool18Part0045
    gPool5p18_pool18Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0062 : BasePool := (.node gPool5p18_pool18Part0030
    gPool5p18_pool18Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0063 : BasePool := (.leaf ⟨((-3815, -4670, 2570), (-4802,
    1639,
    -4150), (2314, -4298, -4375)), 2, 1, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0064 : BasePool := (.leaf ⟨((-3031, 5342, 2290), (5810,
    2855, 1030),
    (-158, 2506, -6055)), 2, 1, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0065 : BasePool := (.node gPool5p18_pool18Part0063
    gPool5p18_pool18Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0066 : BasePool := (.leaf ⟨((-2935, 422, -5846), (4570,
    -3929,
    -2578), (-3670, -5230, 1465)), 2, 6, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0067 : BasePool := (.leaf ⟨((1177, 6314, -1310), (2486,
    -1673,
    -5830), (-5950, 550, -2695)), 3, 4, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0068 : BasePool := (.node gPool5p18_pool18Part0066
    gPool5p18_pool18Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0069 : BasePool := (.node gPool5p18_pool18Part0065
    gPool5p18_pool18Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0070 : BasePool := (.leaf ⟨((4391, -4838, 530),
    (-4090, -4055, -3130), (2638, 1766, -5735)), 3, 4, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0071 : BasePool := (.leaf ⟨((2855, 910, -5830), (-638,
    -6391, -1310), (-5866, 1138, -2695)), 3, 4, 19, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0072 : BasePool := (.node gPool5p18_pool18Part0070
    gPool5p18_pool18Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0073 : BasePool := (.leaf ⟨((-905, -6490, -170),
    (-1030, 313, -6466), (6410, -866, -1063)), 3, 5, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0074 : BasePool := (.leaf ⟨((-6089, 1910, -1498),
    (-2198, -6055, 1214), (-1030, 1630, 6265)), 4, 3, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0075 : BasePool := (.node gPool5p18_pool18Part0073
    gPool5p18_pool18Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0076 : BasePool := (.node gPool5p18_pool18Part0072
    gPool5p18_pool18Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0077 : BasePool := (.node gPool5p18_pool18Part0069
    gPool5p18_pool18Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0078 : BasePool := (.leaf ⟨((-1955, 1840, -5980), (6256,
    667, -1840), (92, -6256, -1955)), 2, 4, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0079 : BasePool := (.leaf ⟨((1125,
    4320, -4800), (4320, -4125, -2700), (-4800, -2700, -3555)), 0, 0, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0080 : BasePool := (.node gPool5p18_pool18Part0078
    gPool5p18_pool18Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0081 : BasePool := (.leaf ⟨((5605, 3040, 1520), (-3040,
    5795, -380), (-1520, -380, 6365)), 2, 0, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0082 : BasePool := (.leaf ⟨((1895,
    -2890, -5570), (5090, -2695, 3130), (-3670, -5230, 1465)), 2, 0, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0083 : BasePool := (.node gPool5p18_pool18Part0081
    gPool5p18_pool18Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0084 : BasePool := (.node gPool5p18_pool18Part0080
    gPool5p18_pool18Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0085 : BasePool := (.leaf ⟨((4123, -4864, 1520), (4864,
    3173, -3040), (1520, 3040, 5605)), 4, 4, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0086 : BasePool := (.leaf ⟨((-3555, 720, -5460), (1248,
    6435, 36), (5364, -1020, -3627)), 0, 3, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0087 : BasePool := (.node gPool5p18_pool18Part0085
    gPool5p18_pool18Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0088 : BasePool := (.leaf ⟨((-425, -6250, -1930), (1570,
    -1975, 6050), (-6350, -70, 1625)), 4, 0, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0089 : BasePool := (.leaf ⟨((4515, -3780, -2880), (-4644,
    -2667, -3780), (1008, 4644, -4515)), 0, 1, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0090 : BasePool := (.node gPool5p18_pool18Part0088
    gPool5p18_pool18Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0091 : BasePool := (.node gPool5p18_pool18Part0087
    gPool5p18_pool18Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0092 : BasePool := (.node gPool5p18_pool18Part0084
    gPool5p18_pool18Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0093 : BasePool := (.node gPool5p18_pool18Part0077
    gPool5p18_pool18Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0094 : BasePool := (.leaf ⟨((-3435, 1980, 5220), (4572,
    4515, 1296), (-3204, 4320, -3747)),
    0, 2, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0095 : BasePool := (.leaf ⟨((1437, -4320, 4716), (-5616,
    -3165, -1188), (3060, -3780, -4395)), 0, 2,
    1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0096 : BasePool := (.node gPool5p18_pool18Part0094
    gPool5p18_pool18Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0097 : BasePool := (.leaf ⟨((-6501, -720, -432), (-720,
    3045, 5760), (-432, 5760, -3099)), 0, 3,
    16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0098 : BasePool := (.leaf ⟨((3261, 2952, -4860), (-4248,
    4989, 180), (3780, 3060, 4395)), 0, 4, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0099 : BasePool := (.node gPool5p18_pool18Part0097
    gPool5p18_pool18Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0100 : BasePool := (.node gPool5p18_pool18Part0096
    gPool5p18_pool18Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0101 : BasePool := (.leaf ⟨((-4249, 4682, 1730), (-3370,
    -1015, -5530), (-3682, -4474, 3065)), 1,
    4, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0102 : BasePool := (.leaf ⟨((-2441, -638, 6050), (-3410,
    -5255, -1930), (5038, -3866, 1625)), 2, 1,
    12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0103 : BasePool := (.node gPool5p18_pool18Part0101
    gPool5p18_pool18Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0104 : BasePool := (.leaf ⟨((4345, 2830, 4010), (-3886,
    5255, 502), (-2998, -2710, 5161)), 2, 2,
    11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0105 : BasePool := (.leaf ⟨((-2695, 4010, -4430), (-3878,
    -4871, -2050), (-4546, 1778, 4375)), 2, 4, 4,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0106 : BasePool := (.node gPool5p18_pool18Part0104
    gPool5p18_pool18Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0107 : BasePool := (.node gPool5p18_pool18Part0103
    gPool5p18_pool18Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0108 : BasePool := (.node gPool5p18_pool18Part0100
    gPool5p18_pool18Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0109 : BasePool := (.leaf ⟨((5735, -1454, 2822), (-3170,
    -2935, 4930), (170, -5678,
    -3271)), 3, 6, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0110 : BasePool := (.leaf ⟨((55, 5090, 4130), (-4942,
    -2681,
    3370), (4306, -3142, 3815)),
    4, 1, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0111 : BasePool := (.node gPool5p18_pool18Part0109
    gPool5p18_pool18Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0112 : BasePool := (.leaf ⟨((-855, 6270, -1710), (3990,
    -855, -5130), (-5130, -1710,
    -3705)), 0, 0, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0113 : BasePool := (.leaf ⟨((855, 2394, -6042), (-3990,
    -4617, -2394), (-5130, 3990,
    855)), 0, 6, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0114 : BasePool := (.node gPool5p18_pool18Part0112
    gPool5p18_pool18Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0115 : BasePool := (.node gPool5p18_pool18Part0111
    gPool5p18_pool18Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0116 : BasePool := (.leaf ⟨((315, -4320, 4920), (2880,
    4515,
    3780), (-5880,
    1980, 2115)), 0, 0, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0117 : BasePool := (.leaf ⟨((-3591, -5130, 1938), (-3990,
    855, -5130), (3762, -3990,
    -3591)), 0, 3, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0118 : BasePool := (.node gPool5p18_pool18Part0116
    gPool5p18_pool18Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0119 : BasePool := (.leaf ⟨((5705, -2390, -2170), (-2510,
    -6055, 70), (-2030, 770,
    -6185)), 3, 0, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0120 : BasePool := (.leaf ⟨((185, 4270, -4970), (-6230,
    1655, 1190), (2030, 4690, 4105)),
    4, 0, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0121 : BasePool := (.node gPool5p18_pool18Part0119
    gPool5p18_pool18Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0122 : BasePool := (.node gPool5p18_pool18Part0118
    gPool5p18_pool18Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0123 : BasePool := (.node gPool5p18_pool18Part0115
    gPool5p18_pool18Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0124 : BasePool := (.node gPool5p18_pool18Part0108
    gPool5p18_pool18Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0125 : BasePool := (.node gPool5p18_pool18Part0093
    gPool5p18_pool18Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0126 : BasePool := (.node gPool5p18_pool18Part0062
    gPool5p18_pool18Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0127 : BasePool := (.leaf ⟨((-1955, 5060, -3680),
    (-2116, -4163, -4600), (-5888, -184, 2875)), 3, 1, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0128 : BasePool := (.leaf ⟨((2665, -5882, -1126),
    (-1370, 601, -6382), (5830, 2830, -985)), 2, 5, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0129 : BasePool := (.node gPool5p18_pool18Part0127
    gPool5p18_pool18Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0130 : BasePool := (.leaf ⟨((3655, 5110, -1870),
    (2170, 697, 6146), (4990, -4046, -1303)), 2, 5, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0131 : BasePool := (.leaf ⟨((4105, 3934, -3262), (-2030,
    5095, 3590), (4690, -1238, 4409)), 2, 6, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0132 : BasePool := (.node gPool5p18_pool18Part0130
    gPool5p18_pool18Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0133 : BasePool := (.node gPool5p18_pool18Part0129
    gPool5p18_pool18Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0134 : BasePool := (.leaf ⟨((-5255, -1570, 3590),
    (3394, -4825, 2858), (1958, 4150, 4681)), 4, 3, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0135 : BasePool := (.leaf ⟨((1045, -4180, -4940), (-380,
    -5035, 4180), (-6460, -380, -1045)), 3, 0, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0136 : BasePool := (.node gPool5p18_pool18Part0134
    gPool5p18_pool18Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0137 : BasePool := (.leaf ⟨((-2645, -3956, -4508),
    (-5060, 4117, -644), (3220, 3220, -4715)), 1, 5, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0138 : BasePool := (.leaf ⟨((2645, -5060, 3220), (3956,
    4117, 3220), (-4508, 644, 4715)), 4, 4, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0139 : BasePool := (.node gPool5p18_pool18Part0137
    gPool5p18_pool18Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0140 : BasePool := (.node gPool5p18_pool18Part0136
    gPool5p18_pool18Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0141 : BasePool := (.node gPool5p18_pool18Part0133
    gPool5p18_pool18Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0142 : BasePool := (.leaf ⟨((5475, -3600,
    180), (3600, 5445, -600), (180, 600, 6525)), 0, 0, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0143 : BasePool := (.leaf ⟨((-3325, -5548, -1064),
    (1900, -2261, 5852), (-5320, 2660, 2755)), 2, 5, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0144 : BasePool := (.node gPool5p18_pool18Part0142
    gPool5p18_pool18Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0145 : BasePool := (.leaf ⟨((475, 1976, -6232),
    (-5320, -3515, -1520), (-3800, 5168, 1349)), 4, 5, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0146 : BasePool := (.leaf ⟨((253, -1196, 6440), (3220,
    5635, 920), (-5704, 3128, 805)), 2, 1, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0147 : BasePool := (.node gPool5p18_pool18Part0145
    gPool5p18_pool18Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0148 : BasePool := (.node gPool5p18_pool18Part0144
    gPool5p18_pool18Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0149 : BasePool := (.leaf ⟨((-1045, -380, 6460),
    (-6460, -323, -1064), (380, -6536, -323)), 4, 5, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0150 : BasePool := (.leaf ⟨((195, -2340, -6120), (5220,
    -3645, 1560), (-3960, -4920, 1755)), 0, 0, 20, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0151 : BasePool := (.node gPool5p18_pool18Part0149
    gPool5p18_pool18Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0152 : BasePool := (.leaf ⟨((2603, -6004, 380),
    (5396, 2147, -3040), (2660, 1520, 5795)), 1, 4, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0153 : BasePool := (.leaf ⟨((-1349, -3800, 5168), (-6232,
    -475, -1976), (1520, -5320, -3515)), 2, 2, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0154 : BasePool := (.node gPool5p18_pool18Part0152
    gPool5p18_pool18Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0155 : BasePool := (.node gPool5p18_pool18Part0151
    gPool5p18_pool18Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0156 : BasePool := (.node gPool5p18_pool18Part0148
    gPool5p18_pool18Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0157 : BasePool := (.node gPool5p18_pool18Part0141
    gPool5p18_pool18Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0158 : BasePool := (.leaf ⟨((-6365, 1520, 380), (-608,
    -931,
    -6460), (-1444, -6308, 1045)), 4, 4, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0159 : BasePool := (.leaf ⟨((931,
    -1520, 6308), (608, 6365, 1444), (-6460, 380, 1045)), 2, 2, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0160 : BasePool := (.node gPool5p18_pool18Part0158
    gPool5p18_pool18Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0161 : BasePool := (.leaf ⟨((-2695,
    -4010, -4430), (-1310, -4345, 4730), (-5830, 2830, 985)), 4, 0, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0162 : BasePool := (.leaf ⟨((-2205, 3276,
    5232), (5460, -1557, 3276), (2880, 5460, -2205)), 0, 6, 19, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0163 : BasePool := (.node gPool5p18_pool18Part0161
    gPool5p18_pool18Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0164 : BasePool := (.node gPool5p18_pool18Part0160
    gPool5p18_pool18Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0165 : BasePool := (.leaf ⟨((1045, -380, 6460), (1444,
    -6365, -608), (6308, 1520, -931)), 1, 2, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0166 : BasePool := (.leaf ⟨((-1045,
    1444, -6308), (380, -6365, -1520), (-6460, -608, 931)), 4, 5, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0167 : BasePool := (.node gPool5p18_pool18Part0165
    gPool5p18_pool18Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0168 : BasePool := (.leaf ⟨((6295,
    -1210, 1370), (590, -3305, -5630), (1730, 5530, -3065)), 4, 0, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0169 : BasePool := (.leaf ⟨((4779, -3828,
    -2340), (-972, -4221, 4920), (-4380, -3240, -3645)), 0, 1, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0170 : BasePool := (.node gPool5p18_pool18Part0168
    gPool5p18_pool18Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0171 : BasePool := (.node gPool5p18_pool18Part0167
    gPool5p18_pool18Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0172 : BasePool := (.node gPool5p18_pool18Part0164
    gPool5p18_pool18Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0173 : BasePool := (.leaf ⟨((-2883, 4356, -3960), (1980,
    -3435, -5220), (-5544, -3492, 195)), 0, 1, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0174 : BasePool := (.leaf ⟨((-2781, 3492, -4800), (-5892,
    -981, 2700), (720, 5460, 3555)), 0, 1, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0175 : BasePool := (.node gPool5p18_pool18Part0173
    gPool5p18_pool18Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0176 : BasePool := (.leaf ⟨((477, -4164, 5040), (5220,
    3285,
    2220), (-3936, 3852, 3555)), 0, 1, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0177 : BasePool := (.leaf ⟨((27, -4464, 4800), (-1680,
    4635,
    4320), (-6336, -1248, -1125)), 0, 1, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0178 : BasePool := (.node gPool5p18_pool18Part0176
    gPool5p18_pool18Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0179 : BasePool := (.node gPool5p18_pool18Part0175
    gPool5p18_pool18Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0180 : BasePool := (.leaf ⟨((-315, -2880, 5880), (-6528,
    -315, -504), (504, -5880, -2853)), 0, 2, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0181 : BasePool := (.leaf ⟨((-5973, 2700, -36), (1836,
    4125,
    4752), (1980, 4320, -4515)), 0, 3, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0182 : BasePool := (.node gPool5p18_pool18Part0180
    gPool5p18_pool18Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0183 : BasePool := (.leaf ⟨((3645, -4380, -3240), (-2340,
    -4779, 3828), (-4920, -972, -4221)), 0, 5, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0184 : BasePool := (.leaf ⟨((-1155, 5580, 3240), (5580,
    -789, 3348), (3240, 3348, -4611)), 0, 5, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0185 : BasePool := (.node gPool5p18_pool18Part0183
    gPool5p18_pool18Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0186 : BasePool := (.node gPool5p18_pool18Part0182
    gPool5p18_pool18Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0187 : BasePool := (.node gPool5p18_pool18Part0179
    gPool5p18_pool18Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0188 : BasePool := (.node gPool5p18_pool18Part0172
    gPool5p18_pool18Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0189 : BasePool := (.node gPool5p18_pool18Part0157
    gPool5p18_pool18Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0190 : BasePool := (.leaf ⟨((-6525, -588, 216), (180,
    405,
    6540), (-600, 6516,
    -387)), 0, 5, 20, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0191 : BasePool := (.leaf ⟨((1175, -3250, 5570), (-4570,
    3575, 3050), (-4550, -4430,
    -1625)), 1, 0, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0192 : BasePool := (.node gPool5p18_pool18Part0190
    gPool5p18_pool18Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0193 : BasePool := (.leaf ⟨((3095, -5770, 310), (2030,
    1415,
    6070), (-5410, -2770,
    2455)), 2, 0, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0194 : BasePool := (.leaf ⟨((-4293, -4920, 576), (-1224,
    315, -6432), (4800, -4320,
    -1125)), 0, 2, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0195 : BasePool := (.node gPool5p18_pool18Part0193
    gPool5p18_pool18Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0196 : BasePool := (.node gPool5p18_pool18Part0192
    gPool5p18_pool18Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0197 : BasePool := (.leaf ⟨((-453, 5760, 3096), (2304,
    3045,
    -5328),
    (-6120, 720, -2235)), 0, 2, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0198 : BasePool := (.leaf ⟨((-1749, 2340, -5868), (-6300,
    -195, 1800), (468,
    6120, 2301)), 0, 3, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0199 : BasePool := (.node gPool5p18_pool18Part0197
    gPool5p18_pool18Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0200 : BasePool := (.leaf ⟨((-453, 2304, -6120), (5760,
    3045, 720), (3096,
    -5328, -2235)), 0, 4, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0201 : BasePool := (.leaf ⟨((-195, 5220, 3960), (-6300,
    939,
    -1548), (-1800, -3852,
    4989)), 0, 5, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0202 : BasePool := (.node gPool5p18_pool18Part0200
    gPool5p18_pool18Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0203 : BasePool := (.node gPool5p18_pool18Part0199
    gPool5p18_pool18Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0204 : BasePool := (.node gPool5p18_pool18Part0196
    gPool5p18_pool18Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0205 : BasePool := (.leaf ⟨((1755, -3960, -4920), (4920,
    4059,
    -1512), (3960, -3288, 4059)), 0, 6, 20, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0206 : BasePool := (.leaf ⟨((3767, 5306, -790), (4906,
    -3017, 3130),
    (2170, -2390, -5705)), 1, 1, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0207 : BasePool := (.node gPool5p18_pool18Part0205
    gPool5p18_pool18Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0208 : BasePool := (.leaf ⟨((6025, 2350, -1070), (-2578,
    5321,
    -2830), (-146, 3022, 5815)), 1, 1, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0209 : BasePool := (.leaf ⟨((5993, 1274, 2330), (-2374,
    -7,
    6110),
    (1190, -6430, 455)), 1, 1, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0210 : BasePool := (.node gPool5p18_pool18Part0208
    gPool5p18_pool18Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0211 : BasePool := (.node gPool5p18_pool18Part0207
    gPool5p18_pool18Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0212 : BasePool := (.leaf ⟨((5879, 350, -2878), (1778,
    -5575,
    2954), (-2290, -3430, -5095)), 1, 2, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0213 : BasePool := (.leaf ⟨((2233, -5330, 3094), (-6110,
    -2345, 370),
    (806, -3010, -5767)), 1, 2, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0214 : BasePool := (.node gPool5p18_pool18Part0212
    gPool5p18_pool18Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0215 : BasePool := (.leaf ⟨((6407, -1030, 926), (-1210,
    -6295, 1370),
    (674, -1510, -6343)), 1, 2, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0216 : BasePool := (.leaf ⟨((-4327, 2030, -4486), (610,
    -5705, -3170),
    (-4886, -2510, 3577)), 1, 2, 20, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0217 : BasePool := (.node gPool5p18_pool18Part0215
    gPool5p18_pool18Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0218 : BasePool := (.node gPool5p18_pool18Part0214
    gPool5p18_pool18Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0219 : BasePool := (.node gPool5p18_pool18Part0211
    gPool5p18_pool18Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0220 : BasePool := (.node gPool5p18_pool18Part0204
    gPool5p18_pool18Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0221 : BasePool := (.leaf ⟨((1433, -5350,
    3506), (-4730, -3305, -3110), (4306, -1850, -4583)), 1, 3, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0222 : BasePool := (.leaf ⟨((-103, 50, 6554),
    (5150, 4055, 50), (-4054, 5150, -103)), 1, 3, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0223 : BasePool := (.node gPool5p18_pool18Part0221
    gPool5p18_pool18Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0224 : BasePool := (.leaf ⟨((2137, 5734, 2350),
    (-5734, 887, 3050), (2350, -3050, 5305)), 1, 4, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0225 : BasePool := (.leaf ⟨((5705, 2510, 2030), (302,
    3689, -5410), (-3214, 4802, 3095)), 1, 4, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0226 : BasePool := (.node gPool5p18_pool18Part0224
    gPool5p18_pool18Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0227 : BasePool := (.node gPool5p18_pool18Part0223
    gPool5p18_pool18Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0228 : BasePool := (.leaf ⟨((-4535, -4670,
    -770), (-3682, 4151, -3490), (2974, -1982, -5495)), 1, 4, 20, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0229 : BasePool := (.leaf ⟨((425, -2554,
    -6022), (1930, 5815, -2330), (6250, -1622, 1129)), 1, 5, 20, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0230 : BasePool := (.node gPool5p18_pool18Part0228
    gPool5p18_pool18Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0231 : BasePool := (.leaf ⟨((-2455,
    -5878, -1546), (-1910, 2329, -5822), (5770, -1730, -2585)), 1, 6, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0232 : BasePool := (.leaf ⟨((-2105,
    -3242, -5294), (4090, 3481, -3758), (4670, -4510, 905)), 1, 6, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0233 : BasePool := (.node gPool5p18_pool18Part0231
    gPool5p18_pool18Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0234 : BasePool := (.node gPool5p18_pool18Part0230
    gPool5p18_pool18Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0235 : BasePool := (.node gPool5p18_pool18Part0227
    gPool5p18_pool18Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0236 : BasePool := (.leaf ⟨((-599, -6482, 770), (-5390,
    55,
    -3730), (3682, -974, -5335)), 2, 1, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0237 : BasePool := (.leaf ⟨((-4937, -3866, 1910), (2966,
    -937, 5770), (-3130, 5210, 2455)), 2, 1, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0238 : BasePool := (.node gPool5p18_pool18Part0236
    gPool5p18_pool18Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0239 : BasePool := (.leaf ⟨((1961, -6190, 898), (-4898,
    -2105, -3814), (3890, 470, -5255)), 2, 2, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0240 : BasePool := (.leaf ⟨((-1111, 4430, 4702), (-2098,
    4265, -4514), (-6110, -2270, 695)), 2, 2, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0241 : BasePool := (.node gPool5p18_pool18Part0239
    gPool5p18_pool18Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0242 : BasePool := (.node gPool5p18_pool18Part0238
    gPool5p18_pool18Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0243 : BasePool := (.leaf ⟨((-2329, 1910, -5822), (5878,
    2455, -1546), (1730, -5770, -2585)), 2, 2, 6,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0244 : BasePool := (.leaf ⟨((-5143, -4030, 526), (2770,
    -2855, 5210), (-2974, 4310, 3943)), 2, 2, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0245 : BasePool := (.node gPool5p18_pool18Part0243
    gPool5p18_pool18Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0246 : BasePool := (.leaf ⟨((4535, 4730, -170), (-3274,
    3305, 4618), (3418, -3110, 4649)), 2, 2, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0247 : BasePool := (.leaf ⟨((-1895, 3670, 5090), (-5654,
    -3305, 278), (2722, -4310, 4121)), 2, 2, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0248 : BasePool := (.node gPool5p18_pool18Part0246
    gPool5p18_pool18Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0249 : BasePool := (.node gPool5p18_pool18Part0245
    gPool5p18_pool18Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0250 : BasePool := (.node gPool5p18_pool18Part0242
    gPool5p18_pool18Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0251 : BasePool := (.node gPool5p18_pool18Part0235
    gPool5p18_pool18Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0252 : BasePool := (.node gPool5p18_pool18Part0220
    gPool5p18_pool18Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0253 : BasePool := (.node gPool5p18_pool18Part0189
    gPool5p18_pool18Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0254 : BasePool := (.node gPool5p18_pool18Part0126
    gPool5p18_pool18Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0255 : BasePool := (.leaf ⟨((-889, -2710, 5902), (2902,
    -5495,
    -2086), (5810, 2330, 1945)), 2, 3, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0256 : BasePool := (.leaf ⟨((-6487, 590, -734), (-370,
    -6295, -1790),
    (-866, -1730, 6263)), 2, 3, 20, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0257 : BasePool := (.node gPool5p18_pool18Part0255
    gPool5p18_pool18Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0258 : BasePool := (.leaf ⟨((-5159, 3730, 1562), (-3262,
    -5335,
    1966), (2390, 770, 6055)), 2, 3, 20, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0259 : BasePool := (.leaf ⟨((1895, -5914, 2098), (-1030,
    -2455, -5990),
    (6190, 1402, -1639)), 2, 5, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0260 : BasePool := (.node gPool5p18_pool18Part0258
    gPool5p18_pool18Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0261 : BasePool := (.node gPool5p18_pool18Part0257
    gPool5p18_pool18Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0262 : BasePool := (.leaf ⟨((3305, -4618, 3274), (3110,
    4649,
    3418), (-4730, -170, 4535)), 2, 6, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0263 : BasePool := (.leaf ⟨((55, -1370, 6410), (-6550,
    233,
    106),
    (-250, -6406, -1367)), 2, 6, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0264 : BasePool := (.node gPool5p18_pool18Part0262
    gPool5p18_pool18Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0265 : BasePool := (.leaf ⟨((-2329, 5878, 1730), (1910,
    2455,
    -5770), (-5822, -1546, -2585)), 3, 1, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0266 : BasePool := (.leaf ⟨((2455, -3130, -5210), (-6074,
    -1465,
    -1982), (-218, 5570, -3449)), 3, 2, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0267 : BasePool := (.node gPool5p18_pool18Part0265
    gPool5p18_pool18Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0268 : BasePool := (.node gPool5p18_pool18Part0264
    gPool5p18_pool18Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0269 : BasePool := (.node gPool5p18_pool18Part0261
    gPool5p18_pool18Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0270 : BasePool := (.leaf ⟨((-41, 4538,
    -4730), (5990, -1895, -1870), (-2662, -4334, -4135)), 3, 4, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0271 : BasePool := (.leaf ⟨((5495, 3490, 770),
    (1982, -4151, 4670), (2974, -3682, -4535)), 3, 4, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0272 : BasePool := (.node gPool5p18_pool18Part0270
    gPool5p18_pool18Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0273 : BasePool := (.leaf ⟨((-5689, 202,
    -3250), (-3130, 1465, 5570), (898, 6386, -1175)), 3, 4, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0274 : BasePool := (.leaf ⟨((-6295, -1790,
    -370), (82, 1049, -6470), (1826, -6218, -985)), 3, 4, 20, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0275 : BasePool := (.node gPool5p18_pool18Part0273
    gPool5p18_pool18Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0276 : BasePool := (.node gPool5p18_pool18Part0272
    gPool5p18_pool18Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0277 : BasePool := (.leaf ⟨((-4345,
    -1310, 4730), (4670, -3047, 3446), (1510, 5654, 2953)), 3, 6, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0278 : BasePool := (.leaf ⟨((-5335, 826,
    -3718), (3130, -2695, -5090), (-2170, -5918, 1799)), 3, 6, 20, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0279 : BasePool := (.node gPool5p18_pool18Part0277
    gPool5p18_pool18Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0280 : BasePool := (.leaf ⟨((-1895,
    5990, -1870), (4538, -41, -4730), (-4334, -2662, -4135)), 4, 1, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0281 : BasePool := (.leaf ⟨((3095, 310,
    5770), (1622, -6329, -530), (5546, 1678, -3065)), 4, 1, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0282 : BasePool := (.node gPool5p18_pool18Part0280
    gPool5p18_pool18Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0283 : BasePool := (.node gPool5p18_pool18Part0279
    gPool5p18_pool18Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0284 : BasePool := (.node gPool5p18_pool18Part0276
    gPool5p18_pool18Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0285 : BasePool := (.node gPool5p18_pool18Part0269
    gPool5p18_pool18Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0286 : BasePool := (.leaf ⟨((5495, -1190, 3370), (-1478,
    4871, 4130), (-3254, -4222, 3815)), 4, 1, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0287 : BasePool := (.leaf ⟨((-6553, 154, -50), (154,
    5303,
    -3850), (-50, -3850, -5305)), 4, 4, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0288 : BasePool := (.node gPool5p18_pool18Part0286
    gPool5p18_pool18Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0289 : BasePool := (.leaf ⟨((3929, -422, 5230), (-4570,
    2935, 3670), (-2578, -5846, 1465)), 4, 4, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0290 : BasePool := (.leaf ⟨((5945, -530, 2710), (-2350,
    2407, 5626), (-1450, -6074, 1993)), 4, 5, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0291 : BasePool := (.node gPool5p18_pool18Part0289
    gPool5p18_pool18Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0292 : BasePool := (.node gPool5p18_pool18Part0288
    gPool5p18_pool18Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0293 : BasePool := (.leaf ⟨((-6295, 370, -1790), (-590,
    -6487, 734), (-1730, 866, 6263)), 4, 5, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0294 : BasePool := (.leaf ⟨((-4345, 4642, 1594), (-1790,
    -3481, 5258), (4570, 3050, 3575)), 4, 6, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0295 : BasePool := (.node gPool5p18_pool18Part0293
    gPool5p18_pool18Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0296 : BasePool := (.leaf ⟨((2455, 5762, 1934), (2290,
    -2809, 5462), (5630, -1370, -3065)), 4, 6, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0297 : BasePool := (.leaf ⟨((-2185, -4370, 4370), (-4370,
    -2185, -4370), (4370, -4370, -2185)), 3, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0298 : BasePool := (.node gPool5p18_pool18Part0296
    gPool5p18_pool18Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0299 : BasePool := (.node gPool5p18_pool18Part0295
    gPool5p18_pool18Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0300 : BasePool := (.node gPool5p18_pool18Part0292
    gPool5p18_pool18Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0301 : BasePool := (.leaf ⟨((2185, -4370, 4370), (-874,
    -4807, -4370), (6118, 874, -2185)), 2, 1,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0302 : BasePool := (.leaf ⟨((-1219, -4508, 4600), (92,
    4669,
    4600), (-6440, 920, -805)), 4, 4, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0303 : BasePool := (.node gPool5p18_pool18Part0301
    gPool5p18_pool18Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0304 : BasePool := (.leaf ⟨((-5465, 3470, -1030), (2330,
    1945, -5810), (-2770, -5210, -2855)), 4, 0, 7,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0305 : BasePool := (.leaf ⟨((-5909, 988, -2660), (380,
    6365,
    1520), (2812, 1216, -5795)), 1, 1, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0306 : BasePool := (.node gPool5p18_pool18Part0304
    gPool5p18_pool18Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0307 : BasePool := (.node gPool5p18_pool18Part0303
    gPool5p18_pool18Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0308 : BasePool := (.leaf ⟨((5815, -2330, 1930), (-1070,
    -5495, -3410), (2830, 2710, -5255)), 1, 0,
    20, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0309 : BasePool := (.leaf ⟨((1945, -3470, 5210), (2330,
    5465, 2770), (-5810, 1030, 2855)), 2, 0, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0310 : BasePool := (.node gPool5p18_pool18Part0308
    gPool5p18_pool18Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0311 : BasePool := (.leaf ⟨((3435, -180, 5580), (-1980,
    -6165, 1020), (5220, -2220, -3285)), 0, 0, 20,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0312 : BasePool := (.leaf ⟨((2645, 2116, -5612), (460,
    -6187, -2116), (-5980, 460, -2645)), 4, 5, 11,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0313 : BasePool := (.node gPool5p18_pool18Part0311
    gPool5p18_pool18Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0314 : BasePool := (.node gPool5p18_pool18Part0310
    gPool5p18_pool18Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0315 : BasePool := (.node gPool5p18_pool18Part0307
    gPool5p18_pool18Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0316 : BasePool := (.node gPool5p18_pool18Part0300
    gPool5p18_pool18Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0317 : BasePool := (.node gPool5p18_pool18Part0285
    gPool5p18_pool18Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0318 : BasePool := (.leaf ⟨((2105, -5770, -2290), (-4670,
    -3065,
    3430), (-4090, 530, -5095)), 1, 0, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0319 : BasePool := (.leaf ⟨((-6025, 2150, 1430), (-1070,
    1225, -6350),
    (-2350, -6070, -775)), 1, 0, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0320 : BasePool := (.node gPool5p18_pool18Part0318
    gPool5p18_pool18Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0321 : BasePool := (.leaf ⟨((4345, 4790, 1070), (610,
    -1945,
    6230),
    (4870, -4030, -1735)), 4, 0, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0322 : BasePool := (.leaf ⟨((3095, 310, 5770), (-5410,
    2455,
    2770), (-2030,
    -6070, 1415)), 4, 0, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0323 : BasePool := (.node gPool5p18_pool18Part0321
    gPool5p18_pool18Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0324 : BasePool := (.node gPool5p18_pool18Part0320
    gPool5p18_pool18Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0325 : BasePool := (.leaf ⟨((1437, 4716, 4320), (3060,
    -4395,
    3780), (5616, 1188, -3165)), 0, 1, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0326 : BasePool := (.leaf ⟨((-5691, 1512, -2880), (1512,
    -3909,
    -5040), (-2880, -5040, 3045)), 0, 1, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0327 : BasePool := (.node gPool5p18_pool18Part0325
    gPool5p18_pool18Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0328 : BasePool := (.leaf ⟨((-1557, -5124, 3780), (-6300,
    675, -1680), (924, -4032, -5085)), 0, 4, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0329 : BasePool := (.leaf ⟨((-5931, 708, 2700), (1692,
    -4131,
    4800), (2220, 5040, 3555)), 0, 4, 19, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0330 : BasePool := (.node gPool5p18_pool18Part0328
    gPool5p18_pool18Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0331 : BasePool := (.node gPool5p18_pool18Part0327
    gPool5p18_pool18Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0332 : BasePool := (.node gPool5p18_pool18Part0324
    gPool5p18_pool18Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0333 : BasePool := (.leaf ⟨((1625, 6050,
    -1930), (5038, -2441, -3410), (-3866, -638, -5255)), 1, 1, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0334 : BasePool := (.leaf ⟨((-2855, -1030,
    5810), (-5830, -503, -2954), (910, -6454, -697)), 4, 5, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0335 : BasePool := (.node gPool5p18_pool18Part0333
    gPool5p18_pool18Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0336 : BasePool := (.leaf ⟨((-3095,
    4430, 3710), (5410, 743, 3626), (2030, 4774, -4007)), 4, 6, 19, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0337 : BasePool := (.leaf ⟨((5795, 380,
    3040), (380, 6365, -1520), (-3040, 1520, 5605)), 2, 0, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0338 : BasePool := (.node gPool5p18_pool18Part0336
    gPool5p18_pool18Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0339 : BasePool := (.node gPool5p18_pool18Part0335
    gPool5p18_pool18Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0340 : BasePool := (.leaf ⟨((855,
    1710, -6270), (-114, 6327, 1710), (6498, -114, 855)), 0, 4, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0341 : BasePool := (.leaf ⟨((-453, 5760,
    -3096), (2304, 3045, 5328), (6120, -720, -2235)), 0, 3, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0342 : BasePool := (.node gPool5p18_pool18Part0340
    gPool5p18_pool18Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0343 : BasePool := (.leaf ⟨((2645, 3956,
    -4508), (5060, -4117, -644), (-3220, -3220, -4715)), 2, 6, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0344 : BasePool := (.leaf ⟨((4825, 1570, 4150),
    (250, 6025, -2570), (-4430, 2050, 4375)), 1, 0, 20, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0345 : BasePool := (.node gPool5p18_pool18Part0343
    gPool5p18_pool18Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0346 : BasePool := (.node gPool5p18_pool18Part0342
    gPool5p18_pool18Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0347 : BasePool := (.node gPool5p18_pool18Part0339
    gPool5p18_pool18Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0348 : BasePool := (.node gPool5p18_pool18Part0332
    gPool5p18_pool18Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0349 : BasePool := (.leaf ⟨((-425, -1570, 6350), (6250,
    -1975, -70), (1930, 6050, 1625)), 4, 0, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0350 : BasePool := (.leaf ⟨((-789,
    -5580, 3348), (-5580, -1155, -3240), (3348, -3240, -4611)), 0, 2, 20, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0351 : BasePool := (.node gPool5p18_pool18Part0349
    gPool5p18_pool18Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0352 : BasePool := (.leaf ⟨((5085, 1680, 3780), (-1680,
    -4635, 4320), (3780, -4320, -3165)), 0, 0, 20, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0353 : BasePool := (.leaf ⟨((5787, -1584, 2640), (-2640,
    -5445, 2520), (1584, -3288, -5445)), 0, 1, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0354 : BasePool := (.node gPool5p18_pool18Part0352
    gPool5p18_pool18Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0355 : BasePool := (.node gPool5p18_pool18Part0351
    gPool5p18_pool18Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0356 : BasePool := (.leaf ⟨((-765, 2988, -5784), (-2220,
    5355, 3060), (6120, 2316, 387)), 0, 6, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0357 : BasePool := (.leaf ⟨((-405, -6540, -180), (-1260,
    -99, 6432), (-6420, 432, -1251)), 0, 6, 20, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0358 : BasePool := (.node gPool5p18_pool18Part0356
    gPool5p18_pool18Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0359 : BasePool := (.leaf ⟨((4535, 4670, 770), (3886,
    -3065,
    -4298), (-2702, 3430, -4889)), 1, 3, 20, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0360 : BasePool := (.leaf ⟨((1175, 4550, -4570), (-742,
    -4519, -4690), (-6406, 1358, -295)), 1, 4, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0361 : BasePool := (.node gPool5p18_pool18Part0359
    gPool5p18_pool18Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0362 : BasePool := (.node gPool5p18_pool18Part0358
    gPool5p18_pool18Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0363 : BasePool := (.node gPool5p18_pool18Part0355
    gPool5p18_pool18Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0364 : BasePool := (.leaf ⟨((2057, -5950, -1826), (-5230,
    -2695, 2890), (-3374, 550, -5593)), 2, 3,
    20, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0365 : BasePool := (.leaf ⟨((1945, -5810, 2330), (350,
    2537,
    6034), (-6250, -1666, 1063)), 2, 6, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0366 : BasePool := (.node gPool5p18_pool18Part0364
    gPool5p18_pool18Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0367 : BasePool := (.leaf ⟨((-3305, 4310, -3670), (278,
    -4121, -5090), (-5654, -2722, 1895)), 4, 1, 12,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0368 : BasePool := (.leaf ⟨((1703, 1654, -6110), (2854,
    5447, 2270), (5650, -3250, 695)), 4, 1, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0369 : BasePool := (.node gPool5p18_pool18Part0367
    gPool5p18_pool18Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0370 : BasePool := (.node gPool5p18_pool18Part0366
    gPool5p18_pool18Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0371 : BasePool := (.leaf ⟨((5305, -3850, 50), (-3850,
    -5303, 154), (-50, -154, -6553)), 4, 6, 11,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0372 : BasePool := (.leaf ⟨((-1045, 380, 6460), (-4180,
    -5035, -380), (4940, -4180, 1045)), 2, 0, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0373 : BasePool := (.node gPool5p18_pool18Part0371
    gPool5p18_pool18Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0374 : BasePool := (.leaf ⟨((-2115, 1980, -5880), (-3780,
    4515, 2880), (4920, 4320, -315)), 0, 0, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0375 : BasePool := (.leaf ⟨((-5795, -1520, -2660),
    (-3040,
    2147, 5396), (-380, 6004, -2603)), 1, 5, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0376 : BasePool := (.node gPool5p18_pool18Part0374
    gPool5p18_pool18Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0377 : BasePool := (.node gPool5p18_pool18Part0373
    gPool5p18_pool18Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0378 : BasePool := (.node gPool5p18_pool18Part0370
    gPool5p18_pool18Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0379 : BasePool := (.node gPool5p18_pool18Part0363
    gPool5p18_pool18Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0380 : BasePool := (.node gPool5p18_pool18Part0348
    gPool5p18_pool18Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0381 : BasePool := (.node gPool5p18_pool18Part0317
    gPool5p18_pool18Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0382 : BasePool := (.leaf ⟨((1155, -5580, 3240), (-5940,
    -2205, -1680),
    (2520, -2640, -5445)), 0, 0, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0383 : BasePool := (.leaf ⟨((405, -3780, 5340), (1260,
    -5205, -3780),
    (6420, 1260, 405)), 0, 0, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0384 : BasePool := (.node gPool5p18_pool18Part0382
    gPool5p18_pool18Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0385 : BasePool := (.leaf ⟨((1955, 92, -6256), (5980,
    -1955,
    1840),
    (-1840, -6256, -667)), 1, 6, 19, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0386 : BasePool := (.leaf ⟨((-2855, -4310, 4030), (-910,
    4745, 4430),
    (-5830, 1370, -2665)), 1, 0, 20, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0387 : BasePool := (.node gPool5p18_pool18Part0385
    gPool5p18_pool18Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0388 : BasePool := (.node gPool5p18_pool18Part0384
    gPool5p18_pool18Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0389 : BasePool := (.leaf ⟨((5335, -770, -3730), (-1430,
    5545, -3190), (3530, 3410, 4345)), 2, 0, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0390 : BasePool := (.leaf ⟨((-765, -4488, 4716), (6120,
    -2115,
    -1020), (2220, 4284, 4437)), 0, 5, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0391 : BasePool := (.node gPool5p18_pool18Part0389
    gPool5p18_pool18Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0392 : BasePool := (.leaf ⟨((-185, -4970, 4270), (-3766,
    -3415, -4138), (5362, -2570, -2759)), 1, 2, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0393 : BasePool := (.leaf ⟨((455, 2330, -6110), (-6506,
    -455,
    -658), (-658, 6110, 2281)), 2, 2, 20, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0394 : BasePool := (.node gPool5p18_pool18Part0392
    gPool5p18_pool18Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0395 : BasePool := (.node gPool5p18_pool18Part0391
    gPool5p18_pool18Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0396 : BasePool := (.node gPool5p18_pool18Part0388
    gPool5p18_pool18Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0397 : BasePool := (.leaf ⟨((1895, -3670,
    -5090), (-1030, 5063, -4034), (6190, 1966, 887)), 2, 6, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0398 : BasePool := (.leaf ⟨((-2585, -5822,
    1546), (-1730, 2329, 5878), (-5770, 1910, -2455)), 1, 6, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0399 : BasePool := (.node gPool5p18_pool18Part0397
    gPool5p18_pool18Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0400 : BasePool := (.leaf ⟨((-3833,
    5306, -350), (2506, 2183, 5650), (4690, 3170, -3305)), 3, 1, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0401 : BasePool := (.leaf ⟨((631, 842, 6470),
    (4870, 4265, -1030), (-4342, 4906, -215)), 4, 4, 19, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0402 : BasePool := (.node gPool5p18_pool18Part0400
    gPool5p18_pool18Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0403 : BasePool := (.node gPool5p18_pool18Part0399
    gPool5p18_pool18Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0404 : BasePool := (.leaf ⟨((-6187,
    -460, 2116), (-2116, 2645, -5612), (-460, -5980, -2645)), 2, 3, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0405 : BasePool := (.leaf ⟨((2755, 5320,
    2660), (5320, -893, -3724), (-2660, 3724, -4693)), 2, 5, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0406 : BasePool := (.node gPool5p18_pool18Part0404
    gPool5p18_pool18Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0407 : BasePool := (.leaf ⟨((3165, 3780,
    4320), (-3780, 5085, -1680), (-4320, -1680, 4635)), 0, 0, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0408 : BasePool := (.leaf ⟨((3515, 1520,
    -5320), (-1520, -5795, -2660), (-5320, 2660, -2755)), 1, 0, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0409 : BasePool := (.node gPool5p18_pool18Part0407
    gPool5p18_pool18Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0410 : BasePool := (.node gPool5p18_pool18Part0406
    gPool5p18_pool18Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0411 : BasePool := (.node gPool5p18_pool18Part0403
    gPool5p18_pool18Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0412 : BasePool := (.node gPool5p18_pool18Part0396
    gPool5p18_pool18Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0413 : BasePool := (.leaf ⟨((2205, -5580, -2640), (5940,
    1155, 2520), (-1680, -3240, 5445)), 0, 0, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0414 : BasePool := (.leaf ⟨((1045, -6460, -380), (6308,
    931,
    1520), (-1444, -608, 6365)), 3, 4, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0415 : BasePool := (.node gPool5p18_pool18Part0413
    gPool5p18_pool18Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0416 : BasePool := (.leaf ⟨((-6075, -1680, -1800),
    (-1680,
    -675, 6300), (-1800, 6300, 195)), 0, 0, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0417 : BasePool := (.leaf ⟨((-675, -1680, -6300), (-1680,
    -6075, 1800), (-6300, 1800, 195)), 0, 0, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0418 : BasePool := (.node gPool5p18_pool18Part0416
    gPool5p18_pool18Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0419 : BasePool := (.node gPool5p18_pool18Part0415
    gPool5p18_pool18Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0420 : BasePool := (.leaf ⟨((3173, 4864, -3040), (-4864,
    4123, 1520), (3040, 1520, 5605)), 3, 1, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0421 : BasePool := (.leaf ⟨((195, 3960, -5220), (-6120,
    -1755, -1560), (-2340, 4920, 3645)), 0, 0, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0422 : BasePool := (.node gPool5p18_pool18Part0420
    gPool5p18_pool18Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0423 : BasePool := (.leaf ⟨((-1755, -6120, -1560), (3960,
    195, -5220), (4920, -2340, 3645)), 0, 0, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0424 : BasePool := (.leaf ⟨((-3415, 4970, 2570), (5570,
    3305, 1010), (-530, 2710, -5945)), 1, 0, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0425 : BasePool := (.node gPool5p18_pool18Part0423
    gPool5p18_pool18Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0426 : BasePool := (.node gPool5p18_pool18Part0422
    gPool5p18_pool18Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0427 : BasePool := (.node gPool5p18_pool18Part0419
    gPool5p18_pool18Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0428 : BasePool := (.leaf ⟨((55, -5090, -4130), (-6410,
    -905, 1030), (-1370, 4030, -4985)),
    1, 0, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0429 : BasePool := (.leaf ⟨((-3065, -4670, 3430), (-5770,
    2105, -2290), (530, -4090, -5095)), 1, 0,
    16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0430 : BasePool := (.node gPool5p18_pool18Part0428
    gPool5p18_pool18Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0431 : BasePool := (.leaf ⟨((1225, 6070, 2150), (6350,
    -775,
    -1430), (-1070, 2350, -6025)), 2,
    0, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0432 : BasePool := (.leaf ⟨((5465, 2330, 2770), (-3470,
    1945, 5210), (1030, -5810, 2855)), 2, 0, 2,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0433 : BasePool := (.node gPool5p18_pool18Part0431
    gPool5p18_pool18Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0434 : BasePool := (.node gPool5p18_pool18Part0430
    gPool5p18_pool18Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0435 : BasePool := (.leaf ⟨((4055, -4150, -3050), (-5150,
    -3305, -2350), (-50, 3850,
    -5305)), 2, 0, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0436 : BasePool := (.leaf ⟨((-1155, -6408, 756), (2520,
    -1155, -5940), (5940, -756,
    2667)), 0, 5, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0437 : BasePool := (.node gPool5p18_pool18Part0435
    gPool5p18_pool18Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0438 : BasePool := (.leaf ⟨((-5815, 1070, -2830), (2330,
    5495, -2710), (1930,
    -3410, -5255)), 1, 0, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0439 : BasePool := (.leaf ⟨((1225, -6350, -1070), (-6070,
    -775, -2350), (2150,
    1430, -6025)), 1, 0, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0440 : BasePool := (.node gPool5p18_pool18Part0438
    gPool5p18_pool18Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0441 : BasePool := (.node gPool5p18_pool18Part0437
    gPool5p18_pool18Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0442 : BasePool := (.node gPool5p18_pool18Part0434
    gPool5p18_pool18Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0443 : BasePool := (.node gPool5p18_pool18Part0427
    gPool5p18_pool18Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0444 : BasePool := (.node gPool5p18_pool18Part0412
    gPool5p18_pool18Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0445 : BasePool := (.leaf ⟨((6265, 1870,
    470), (1030, -1895, -6190), (-1630, 5990, -2105)), 2, 0, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0446 : BasePool := (.leaf ⟨((4345, 610, -4870),
    (4790, -1945, 4030), (-1070, -6230, -1735)), 2, 0, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0447 : BasePool := (.node gPool5p18_pool18Part0445
    gPool5p18_pool18Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0448 : BasePool := (.leaf ⟨((3305, 1730,
    -5390), (-4730, -2585, -3730), (-3110, 5770, -55)), 2, 0, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0449 : BasePool := (.leaf ⟨((-2085, -1080,
    -6120), (-4536, 4677, 720), (4248, 4464, -2235)), 0, 1, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0450 : BasePool := (.node gPool5p18_pool18Part0448
    gPool5p18_pool18Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0451 : BasePool := (.node gPool5p18_pool18Part0447
    gPool5p18_pool18Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0452 : BasePool := (.leaf ⟨((-789, 3348, 5580), (3348,
    -4611, 3240), (5580, 3240, -1155)), 0, 1, 19, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0453 : BasePool := (.leaf ⟨((-4515, 1296, -4572), (-4320,
    -3747, 3204), (-1980, 5220, 3435)), 0, 5, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0454 : BasePool := (.node gPool5p18_pool18Part0452
    gPool5p18_pool18Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0455 : BasePool := (.leaf ⟨((-2085, -4536, 4248), (-1080,
    4677, 4464), (-6120, 720, -2235)), 0, 6, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0456 : BasePool := (.leaf ⟨((3645, 1080, 5340), (-3240,
    5595, 1080), (-4380, -3240, 3645)), 0, 0, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0457 : BasePool := (.node gPool5p18_pool18Part0455
    gPool5p18_pool18Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0458 : BasePool := (.node gPool5p18_pool18Part0454
    gPool5p18_pool18Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0459 : BasePool := (.node gPool5p18_pool18Part0451
    gPool5p18_pool18Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0460 : BasePool := (.leaf ⟨((195, -3960, -5220), (6120,
    -1755, 1560), (-2340, -4920, 3645)), 0, 0,
    5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0461 : BasePool := (.leaf ⟨((-55, -5950, 2750), (6550,
    55,
    250), (-250, 2750, 5945)), 1, 0, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0462 : BasePool := (.node gPool5p18_pool18Part0460
    gPool5p18_pool18Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0463 : BasePool := (.leaf ⟨((-6025, -2350, -1070), (1430,
    -775, -6350), (2150, -6070, 1225)), 2, 0, 11,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0464 : BasePool := (.leaf ⟨((2935, 3170, 4930), (3670,
    3305,
    -4310), (-4570, 4690, -295)), 3, 0, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0465 : BasePool := (.node gPool5p18_pool18Part0463
    gPool5p18_pool18Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0466 : BasePool := (.node gPool5p18_pool18Part0462
    gPool5p18_pool18Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0467 : BasePool := (.leaf ⟨((2455, -4990, -3470), (5210,
    3655, -1570), (3130, -2170, 5335)), 3, 0,
    12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0468 : BasePool := (.leaf ⟨((3429, 4272, -3600), (5328,
    -3771, 600), (-1680, -3240, -5445)), 0, 1, 6,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0469 : BasePool := (.node gPool5p18_pool18Part0467
    gPool5p18_pool18Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0470 : BasePool := (.leaf ⟨((4611, 3348, 3240), (3348,
    789,
    -5580), (-3240, 5580, -1155)), 0, 1, 16,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0471 : BasePool := (.leaf ⟨((1917, -6120, 1356), (2856,
    2115, 5508), (-5580, -1020, 3285)), 0, 2, 2,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0472 : BasePool := (.node gPool5p18_pool18Part0470
    gPool5p18_pool18Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0473 : BasePool := (.node gPool5p18_pool18Part0469
    gPool5p18_pool18Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0474 : BasePool := (.node gPool5p18_pool18Part0466
    gPool5p18_pool18Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0475 : BasePool := (.node gPool5p18_pool18Part0459
    gPool5p18_pool18Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0476 : BasePool := (.leaf ⟨((-315, 5880, -2880), (-6408,
    315, 1344), (1344,
    2880, 5733)), 0, 3, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0477 : BasePool := (.leaf ⟨((5157, 3240, 2424), (-3624,
    5445, 432), (-1800, -1680,
    6075)), 0, 3, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0478 : BasePool := (.node gPool5p18_pool18Part0476
    gPool5p18_pool18Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0479 : BasePool := (.leaf ⟨((5931, 2220, 1692), (-2700,
    3555, 4800), (708, -5040,
    4131)), 0, 3, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0480 : BasePool := (.leaf ⟨((4221, 3240, -3828), (4920,
    -3645, 2340), (-972, -4380,
    -4779)), 0, 3, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0481 : BasePool := (.node gPool5p18_pool18Part0479
    gPool5p18_pool18Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0482 : BasePool := (.node gPool5p18_pool18Part0478
    gPool5p18_pool18Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0483 : BasePool := (.leaf ⟨((405, -180, -6540), (588,
    -6525,
    216), (-6516,
    -600, -387)), 0, 3, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0484 : BasePool := (.leaf ⟨((2493, 3240, -5124), (-3624,
    -3645, -4068), (-4860,
    4380, 405)), 0, 3, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0485 : BasePool := (.node gPool5p18_pool18Part0483
    gPool5p18_pool18Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0486 : BasePool := (.leaf ⟨((-747, -6204, 1980), (1980,
    -2115, -5880), (6204,
    -72, 2115)), 0, 4, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0487 : BasePool := (.leaf ⟨((1755, 3960, -4920), (-2424,
    -4293, -4320), (-5832, 2976,
    315)), 0, 4, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0488 : BasePool := (.node gPool5p18_pool18Part0486
    gPool5p18_pool18Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0489 : BasePool := (.node gPool5p18_pool18Part0485
    gPool5p18_pool18Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0490 : BasePool := (.node gPool5p18_pool18Part0482
    gPool5p18_pool18Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0491 : BasePool := (.leaf ⟨((-3435, -3492, -4356), (5220,
    -195,
    -3960), (1980, -5544, 2883)), 0, 5, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0492 : BasePool := (.leaf ⟨((-315, -6528, 504), (-2880,
    -315, -5880),
    (5880, -504, -2853)), 0, 6, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0493 : BasePool := (.node gPool5p18_pool18Part0491
    gPool5p18_pool18Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0494 : BasePool := (.leaf ⟨((405, 4068, -5124), (4380,
    3645,
    3240),
    (4860, -3624, -2493)), 0, 6, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0495 : BasePool := (.leaf ⟨((5355, -3780, -60), (-60,
    -189,
    6552), (-3780,
    -5352, -189)), 0, 6, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0496 : BasePool := (.node gPool5p18_pool18Part0494
    gPool5p18_pool18Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0497 : BasePool := (.node gPool5p18_pool18Part0493
    gPool5p18_pool18Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0498 : BasePool := (.leaf ⟨((-405, -3780, 5340), (-4380,
    4131,
    2592), (-4860, -3408, -2781)), 0, 6, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0499 : BasePool := (.leaf ⟨((-765, -6228, -1896), (6420,
    -405,
    -1260), (1080, -2004, 6147)), 0, 6, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0500 : BasePool := (.node gPool5p18_pool18Part0498
    gPool5p18_pool18Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0501 : BasePool := (.leaf ⟨((-1155, 6264, 1548), (3240,
    1923,
    -5364), (-5580, -180, -3435)), 0, 6, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0502 : BasePool := (.leaf ⟨((-5593, -574, -3370), (3326,
    -2407,
    -5110), (-790, -6070, 2345)), 1, 1, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0503 : BasePool := (.node gPool5p18_pool18Part0501
    gPool5p18_pool18Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0504 : BasePool := (.node gPool5p18_pool18Part0500
    gPool5p18_pool18Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0505 : BasePool := (.node gPool5p18_pool18Part0497
    gPool5p18_pool18Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0506 : BasePool := (.node gPool5p18_pool18Part0490
    gPool5p18_pool18Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0507 : BasePool := (.node gPool5p18_pool18Part0475
    gPool5p18_pool18Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0508 : BasePool := (.node gPool5p18_pool18Part0444
    gPool5p18_pool18Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0509 : BasePool := (.node gPool5p18_pool18Part0381
    gPool5p18_pool18Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18Part0510 : BasePool := (.node gPool5p18_pool18Part0254
    gPool5p18_pool18Part0509)

/-- Generated certificate root. -/
noncomputable def pool18 : BasePool := gPool5p18_pool18Part0510

theorem pool18_ok : poolValid 19 23 dirs19 dirs23 pool18 = true := by
  decide +kernel

end Sun273568.Quad.Geo5
