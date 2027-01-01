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
noncomputable abbrev gPool5p18_pool18_part_0000 : BasePool := (.leaf ⟨((195, -1800, 6300), (-1800,
    -6075, -1680), (6300, -1680, -675)), 0, 0, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0001 : BasePool := (.leaf ⟨((-5795, 1520, -2660), (3040,
    2147,
    -5396), (-380, -6004, -2603)), 3, 6, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0002 : BasePool := (.node gPool5p18_pool18_part_0000
    gPool5p18_pool18_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0003 : BasePool := (.leaf ⟨((-3325, 1900, 5320), (-532,
    -6251, 1900), (5624, 532, 3325)), 4, 1, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0004 : BasePool := (.leaf ⟨((3305, 4970, -2710), (-5570,
    3415,
    -530), (1010, 2570, 5945)), 1, 0, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0005 : BasePool := (.node gPool5p18_pool18_part_0003
    gPool5p18_pool18_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0006 : BasePool := (.node gPool5p18_pool18_part_0002
    gPool5p18_pool18_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0007 : BasePool := (.leaf ⟨((-6147, 2004, 1080),
    (-1260, -405, -6420), (-1896, -6228, 765)), 0, 1, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0008 : BasePool := (.leaf ⟨((4515, -4320, 1980), (4752,
    4125, -1836), (-36, 2700, 5973)), 0, 3, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0009 : BasePool := (.node gPool5p18_pool18_part_0007
    gPool5p18_pool18_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0010 : BasePool := (.leaf ⟨((-4395, 4716, 1188), (-3060,
    -1437, -5616), (-3780, -4320, 3165)), 0, 5, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0011 : BasePool := (.leaf ⟨((-457, 5630, 3326), (-4990,
    -2455, 3470), (4226, -2290, 4457)), 1, 3, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0012 : BasePool := (.node gPool5p18_pool18_part_0010
    gPool5p18_pool18_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0013 : BasePool := (.node gPool5p18_pool18_part_0009
    gPool5p18_pool18_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0014 : BasePool := (.node gPool5p18_pool18_part_0006
    gPool5p18_pool18_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0015 : BasePool := (.leaf ⟨((-4345,
    3530, 3410), (314, -4345, 4898), (4898, 3410, 2711)), 1, 3, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0016 : BasePool := (.leaf ⟨((631, 4342,
    4870), (6470, 215, -1030), (-842, 4906, -4265)), 1, 4, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0017 : BasePool := (.node gPool5p18_pool18_part_0015
    gPool5p18_pool18_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0018 : BasePool := (.leaf ⟨((-4105, -70,
    -5110), (70, 6553, -146), (5110, -146, -4103)), 1, 5, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0019 : BasePool := (.leaf ⟨((-1063, -6250, 1666),
    (2330, -1945, -5810), (6034, -350, 2537)), 2, 2, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0020 : BasePool := (.node gPool5p18_pool18_part_0018
    gPool5p18_pool18_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0021 : BasePool := (.node gPool5p18_pool18_part_0017
    gPool5p18_pool18_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0022 : BasePool := (.leaf ⟨((-6263,
    -1790, 734), (1730, -6295, -590), (866, -370, 6487)), 2, 3, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0023 : BasePool := (.leaf ⟨((-2455, 4670,
    -3890), (5410, -233, -3694), (-2770, -4594, -3767)), 2, 5, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0024 : BasePool := (.node gPool5p18_pool18_part_0022
    gPool5p18_pool18_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0025 : BasePool := (.leaf ⟨((4391,
    -530, 4838), (2638, 5735, -1766), (-4090, 3130, 4055)), 3, 2, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0026 : BasePool := (.leaf ⟨((6551, 70,
    218), (218, -3815, -5326), (70, 5330, -3815)), 3, 2, 19, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0027 : BasePool := (.node gPool5p18_pool18_part_0025
    gPool5p18_pool18_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0028 : BasePool := (.node gPool5p18_pool18_part_0024
    gPool5p18_pool18_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0029 : BasePool := (.node gPool5p18_pool18_part_0021
    gPool5p18_pool18_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0030 : BasePool := (.node gPool5p18_pool18_part_0014
    gPool5p18_pool18_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0031 : BasePool := (.leaf ⟨((-4361, 902, -4810), (4550,
    -1625, -4430), (-1802, -6286, 455)), 4, 1, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0032 : BasePool := (.leaf ⟨((-3415, -530, -5570), (-5518,
    1399, 3250), (926, 6382, -1175)), 4, 4, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0033 : BasePool := (.node gPool5p18_pool18_part_0031
    gPool5p18_pool18_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0034 : BasePool := (.leaf ⟨((-5795, -2660, 1520), (2660,
    -2755, 5320), (-1520, 5320, 3515)), 2, 0, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0035 : BasePool := (.leaf ⟨((855, 6270, -1710), (-1710,
    1881, 6042), (6270, -342, 1881)), 0, 6, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0036 : BasePool := (.node gPool5p18_pool18_part_0034
    gPool5p18_pool18_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0037 : BasePool := (.node gPool5p18_pool18_part_0033
    gPool5p18_pool18_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0038 : BasePool := (.leaf ⟨((3815, -70, -5330), (-4130,
    4105, -3010), (3370, 5110, 2345)), 2, 0, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0039 : BasePool := (.leaf ⟨((3705, 4446, 3078), (-1710,
    4503, -4446), (-5130, 1710, 3705)), 0, 5, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0040 : BasePool := (.node gPool5p18_pool18_part_0038
    gPool5p18_pool18_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0041 : BasePool := (.leaf ⟨((253, 3220, -5704), (1196,
    -5635, -3128), (-6440, -920, -805)), 2, 3, 19, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0042 : BasePool := (.leaf ⟨((2645, -2116, -5612), (-460,
    -6187, 2116), (-5980, -460, -2645)), 2, 6, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0043 : BasePool := (.node gPool5p18_pool18_part_0041
    gPool5p18_pool18_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0044 : BasePool := (.node gPool5p18_pool18_part_0040
    gPool5p18_pool18_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0045 : BasePool := (.node gPool5p18_pool18_part_0037
    gPool5p18_pool18_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0046 : BasePool := (.leaf ⟨((-6237, -2016, -60), (1680,
    -5085, -3780), (1116, -3612, 5355)), 0, 1,
    14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0047 : BasePool := (.leaf ⟨((5661, -3060, -1248), (2220,
    5355, -3060), (2448, 2220, 5661)), 0, 3, 1,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0048 : BasePool := (.node gPool5p18_pool18_part_0046
    gPool5p18_pool18_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0049 : BasePool := (.leaf ⟨((-4893, -4176, -1260), (2880,
    -4515, 3780), (-3276, 2268, 5205)), 0, 4,
    19, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0050 : BasePool := (.leaf ⟨((2755, -5320, -2660), (-1064,
    -3325, 5548), (-5852, -1900, -2261)), 3, 2, 0,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0051 : BasePool := (.node gPool5p18_pool18_part_0049
    gPool5p18_pool18_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0052 : BasePool := (.node gPool5p18_pool18_part_0048
    gPool5p18_pool18_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0053 : BasePool := (.leaf ⟨((3065, 1370, -5630), (1730,
    -6295, -590), (-5530, -1210,
    -3305)), 2, 0, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0054 : BasePool := (.leaf ⟨((-3305, 1730, 5390), (4730,
    -2585, 3730), (3110, 5770, 55)), 4,
    0, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0055 : BasePool := (.node gPool5p18_pool18_part_0053
    gPool5p18_pool18_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0056 : BasePool := (.leaf ⟨((-2493, -1020, -5976),
    (-1476,
    -6165, 1668), (-5880, 1980, 2115)),
    0, 3, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0057 : BasePool := (.leaf ⟨((-5475, 2016, 2988), (3600,
    2787, 4716), (180, 5580, -3435)), 0, 5, 16,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0058 : BasePool := (.node gPool5p18_pool18_part_0056
    gPool5p18_pool18_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0059 : BasePool := (.node gPool5p18_pool18_part_0055
    gPool5p18_pool18_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0060 : BasePool := (.node gPool5p18_pool18_part_0052
    gPool5p18_pool18_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0061 : BasePool := (.node gPool5p18_pool18_part_0045
    gPool5p18_pool18_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0062 : BasePool := (.node gPool5p18_pool18_part_0030
    gPool5p18_pool18_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0063 : BasePool := (.leaf ⟨((-3815, -4670, 2570), (-4802,
    1639,
    -4150), (2314, -4298, -4375)), 2, 1, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0064 : BasePool := (.leaf ⟨((-3031, 5342, 2290), (5810,
    2855, 1030),
    (-158, 2506, -6055)), 2, 1, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0065 : BasePool := (.node gPool5p18_pool18_part_0063
    gPool5p18_pool18_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0066 : BasePool := (.leaf ⟨((-2935, 422, -5846), (4570,
    -3929,
    -2578), (-3670, -5230, 1465)), 2, 6, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0067 : BasePool := (.leaf ⟨((1177, 6314, -1310), (2486,
    -1673,
    -5830), (-5950, 550, -2695)), 3, 4, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0068 : BasePool := (.node gPool5p18_pool18_part_0066
    gPool5p18_pool18_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0069 : BasePool := (.node gPool5p18_pool18_part_0065
    gPool5p18_pool18_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0070 : BasePool := (.leaf ⟨((4391, -4838, 530),
    (-4090, -4055, -3130), (2638, 1766, -5735)), 3, 4, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0071 : BasePool := (.leaf ⟨((2855, 910, -5830), (-638,
    -6391, -1310), (-5866, 1138, -2695)), 3, 4, 19, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0072 : BasePool := (.node gPool5p18_pool18_part_0070
    gPool5p18_pool18_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0073 : BasePool := (.leaf ⟨((-905, -6490, -170),
    (-1030, 313, -6466), (6410, -866, -1063)), 3, 5, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0074 : BasePool := (.leaf ⟨((-6089, 1910, -1498),
    (-2198, -6055, 1214), (-1030, 1630, 6265)), 4, 3, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0075 : BasePool := (.node gPool5p18_pool18_part_0073
    gPool5p18_pool18_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0076 : BasePool := (.node gPool5p18_pool18_part_0072
    gPool5p18_pool18_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0077 : BasePool := (.node gPool5p18_pool18_part_0069
    gPool5p18_pool18_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0078 : BasePool := (.leaf ⟨((-1955, 1840, -5980), (6256,
    667, -1840), (92, -6256, -1955)), 2, 4, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0079 : BasePool := (.leaf ⟨((1125,
    4320, -4800), (4320, -4125, -2700), (-4800, -2700, -3555)), 0, 0, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0080 : BasePool := (.node gPool5p18_pool18_part_0078
    gPool5p18_pool18_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0081 : BasePool := (.leaf ⟨((5605, 3040, 1520), (-3040,
    5795, -380), (-1520, -380, 6365)), 2, 0, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0082 : BasePool := (.leaf ⟨((1895,
    -2890, -5570), (5090, -2695, 3130), (-3670, -5230, 1465)), 2, 0, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0083 : BasePool := (.node gPool5p18_pool18_part_0081
    gPool5p18_pool18_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0084 : BasePool := (.node gPool5p18_pool18_part_0080
    gPool5p18_pool18_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0085 : BasePool := (.leaf ⟨((4123, -4864, 1520), (4864,
    3173, -3040), (1520, 3040, 5605)), 4, 4, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0086 : BasePool := (.leaf ⟨((-3555, 720, -5460), (1248,
    6435, 36), (5364, -1020, -3627)), 0, 3, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0087 : BasePool := (.node gPool5p18_pool18_part_0085
    gPool5p18_pool18_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0088 : BasePool := (.leaf ⟨((-425, -6250, -1930), (1570,
    -1975, 6050), (-6350, -70, 1625)), 4, 0, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0089 : BasePool := (.leaf ⟨((4515, -3780, -2880), (-4644,
    -2667, -3780), (1008, 4644, -4515)), 0, 1, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0090 : BasePool := (.node gPool5p18_pool18_part_0088
    gPool5p18_pool18_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0091 : BasePool := (.node gPool5p18_pool18_part_0087
    gPool5p18_pool18_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0092 : BasePool := (.node gPool5p18_pool18_part_0084
    gPool5p18_pool18_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0093 : BasePool := (.node gPool5p18_pool18_part_0077
    gPool5p18_pool18_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0094 : BasePool := (.leaf ⟨((-3435, 1980, 5220), (4572,
    4515, 1296), (-3204, 4320, -3747)),
    0, 2, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0095 : BasePool := (.leaf ⟨((1437, -4320, 4716), (-5616,
    -3165, -1188), (3060, -3780, -4395)), 0, 2,
    1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0096 : BasePool := (.node gPool5p18_pool18_part_0094
    gPool5p18_pool18_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0097 : BasePool := (.leaf ⟨((-6501, -720, -432), (-720,
    3045, 5760), (-432, 5760, -3099)), 0, 3,
    16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0098 : BasePool := (.leaf ⟨((3261, 2952, -4860), (-4248,
    4989, 180), (3780, 3060, 4395)), 0, 4, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0099 : BasePool := (.node gPool5p18_pool18_part_0097
    gPool5p18_pool18_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0100 : BasePool := (.node gPool5p18_pool18_part_0096
    gPool5p18_pool18_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0101 : BasePool := (.leaf ⟨((-4249, 4682, 1730), (-3370,
    -1015, -5530), (-3682, -4474, 3065)), 1,
    4, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0102 : BasePool := (.leaf ⟨((-2441, -638, 6050), (-3410,
    -5255, -1930), (5038, -3866, 1625)), 2, 1,
    12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0103 : BasePool := (.node gPool5p18_pool18_part_0101
    gPool5p18_pool18_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0104 : BasePool := (.leaf ⟨((4345, 2830, 4010), (-3886,
    5255, 502), (-2998, -2710, 5161)), 2, 2,
    11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0105 : BasePool := (.leaf ⟨((-2695, 4010, -4430), (-3878,
    -4871, -2050), (-4546, 1778, 4375)), 2, 4, 4,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0106 : BasePool := (.node gPool5p18_pool18_part_0104
    gPool5p18_pool18_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0107 : BasePool := (.node gPool5p18_pool18_part_0103
    gPool5p18_pool18_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0108 : BasePool := (.node gPool5p18_pool18_part_0100
    gPool5p18_pool18_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0109 : BasePool := (.leaf ⟨((5735, -1454, 2822), (-3170,
    -2935, 4930), (170, -5678,
    -3271)), 3, 6, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0110 : BasePool := (.leaf ⟨((55, 5090, 4130), (-4942,
    -2681,
    3370), (4306, -3142, 3815)),
    4, 1, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0111 : BasePool := (.node gPool5p18_pool18_part_0109
    gPool5p18_pool18_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0112 : BasePool := (.leaf ⟨((-855, 6270, -1710), (3990,
    -855, -5130), (-5130, -1710,
    -3705)), 0, 0, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0113 : BasePool := (.leaf ⟨((855, 2394, -6042), (-3990,
    -4617, -2394), (-5130, 3990,
    855)), 0, 6, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0114 : BasePool := (.node gPool5p18_pool18_part_0112
    gPool5p18_pool18_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0115 : BasePool := (.node gPool5p18_pool18_part_0111
    gPool5p18_pool18_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0116 : BasePool := (.leaf ⟨((315, -4320, 4920), (2880,
    4515,
    3780), (-5880,
    1980, 2115)), 0, 0, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0117 : BasePool := (.leaf ⟨((-3591, -5130, 1938), (-3990,
    855, -5130), (3762, -3990,
    -3591)), 0, 3, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0118 : BasePool := (.node gPool5p18_pool18_part_0116
    gPool5p18_pool18_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0119 : BasePool := (.leaf ⟨((5705, -2390, -2170), (-2510,
    -6055, 70), (-2030, 770,
    -6185)), 3, 0, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0120 : BasePool := (.leaf ⟨((185, 4270, -4970), (-6230,
    1655, 1190), (2030, 4690, 4105)),
    4, 0, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0121 : BasePool := (.node gPool5p18_pool18_part_0119
    gPool5p18_pool18_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0122 : BasePool := (.node gPool5p18_pool18_part_0118
    gPool5p18_pool18_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0123 : BasePool := (.node gPool5p18_pool18_part_0115
    gPool5p18_pool18_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0124 : BasePool := (.node gPool5p18_pool18_part_0108
    gPool5p18_pool18_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0125 : BasePool := (.node gPool5p18_pool18_part_0093
    gPool5p18_pool18_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0126 : BasePool := (.node gPool5p18_pool18_part_0062
    gPool5p18_pool18_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0127 : BasePool := (.leaf ⟨((-1955, 5060, -3680),
    (-2116, -4163, -4600), (-5888, -184, 2875)), 3, 1, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0128 : BasePool := (.leaf ⟨((2665, -5882, -1126),
    (-1370, 601, -6382), (5830, 2830, -985)), 2, 5, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0129 : BasePool := (.node gPool5p18_pool18_part_0127
    gPool5p18_pool18_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0130 : BasePool := (.leaf ⟨((3655, 5110, -1870),
    (2170, 697, 6146), (4990, -4046, -1303)), 2, 5, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0131 : BasePool := (.leaf ⟨((4105, 3934, -3262), (-2030,
    5095, 3590), (4690, -1238, 4409)), 2, 6, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0132 : BasePool := (.node gPool5p18_pool18_part_0130
    gPool5p18_pool18_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0133 : BasePool := (.node gPool5p18_pool18_part_0129
    gPool5p18_pool18_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0134 : BasePool := (.leaf ⟨((-5255, -1570, 3590),
    (3394, -4825, 2858), (1958, 4150, 4681)), 4, 3, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0135 : BasePool := (.leaf ⟨((1045, -4180, -4940), (-380,
    -5035, 4180), (-6460, -380, -1045)), 3, 0, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0136 : BasePool := (.node gPool5p18_pool18_part_0134
    gPool5p18_pool18_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0137 : BasePool := (.leaf ⟨((-2645, -3956, -4508),
    (-5060, 4117, -644), (3220, 3220, -4715)), 1, 5, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0138 : BasePool := (.leaf ⟨((2645, -5060, 3220), (3956,
    4117, 3220), (-4508, 644, 4715)), 4, 4, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0139 : BasePool := (.node gPool5p18_pool18_part_0137
    gPool5p18_pool18_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0140 : BasePool := (.node gPool5p18_pool18_part_0136
    gPool5p18_pool18_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0141 : BasePool := (.node gPool5p18_pool18_part_0133
    gPool5p18_pool18_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0142 : BasePool := (.leaf ⟨((5475, -3600,
    180), (3600, 5445, -600), (180, 600, 6525)), 0, 0, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0143 : BasePool := (.leaf ⟨((-3325, -5548, -1064),
    (1900, -2261, 5852), (-5320, 2660, 2755)), 2, 5, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0144 : BasePool := (.node gPool5p18_pool18_part_0142
    gPool5p18_pool18_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0145 : BasePool := (.leaf ⟨((475, 1976, -6232),
    (-5320, -3515, -1520), (-3800, 5168, 1349)), 4, 5, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0146 : BasePool := (.leaf ⟨((253, -1196, 6440), (3220,
    5635, 920), (-5704, 3128, 805)), 2, 1, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0147 : BasePool := (.node gPool5p18_pool18_part_0145
    gPool5p18_pool18_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0148 : BasePool := (.node gPool5p18_pool18_part_0144
    gPool5p18_pool18_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0149 : BasePool := (.leaf ⟨((-1045, -380, 6460),
    (-6460, -323, -1064), (380, -6536, -323)), 4, 5, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0150 : BasePool := (.leaf ⟨((195, -2340, -6120), (5220,
    -3645, 1560), (-3960, -4920, 1755)), 0, 0, 20, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0151 : BasePool := (.node gPool5p18_pool18_part_0149
    gPool5p18_pool18_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0152 : BasePool := (.leaf ⟨((2603, -6004, 380),
    (5396, 2147, -3040), (2660, 1520, 5795)), 1, 4, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0153 : BasePool := (.leaf ⟨((-1349, -3800, 5168), (-6232,
    -475, -1976), (1520, -5320, -3515)), 2, 2, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0154 : BasePool := (.node gPool5p18_pool18_part_0152
    gPool5p18_pool18_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0155 : BasePool := (.node gPool5p18_pool18_part_0151
    gPool5p18_pool18_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0156 : BasePool := (.node gPool5p18_pool18_part_0148
    gPool5p18_pool18_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0157 : BasePool := (.node gPool5p18_pool18_part_0141
    gPool5p18_pool18_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0158 : BasePool := (.leaf ⟨((-6365, 1520, 380), (-608,
    -931,
    -6460), (-1444, -6308, 1045)), 4, 4, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0159 : BasePool := (.leaf ⟨((931,
    -1520, 6308), (608, 6365, 1444), (-6460, 380, 1045)), 2, 2, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0160 : BasePool := (.node gPool5p18_pool18_part_0158
    gPool5p18_pool18_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0161 : BasePool := (.leaf ⟨((-2695,
    -4010, -4430), (-1310, -4345, 4730), (-5830, 2830, 985)), 4, 0, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0162 : BasePool := (.leaf ⟨((-2205, 3276,
    5232), (5460, -1557, 3276), (2880, 5460, -2205)), 0, 6, 19, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0163 : BasePool := (.node gPool5p18_pool18_part_0161
    gPool5p18_pool18_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0164 : BasePool := (.node gPool5p18_pool18_part_0160
    gPool5p18_pool18_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0165 : BasePool := (.leaf ⟨((1045, -380, 6460), (1444,
    -6365, -608), (6308, 1520, -931)), 1, 2, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0166 : BasePool := (.leaf ⟨((-1045,
    1444, -6308), (380, -6365, -1520), (-6460, -608, 931)), 4, 5, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0167 : BasePool := (.node gPool5p18_pool18_part_0165
    gPool5p18_pool18_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0168 : BasePool := (.leaf ⟨((6295,
    -1210, 1370), (590, -3305, -5630), (1730, 5530, -3065)), 4, 0, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0169 : BasePool := (.leaf ⟨((4779, -3828,
    -2340), (-972, -4221, 4920), (-4380, -3240, -3645)), 0, 1, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0170 : BasePool := (.node gPool5p18_pool18_part_0168
    gPool5p18_pool18_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0171 : BasePool := (.node gPool5p18_pool18_part_0167
    gPool5p18_pool18_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0172 : BasePool := (.node gPool5p18_pool18_part_0164
    gPool5p18_pool18_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0173 : BasePool := (.leaf ⟨((-2883, 4356, -3960), (1980,
    -3435, -5220), (-5544, -3492, 195)), 0, 1, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0174 : BasePool := (.leaf ⟨((-2781, 3492, -4800), (-5892,
    -981, 2700), (720, 5460, 3555)), 0, 1, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0175 : BasePool := (.node gPool5p18_pool18_part_0173
    gPool5p18_pool18_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0176 : BasePool := (.leaf ⟨((477, -4164, 5040), (5220,
    3285,
    2220), (-3936, 3852, 3555)), 0, 1, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0177 : BasePool := (.leaf ⟨((27, -4464, 4800), (-1680,
    4635,
    4320), (-6336, -1248, -1125)), 0, 1, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0178 : BasePool := (.node gPool5p18_pool18_part_0176
    gPool5p18_pool18_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0179 : BasePool := (.node gPool5p18_pool18_part_0175
    gPool5p18_pool18_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0180 : BasePool := (.leaf ⟨((-315, -2880, 5880), (-6528,
    -315, -504), (504, -5880, -2853)), 0, 2, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0181 : BasePool := (.leaf ⟨((-5973, 2700, -36), (1836,
    4125,
    4752), (1980, 4320, -4515)), 0, 3, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0182 : BasePool := (.node gPool5p18_pool18_part_0180
    gPool5p18_pool18_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0183 : BasePool := (.leaf ⟨((3645, -4380, -3240), (-2340,
    -4779, 3828), (-4920, -972, -4221)), 0, 5, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0184 : BasePool := (.leaf ⟨((-1155, 5580, 3240), (5580,
    -789, 3348), (3240, 3348, -4611)), 0, 5, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0185 : BasePool := (.node gPool5p18_pool18_part_0183
    gPool5p18_pool18_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0186 : BasePool := (.node gPool5p18_pool18_part_0182
    gPool5p18_pool18_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0187 : BasePool := (.node gPool5p18_pool18_part_0179
    gPool5p18_pool18_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0188 : BasePool := (.node gPool5p18_pool18_part_0172
    gPool5p18_pool18_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0189 : BasePool := (.node gPool5p18_pool18_part_0157
    gPool5p18_pool18_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0190 : BasePool := (.leaf ⟨((-6525, -588, 216), (180,
    405,
    6540), (-600, 6516,
    -387)), 0, 5, 20, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0191 : BasePool := (.leaf ⟨((1175, -3250, 5570), (-4570,
    3575, 3050), (-4550, -4430,
    -1625)), 1, 0, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0192 : BasePool := (.node gPool5p18_pool18_part_0190
    gPool5p18_pool18_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0193 : BasePool := (.leaf ⟨((3095, -5770, 310), (2030,
    1415,
    6070), (-5410, -2770,
    2455)), 2, 0, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0194 : BasePool := (.leaf ⟨((-4293, -4920, 576), (-1224,
    315, -6432), (4800, -4320,
    -1125)), 0, 2, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0195 : BasePool := (.node gPool5p18_pool18_part_0193
    gPool5p18_pool18_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0196 : BasePool := (.node gPool5p18_pool18_part_0192
    gPool5p18_pool18_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0197 : BasePool := (.leaf ⟨((-453, 5760, 3096), (2304,
    3045,
    -5328),
    (-6120, 720, -2235)), 0, 2, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0198 : BasePool := (.leaf ⟨((-1749, 2340, -5868), (-6300,
    -195, 1800), (468,
    6120, 2301)), 0, 3, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0199 : BasePool := (.node gPool5p18_pool18_part_0197
    gPool5p18_pool18_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0200 : BasePool := (.leaf ⟨((-453, 2304, -6120), (5760,
    3045, 720), (3096,
    -5328, -2235)), 0, 4, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0201 : BasePool := (.leaf ⟨((-195, 5220, 3960), (-6300,
    939,
    -1548), (-1800, -3852,
    4989)), 0, 5, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0202 : BasePool := (.node gPool5p18_pool18_part_0200
    gPool5p18_pool18_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0203 : BasePool := (.node gPool5p18_pool18_part_0199
    gPool5p18_pool18_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0204 : BasePool := (.node gPool5p18_pool18_part_0196
    gPool5p18_pool18_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0205 : BasePool := (.leaf ⟨((1755, -3960, -4920), (4920,
    4059,
    -1512), (3960, -3288, 4059)), 0, 6, 20, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0206 : BasePool := (.leaf ⟨((3767, 5306, -790), (4906,
    -3017, 3130),
    (2170, -2390, -5705)), 1, 1, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0207 : BasePool := (.node gPool5p18_pool18_part_0205
    gPool5p18_pool18_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0208 : BasePool := (.leaf ⟨((6025, 2350, -1070), (-2578,
    5321,
    -2830), (-146, 3022, 5815)), 1, 1, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0209 : BasePool := (.leaf ⟨((5993, 1274, 2330), (-2374,
    -7,
    6110),
    (1190, -6430, 455)), 1, 1, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0210 : BasePool := (.node gPool5p18_pool18_part_0208
    gPool5p18_pool18_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0211 : BasePool := (.node gPool5p18_pool18_part_0207
    gPool5p18_pool18_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0212 : BasePool := (.leaf ⟨((5879, 350, -2878), (1778,
    -5575,
    2954), (-2290, -3430, -5095)), 1, 2, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0213 : BasePool := (.leaf ⟨((2233, -5330, 3094), (-6110,
    -2345, 370),
    (806, -3010, -5767)), 1, 2, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0214 : BasePool := (.node gPool5p18_pool18_part_0212
    gPool5p18_pool18_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0215 : BasePool := (.leaf ⟨((6407, -1030, 926), (-1210,
    -6295, 1370),
    (674, -1510, -6343)), 1, 2, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0216 : BasePool := (.leaf ⟨((-4327, 2030, -4486), (610,
    -5705, -3170),
    (-4886, -2510, 3577)), 1, 2, 20, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0217 : BasePool := (.node gPool5p18_pool18_part_0215
    gPool5p18_pool18_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0218 : BasePool := (.node gPool5p18_pool18_part_0214
    gPool5p18_pool18_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0219 : BasePool := (.node gPool5p18_pool18_part_0211
    gPool5p18_pool18_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0220 : BasePool := (.node gPool5p18_pool18_part_0204
    gPool5p18_pool18_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0221 : BasePool := (.leaf ⟨((1433, -5350,
    3506), (-4730, -3305, -3110), (4306, -1850, -4583)), 1, 3, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0222 : BasePool := (.leaf ⟨((-103, 50, 6554),
    (5150, 4055, 50), (-4054, 5150, -103)), 1, 3, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0223 : BasePool := (.node gPool5p18_pool18_part_0221
    gPool5p18_pool18_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0224 : BasePool := (.leaf ⟨((2137, 5734, 2350),
    (-5734, 887, 3050), (2350, -3050, 5305)), 1, 4, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0225 : BasePool := (.leaf ⟨((5705, 2510, 2030), (302,
    3689, -5410), (-3214, 4802, 3095)), 1, 4, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0226 : BasePool := (.node gPool5p18_pool18_part_0224
    gPool5p18_pool18_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0227 : BasePool := (.node gPool5p18_pool18_part_0223
    gPool5p18_pool18_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0228 : BasePool := (.leaf ⟨((-4535, -4670,
    -770), (-3682, 4151, -3490), (2974, -1982, -5495)), 1, 4, 20, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0229 : BasePool := (.leaf ⟨((425, -2554,
    -6022), (1930, 5815, -2330), (6250, -1622, 1129)), 1, 5, 20, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0230 : BasePool := (.node gPool5p18_pool18_part_0228
    gPool5p18_pool18_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0231 : BasePool := (.leaf ⟨((-2455,
    -5878, -1546), (-1910, 2329, -5822), (5770, -1730, -2585)), 1, 6, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0232 : BasePool := (.leaf ⟨((-2105,
    -3242, -5294), (4090, 3481, -3758), (4670, -4510, 905)), 1, 6, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0233 : BasePool := (.node gPool5p18_pool18_part_0231
    gPool5p18_pool18_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0234 : BasePool := (.node gPool5p18_pool18_part_0230
    gPool5p18_pool18_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0235 : BasePool := (.node gPool5p18_pool18_part_0227
    gPool5p18_pool18_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0236 : BasePool := (.leaf ⟨((-599, -6482, 770), (-5390,
    55,
    -3730), (3682, -974, -5335)), 2, 1, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0237 : BasePool := (.leaf ⟨((-4937, -3866, 1910), (2966,
    -937, 5770), (-3130, 5210, 2455)), 2, 1, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0238 : BasePool := (.node gPool5p18_pool18_part_0236
    gPool5p18_pool18_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0239 : BasePool := (.leaf ⟨((1961, -6190, 898), (-4898,
    -2105, -3814), (3890, 470, -5255)), 2, 2, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0240 : BasePool := (.leaf ⟨((-1111, 4430, 4702), (-2098,
    4265, -4514), (-6110, -2270, 695)), 2, 2, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0241 : BasePool := (.node gPool5p18_pool18_part_0239
    gPool5p18_pool18_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0242 : BasePool := (.node gPool5p18_pool18_part_0238
    gPool5p18_pool18_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0243 : BasePool := (.leaf ⟨((-2329, 1910, -5822), (5878,
    2455, -1546), (1730, -5770, -2585)), 2, 2, 6,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0244 : BasePool := (.leaf ⟨((-5143, -4030, 526), (2770,
    -2855, 5210), (-2974, 4310, 3943)), 2, 2, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0245 : BasePool := (.node gPool5p18_pool18_part_0243
    gPool5p18_pool18_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0246 : BasePool := (.leaf ⟨((4535, 4730, -170), (-3274,
    3305, 4618), (3418, -3110, 4649)), 2, 2, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0247 : BasePool := (.leaf ⟨((-1895, 3670, 5090), (-5654,
    -3305, 278), (2722, -4310, 4121)), 2, 2, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0248 : BasePool := (.node gPool5p18_pool18_part_0246
    gPool5p18_pool18_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0249 : BasePool := (.node gPool5p18_pool18_part_0245
    gPool5p18_pool18_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0250 : BasePool := (.node gPool5p18_pool18_part_0242
    gPool5p18_pool18_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0251 : BasePool := (.node gPool5p18_pool18_part_0235
    gPool5p18_pool18_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0252 : BasePool := (.node gPool5p18_pool18_part_0220
    gPool5p18_pool18_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0253 : BasePool := (.node gPool5p18_pool18_part_0189
    gPool5p18_pool18_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0254 : BasePool := (.node gPool5p18_pool18_part_0126
    gPool5p18_pool18_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0255 : BasePool := (.leaf ⟨((-889, -2710, 5902), (2902,
    -5495,
    -2086), (5810, 2330, 1945)), 2, 3, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0256 : BasePool := (.leaf ⟨((-6487, 590, -734), (-370,
    -6295, -1790),
    (-866, -1730, 6263)), 2, 3, 20, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0257 : BasePool := (.node gPool5p18_pool18_part_0255
    gPool5p18_pool18_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0258 : BasePool := (.leaf ⟨((-5159, 3730, 1562), (-3262,
    -5335,
    1966), (2390, 770, 6055)), 2, 3, 20, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0259 : BasePool := (.leaf ⟨((1895, -5914, 2098), (-1030,
    -2455, -5990),
    (6190, 1402, -1639)), 2, 5, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0260 : BasePool := (.node gPool5p18_pool18_part_0258
    gPool5p18_pool18_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0261 : BasePool := (.node gPool5p18_pool18_part_0257
    gPool5p18_pool18_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0262 : BasePool := (.leaf ⟨((3305, -4618, 3274), (3110,
    4649,
    3418), (-4730, -170, 4535)), 2, 6, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0263 : BasePool := (.leaf ⟨((55, -1370, 6410), (-6550,
    233,
    106),
    (-250, -6406, -1367)), 2, 6, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0264 : BasePool := (.node gPool5p18_pool18_part_0262
    gPool5p18_pool18_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0265 : BasePool := (.leaf ⟨((-2329, 5878, 1730), (1910,
    2455,
    -5770), (-5822, -1546, -2585)), 3, 1, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0266 : BasePool := (.leaf ⟨((2455, -3130, -5210), (-6074,
    -1465,
    -1982), (-218, 5570, -3449)), 3, 2, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0267 : BasePool := (.node gPool5p18_pool18_part_0265
    gPool5p18_pool18_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0268 : BasePool := (.node gPool5p18_pool18_part_0264
    gPool5p18_pool18_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0269 : BasePool := (.node gPool5p18_pool18_part_0261
    gPool5p18_pool18_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0270 : BasePool := (.leaf ⟨((-41, 4538,
    -4730), (5990, -1895, -1870), (-2662, -4334, -4135)), 3, 4, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0271 : BasePool := (.leaf ⟨((5495, 3490, 770),
    (1982, -4151, 4670), (2974, -3682, -4535)), 3, 4, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0272 : BasePool := (.node gPool5p18_pool18_part_0270
    gPool5p18_pool18_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0273 : BasePool := (.leaf ⟨((-5689, 202,
    -3250), (-3130, 1465, 5570), (898, 6386, -1175)), 3, 4, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0274 : BasePool := (.leaf ⟨((-6295, -1790,
    -370), (82, 1049, -6470), (1826, -6218, -985)), 3, 4, 20, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0275 : BasePool := (.node gPool5p18_pool18_part_0273
    gPool5p18_pool18_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0276 : BasePool := (.node gPool5p18_pool18_part_0272
    gPool5p18_pool18_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0277 : BasePool := (.leaf ⟨((-4345,
    -1310, 4730), (4670, -3047, 3446), (1510, 5654, 2953)), 3, 6, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0278 : BasePool := (.leaf ⟨((-5335, 826,
    -3718), (3130, -2695, -5090), (-2170, -5918, 1799)), 3, 6, 20, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0279 : BasePool := (.node gPool5p18_pool18_part_0277
    gPool5p18_pool18_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0280 : BasePool := (.leaf ⟨((-1895,
    5990, -1870), (4538, -41, -4730), (-4334, -2662, -4135)), 4, 1, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0281 : BasePool := (.leaf ⟨((3095, 310,
    5770), (1622, -6329, -530), (5546, 1678, -3065)), 4, 1, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0282 : BasePool := (.node gPool5p18_pool18_part_0280
    gPool5p18_pool18_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0283 : BasePool := (.node gPool5p18_pool18_part_0279
    gPool5p18_pool18_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0284 : BasePool := (.node gPool5p18_pool18_part_0276
    gPool5p18_pool18_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0285 : BasePool := (.node gPool5p18_pool18_part_0269
    gPool5p18_pool18_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0286 : BasePool := (.leaf ⟨((5495, -1190, 3370), (-1478,
    4871, 4130), (-3254, -4222, 3815)), 4, 1, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0287 : BasePool := (.leaf ⟨((-6553, 154, -50), (154,
    5303,
    -3850), (-50, -3850, -5305)), 4, 4, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0288 : BasePool := (.node gPool5p18_pool18_part_0286
    gPool5p18_pool18_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0289 : BasePool := (.leaf ⟨((3929, -422, 5230), (-4570,
    2935, 3670), (-2578, -5846, 1465)), 4, 4, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0290 : BasePool := (.leaf ⟨((5945, -530, 2710), (-2350,
    2407, 5626), (-1450, -6074, 1993)), 4, 5, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0291 : BasePool := (.node gPool5p18_pool18_part_0289
    gPool5p18_pool18_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0292 : BasePool := (.node gPool5p18_pool18_part_0288
    gPool5p18_pool18_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0293 : BasePool := (.leaf ⟨((-6295, 370, -1790), (-590,
    -6487, 734), (-1730, 866, 6263)), 4, 5, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0294 : BasePool := (.leaf ⟨((-4345, 4642, 1594), (-1790,
    -3481, 5258), (4570, 3050, 3575)), 4, 6, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0295 : BasePool := (.node gPool5p18_pool18_part_0293
    gPool5p18_pool18_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0296 : BasePool := (.leaf ⟨((2455, 5762, 1934), (2290,
    -2809, 5462), (5630, -1370, -3065)), 4, 6, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0297 : BasePool := (.leaf ⟨((-2185, -4370, 4370), (-4370,
    -2185, -4370), (4370, -4370, -2185)), 3, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0298 : BasePool := (.node gPool5p18_pool18_part_0296
    gPool5p18_pool18_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0299 : BasePool := (.node gPool5p18_pool18_part_0295
    gPool5p18_pool18_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0300 : BasePool := (.node gPool5p18_pool18_part_0292
    gPool5p18_pool18_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0301 : BasePool := (.leaf ⟨((2185, -4370, 4370), (-874,
    -4807, -4370), (6118, 874, -2185)), 2, 1,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0302 : BasePool := (.leaf ⟨((-1219, -4508, 4600), (92,
    4669,
    4600), (-6440, 920, -805)), 4, 4, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0303 : BasePool := (.node gPool5p18_pool18_part_0301
    gPool5p18_pool18_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0304 : BasePool := (.leaf ⟨((-5465, 3470, -1030), (2330,
    1945, -5810), (-2770, -5210, -2855)), 4, 0, 7,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0305 : BasePool := (.leaf ⟨((-5909, 988, -2660), (380,
    6365,
    1520), (2812, 1216, -5795)), 1, 1, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0306 : BasePool := (.node gPool5p18_pool18_part_0304
    gPool5p18_pool18_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0307 : BasePool := (.node gPool5p18_pool18_part_0303
    gPool5p18_pool18_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0308 : BasePool := (.leaf ⟨((5815, -2330, 1930), (-1070,
    -5495, -3410), (2830, 2710, -5255)), 1, 0,
    20, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0309 : BasePool := (.leaf ⟨((1945, -3470, 5210), (2330,
    5465, 2770), (-5810, 1030, 2855)), 2, 0, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0310 : BasePool := (.node gPool5p18_pool18_part_0308
    gPool5p18_pool18_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0311 : BasePool := (.leaf ⟨((3435, -180, 5580), (-1980,
    -6165, 1020), (5220, -2220, -3285)), 0, 0, 20,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0312 : BasePool := (.leaf ⟨((2645, 2116, -5612), (460,
    -6187, -2116), (-5980, 460, -2645)), 4, 5, 11,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0313 : BasePool := (.node gPool5p18_pool18_part_0311
    gPool5p18_pool18_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0314 : BasePool := (.node gPool5p18_pool18_part_0310
    gPool5p18_pool18_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0315 : BasePool := (.node gPool5p18_pool18_part_0307
    gPool5p18_pool18_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0316 : BasePool := (.node gPool5p18_pool18_part_0300
    gPool5p18_pool18_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0317 : BasePool := (.node gPool5p18_pool18_part_0285
    gPool5p18_pool18_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0318 : BasePool := (.leaf ⟨((2105, -5770, -2290), (-4670,
    -3065,
    3430), (-4090, 530, -5095)), 1, 0, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0319 : BasePool := (.leaf ⟨((-6025, 2150, 1430), (-1070,
    1225, -6350),
    (-2350, -6070, -775)), 1, 0, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0320 : BasePool := (.node gPool5p18_pool18_part_0318
    gPool5p18_pool18_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0321 : BasePool := (.leaf ⟨((4345, 4790, 1070), (610,
    -1945,
    6230),
    (4870, -4030, -1735)), 4, 0, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0322 : BasePool := (.leaf ⟨((3095, 310, 5770), (-5410,
    2455,
    2770), (-2030,
    -6070, 1415)), 4, 0, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0323 : BasePool := (.node gPool5p18_pool18_part_0321
    gPool5p18_pool18_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0324 : BasePool := (.node gPool5p18_pool18_part_0320
    gPool5p18_pool18_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0325 : BasePool := (.leaf ⟨((1437, 4716, 4320), (3060,
    -4395,
    3780), (5616, 1188, -3165)), 0, 1, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0326 : BasePool := (.leaf ⟨((-5691, 1512, -2880), (1512,
    -3909,
    -5040), (-2880, -5040, 3045)), 0, 1, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0327 : BasePool := (.node gPool5p18_pool18_part_0325
    gPool5p18_pool18_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0328 : BasePool := (.leaf ⟨((-1557, -5124, 3780), (-6300,
    675, -1680), (924, -4032, -5085)), 0, 4, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0329 : BasePool := (.leaf ⟨((-5931, 708, 2700), (1692,
    -4131,
    4800), (2220, 5040, 3555)), 0, 4, 19, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0330 : BasePool := (.node gPool5p18_pool18_part_0328
    gPool5p18_pool18_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0331 : BasePool := (.node gPool5p18_pool18_part_0327
    gPool5p18_pool18_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0332 : BasePool := (.node gPool5p18_pool18_part_0324
    gPool5p18_pool18_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0333 : BasePool := (.leaf ⟨((1625, 6050,
    -1930), (5038, -2441, -3410), (-3866, -638, -5255)), 1, 1, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0334 : BasePool := (.leaf ⟨((-2855, -1030,
    5810), (-5830, -503, -2954), (910, -6454, -697)), 4, 5, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0335 : BasePool := (.node gPool5p18_pool18_part_0333
    gPool5p18_pool18_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0336 : BasePool := (.leaf ⟨((-3095,
    4430, 3710), (5410, 743, 3626), (2030, 4774, -4007)), 4, 6, 19, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0337 : BasePool := (.leaf ⟨((5795, 380,
    3040), (380, 6365, -1520), (-3040, 1520, 5605)), 2, 0, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0338 : BasePool := (.node gPool5p18_pool18_part_0336
    gPool5p18_pool18_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0339 : BasePool := (.node gPool5p18_pool18_part_0335
    gPool5p18_pool18_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0340 : BasePool := (.leaf ⟨((855,
    1710, -6270), (-114, 6327, 1710), (6498, -114, 855)), 0, 4, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0341 : BasePool := (.leaf ⟨((-453, 5760,
    -3096), (2304, 3045, 5328), (6120, -720, -2235)), 0, 3, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0342 : BasePool := (.node gPool5p18_pool18_part_0340
    gPool5p18_pool18_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0343 : BasePool := (.leaf ⟨((2645, 3956,
    -4508), (5060, -4117, -644), (-3220, -3220, -4715)), 2, 6, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0344 : BasePool := (.leaf ⟨((4825, 1570, 4150),
    (250, 6025, -2570), (-4430, 2050, 4375)), 1, 0, 20, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0345 : BasePool := (.node gPool5p18_pool18_part_0343
    gPool5p18_pool18_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0346 : BasePool := (.node gPool5p18_pool18_part_0342
    gPool5p18_pool18_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0347 : BasePool := (.node gPool5p18_pool18_part_0339
    gPool5p18_pool18_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0348 : BasePool := (.node gPool5p18_pool18_part_0332
    gPool5p18_pool18_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0349 : BasePool := (.leaf ⟨((-425, -1570, 6350), (6250,
    -1975, -70), (1930, 6050, 1625)), 4, 0, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0350 : BasePool := (.leaf ⟨((-789,
    -5580, 3348), (-5580, -1155, -3240), (3348, -3240, -4611)), 0, 2, 20, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0351 : BasePool := (.node gPool5p18_pool18_part_0349
    gPool5p18_pool18_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0352 : BasePool := (.leaf ⟨((5085, 1680, 3780), (-1680,
    -4635, 4320), (3780, -4320, -3165)), 0, 0, 20, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0353 : BasePool := (.leaf ⟨((5787, -1584, 2640), (-2640,
    -5445, 2520), (1584, -3288, -5445)), 0, 1, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0354 : BasePool := (.node gPool5p18_pool18_part_0352
    gPool5p18_pool18_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0355 : BasePool := (.node gPool5p18_pool18_part_0351
    gPool5p18_pool18_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0356 : BasePool := (.leaf ⟨((-765, 2988, -5784), (-2220,
    5355, 3060), (6120, 2316, 387)), 0, 6, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0357 : BasePool := (.leaf ⟨((-405, -6540, -180), (-1260,
    -99, 6432), (-6420, 432, -1251)), 0, 6, 20, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0358 : BasePool := (.node gPool5p18_pool18_part_0356
    gPool5p18_pool18_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0359 : BasePool := (.leaf ⟨((4535, 4670, 770), (3886,
    -3065,
    -4298), (-2702, 3430, -4889)), 1, 3, 20, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0360 : BasePool := (.leaf ⟨((1175, 4550, -4570), (-742,
    -4519, -4690), (-6406, 1358, -295)), 1, 4, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0361 : BasePool := (.node gPool5p18_pool18_part_0359
    gPool5p18_pool18_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0362 : BasePool := (.node gPool5p18_pool18_part_0358
    gPool5p18_pool18_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0363 : BasePool := (.node gPool5p18_pool18_part_0355
    gPool5p18_pool18_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0364 : BasePool := (.leaf ⟨((2057, -5950, -1826), (-5230,
    -2695, 2890), (-3374, 550, -5593)), 2, 3,
    20, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0365 : BasePool := (.leaf ⟨((1945, -5810, 2330), (350,
    2537,
    6034), (-6250, -1666, 1063)), 2, 6, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0366 : BasePool := (.node gPool5p18_pool18_part_0364
    gPool5p18_pool18_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0367 : BasePool := (.leaf ⟨((-3305, 4310, -3670), (278,
    -4121, -5090), (-5654, -2722, 1895)), 4, 1, 12,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0368 : BasePool := (.leaf ⟨((1703, 1654, -6110), (2854,
    5447, 2270), (5650, -3250, 695)), 4, 1, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0369 : BasePool := (.node gPool5p18_pool18_part_0367
    gPool5p18_pool18_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0370 : BasePool := (.node gPool5p18_pool18_part_0366
    gPool5p18_pool18_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0371 : BasePool := (.leaf ⟨((5305, -3850, 50), (-3850,
    -5303, 154), (-50, -154, -6553)), 4, 6, 11,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0372 : BasePool := (.leaf ⟨((-1045, 380, 6460), (-4180,
    -5035, -380), (4940, -4180, 1045)), 2, 0, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0373 : BasePool := (.node gPool5p18_pool18_part_0371
    gPool5p18_pool18_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0374 : BasePool := (.leaf ⟨((-2115, 1980, -5880), (-3780,
    4515, 2880), (4920, 4320, -315)), 0, 0, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0375 : BasePool := (.leaf ⟨((-5795, -1520, -2660),
    (-3040,
    2147, 5396), (-380, 6004, -2603)), 1, 5, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0376 : BasePool := (.node gPool5p18_pool18_part_0374
    gPool5p18_pool18_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0377 : BasePool := (.node gPool5p18_pool18_part_0373
    gPool5p18_pool18_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0378 : BasePool := (.node gPool5p18_pool18_part_0370
    gPool5p18_pool18_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0379 : BasePool := (.node gPool5p18_pool18_part_0363
    gPool5p18_pool18_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0380 : BasePool := (.node gPool5p18_pool18_part_0348
    gPool5p18_pool18_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0381 : BasePool := (.node gPool5p18_pool18_part_0317
    gPool5p18_pool18_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0382 : BasePool := (.leaf ⟨((1155, -5580, 3240), (-5940,
    -2205, -1680),
    (2520, -2640, -5445)), 0, 0, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0383 : BasePool := (.leaf ⟨((405, -3780, 5340), (1260,
    -5205, -3780),
    (6420, 1260, 405)), 0, 0, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0384 : BasePool := (.node gPool5p18_pool18_part_0382
    gPool5p18_pool18_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0385 : BasePool := (.leaf ⟨((1955, 92, -6256), (5980,
    -1955,
    1840),
    (-1840, -6256, -667)), 1, 6, 19, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0386 : BasePool := (.leaf ⟨((-2855, -4310, 4030), (-910,
    4745, 4430),
    (-5830, 1370, -2665)), 1, 0, 20, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0387 : BasePool := (.node gPool5p18_pool18_part_0385
    gPool5p18_pool18_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0388 : BasePool := (.node gPool5p18_pool18_part_0384
    gPool5p18_pool18_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0389 : BasePool := (.leaf ⟨((5335, -770, -3730), (-1430,
    5545, -3190), (3530, 3410, 4345)), 2, 0, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0390 : BasePool := (.leaf ⟨((-765, -4488, 4716), (6120,
    -2115,
    -1020), (2220, 4284, 4437)), 0, 5, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0391 : BasePool := (.node gPool5p18_pool18_part_0389
    gPool5p18_pool18_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0392 : BasePool := (.leaf ⟨((-185, -4970, 4270), (-3766,
    -3415, -4138), (5362, -2570, -2759)), 1, 2, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0393 : BasePool := (.leaf ⟨((455, 2330, -6110), (-6506,
    -455,
    -658), (-658, 6110, 2281)), 2, 2, 20, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0394 : BasePool := (.node gPool5p18_pool18_part_0392
    gPool5p18_pool18_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0395 : BasePool := (.node gPool5p18_pool18_part_0391
    gPool5p18_pool18_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0396 : BasePool := (.node gPool5p18_pool18_part_0388
    gPool5p18_pool18_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0397 : BasePool := (.leaf ⟨((1895, -3670,
    -5090), (-1030, 5063, -4034), (6190, 1966, 887)), 2, 6, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0398 : BasePool := (.leaf ⟨((-2585, -5822,
    1546), (-1730, 2329, 5878), (-5770, 1910, -2455)), 1, 6, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0399 : BasePool := (.node gPool5p18_pool18_part_0397
    gPool5p18_pool18_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0400 : BasePool := (.leaf ⟨((-3833,
    5306, -350), (2506, 2183, 5650), (4690, 3170, -3305)), 3, 1, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0401 : BasePool := (.leaf ⟨((631, 842, 6470),
    (4870, 4265, -1030), (-4342, 4906, -215)), 4, 4, 19, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0402 : BasePool := (.node gPool5p18_pool18_part_0400
    gPool5p18_pool18_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0403 : BasePool := (.node gPool5p18_pool18_part_0399
    gPool5p18_pool18_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0404 : BasePool := (.leaf ⟨((-6187,
    -460, 2116), (-2116, 2645, -5612), (-460, -5980, -2645)), 2, 3, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0405 : BasePool := (.leaf ⟨((2755, 5320,
    2660), (5320, -893, -3724), (-2660, 3724, -4693)), 2, 5, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0406 : BasePool := (.node gPool5p18_pool18_part_0404
    gPool5p18_pool18_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0407 : BasePool := (.leaf ⟨((3165, 3780,
    4320), (-3780, 5085, -1680), (-4320, -1680, 4635)), 0, 0, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0408 : BasePool := (.leaf ⟨((3515, 1520,
    -5320), (-1520, -5795, -2660), (-5320, 2660, -2755)), 1, 0, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0409 : BasePool := (.node gPool5p18_pool18_part_0407
    gPool5p18_pool18_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0410 : BasePool := (.node gPool5p18_pool18_part_0406
    gPool5p18_pool18_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0411 : BasePool := (.node gPool5p18_pool18_part_0403
    gPool5p18_pool18_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0412 : BasePool := (.node gPool5p18_pool18_part_0396
    gPool5p18_pool18_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0413 : BasePool := (.leaf ⟨((2205, -5580, -2640), (5940,
    1155, 2520), (-1680, -3240, 5445)), 0, 0, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0414 : BasePool := (.leaf ⟨((1045, -6460, -380), (6308,
    931,
    1520), (-1444, -608, 6365)), 3, 4, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0415 : BasePool := (.node gPool5p18_pool18_part_0413
    gPool5p18_pool18_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0416 : BasePool := (.leaf ⟨((-6075, -1680, -1800),
    (-1680,
    -675, 6300), (-1800, 6300, 195)), 0, 0, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0417 : BasePool := (.leaf ⟨((-675, -1680, -6300), (-1680,
    -6075, 1800), (-6300, 1800, 195)), 0, 0, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0418 : BasePool := (.node gPool5p18_pool18_part_0416
    gPool5p18_pool18_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0419 : BasePool := (.node gPool5p18_pool18_part_0415
    gPool5p18_pool18_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0420 : BasePool := (.leaf ⟨((3173, 4864, -3040), (-4864,
    4123, 1520), (3040, 1520, 5605)), 3, 1, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0421 : BasePool := (.leaf ⟨((195, 3960, -5220), (-6120,
    -1755, -1560), (-2340, 4920, 3645)), 0, 0, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0422 : BasePool := (.node gPool5p18_pool18_part_0420
    gPool5p18_pool18_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0423 : BasePool := (.leaf ⟨((-1755, -6120, -1560), (3960,
    195, -5220), (4920, -2340, 3645)), 0, 0, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0424 : BasePool := (.leaf ⟨((-3415, 4970, 2570), (5570,
    3305, 1010), (-530, 2710, -5945)), 1, 0, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0425 : BasePool := (.node gPool5p18_pool18_part_0423
    gPool5p18_pool18_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0426 : BasePool := (.node gPool5p18_pool18_part_0422
    gPool5p18_pool18_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0427 : BasePool := (.node gPool5p18_pool18_part_0419
    gPool5p18_pool18_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0428 : BasePool := (.leaf ⟨((55, -5090, -4130), (-6410,
    -905, 1030), (-1370, 4030, -4985)),
    1, 0, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0429 : BasePool := (.leaf ⟨((-3065, -4670, 3430), (-5770,
    2105, -2290), (530, -4090, -5095)), 1, 0,
    16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0430 : BasePool := (.node gPool5p18_pool18_part_0428
    gPool5p18_pool18_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0431 : BasePool := (.leaf ⟨((1225, 6070, 2150), (6350,
    -775,
    -1430), (-1070, 2350, -6025)), 2,
    0, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0432 : BasePool := (.leaf ⟨((5465, 2330, 2770), (-3470,
    1945, 5210), (1030, -5810, 2855)), 2, 0, 2,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0433 : BasePool := (.node gPool5p18_pool18_part_0431
    gPool5p18_pool18_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0434 : BasePool := (.node gPool5p18_pool18_part_0430
    gPool5p18_pool18_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0435 : BasePool := (.leaf ⟨((4055, -4150, -3050), (-5150,
    -3305, -2350), (-50, 3850,
    -5305)), 2, 0, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0436 : BasePool := (.leaf ⟨((-1155, -6408, 756), (2520,
    -1155, -5940), (5940, -756,
    2667)), 0, 5, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0437 : BasePool := (.node gPool5p18_pool18_part_0435
    gPool5p18_pool18_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0438 : BasePool := (.leaf ⟨((-5815, 1070, -2830), (2330,
    5495, -2710), (1930,
    -3410, -5255)), 1, 0, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0439 : BasePool := (.leaf ⟨((1225, -6350, -1070), (-6070,
    -775, -2350), (2150,
    1430, -6025)), 1, 0, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0440 : BasePool := (.node gPool5p18_pool18_part_0438
    gPool5p18_pool18_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0441 : BasePool := (.node gPool5p18_pool18_part_0437
    gPool5p18_pool18_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0442 : BasePool := (.node gPool5p18_pool18_part_0434
    gPool5p18_pool18_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0443 : BasePool := (.node gPool5p18_pool18_part_0427
    gPool5p18_pool18_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0444 : BasePool := (.node gPool5p18_pool18_part_0412
    gPool5p18_pool18_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0445 : BasePool := (.leaf ⟨((6265, 1870,
    470), (1030, -1895, -6190), (-1630, 5990, -2105)), 2, 0, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0446 : BasePool := (.leaf ⟨((4345, 610, -4870),
    (4790, -1945, 4030), (-1070, -6230, -1735)), 2, 0, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0447 : BasePool := (.node gPool5p18_pool18_part_0445
    gPool5p18_pool18_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0448 : BasePool := (.leaf ⟨((3305, 1730,
    -5390), (-4730, -2585, -3730), (-3110, 5770, -55)), 2, 0, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0449 : BasePool := (.leaf ⟨((-2085, -1080,
    -6120), (-4536, 4677, 720), (4248, 4464, -2235)), 0, 1, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0450 : BasePool := (.node gPool5p18_pool18_part_0448
    gPool5p18_pool18_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0451 : BasePool := (.node gPool5p18_pool18_part_0447
    gPool5p18_pool18_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0452 : BasePool := (.leaf ⟨((-789, 3348, 5580), (3348,
    -4611, 3240), (5580, 3240, -1155)), 0, 1, 19, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0453 : BasePool := (.leaf ⟨((-4515, 1296, -4572), (-4320,
    -3747, 3204), (-1980, 5220, 3435)), 0, 5, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0454 : BasePool := (.node gPool5p18_pool18_part_0452
    gPool5p18_pool18_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0455 : BasePool := (.leaf ⟨((-2085, -4536, 4248), (-1080,
    4677, 4464), (-6120, 720, -2235)), 0, 6, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0456 : BasePool := (.leaf ⟨((3645, 1080, 5340), (-3240,
    5595, 1080), (-4380, -3240, 3645)), 0, 0, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0457 : BasePool := (.node gPool5p18_pool18_part_0455
    gPool5p18_pool18_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0458 : BasePool := (.node gPool5p18_pool18_part_0454
    gPool5p18_pool18_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0459 : BasePool := (.node gPool5p18_pool18_part_0451
    gPool5p18_pool18_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0460 : BasePool := (.leaf ⟨((195, -3960, -5220), (6120,
    -1755, 1560), (-2340, -4920, 3645)), 0, 0,
    5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0461 : BasePool := (.leaf ⟨((-55, -5950, 2750), (6550,
    55,
    250), (-250, 2750, 5945)), 1, 0, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0462 : BasePool := (.node gPool5p18_pool18_part_0460
    gPool5p18_pool18_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0463 : BasePool := (.leaf ⟨((-6025, -2350, -1070), (1430,
    -775, -6350), (2150, -6070, 1225)), 2, 0, 11,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0464 : BasePool := (.leaf ⟨((2935, 3170, 4930), (3670,
    3305,
    -4310), (-4570, 4690, -295)), 3, 0, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0465 : BasePool := (.node gPool5p18_pool18_part_0463
    gPool5p18_pool18_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0466 : BasePool := (.node gPool5p18_pool18_part_0462
    gPool5p18_pool18_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0467 : BasePool := (.leaf ⟨((2455, -4990, -3470), (5210,
    3655, -1570), (3130, -2170, 5335)), 3, 0,
    12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0468 : BasePool := (.leaf ⟨((3429, 4272, -3600), (5328,
    -3771, 600), (-1680, -3240, -5445)), 0, 1, 6,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0469 : BasePool := (.node gPool5p18_pool18_part_0467
    gPool5p18_pool18_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0470 : BasePool := (.leaf ⟨((4611, 3348, 3240), (3348,
    789,
    -5580), (-3240, 5580, -1155)), 0, 1, 16,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0471 : BasePool := (.leaf ⟨((1917, -6120, 1356), (2856,
    2115, 5508), (-5580, -1020, 3285)), 0, 2, 2,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0472 : BasePool := (.node gPool5p18_pool18_part_0470
    gPool5p18_pool18_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0473 : BasePool := (.node gPool5p18_pool18_part_0469
    gPool5p18_pool18_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0474 : BasePool := (.node gPool5p18_pool18_part_0466
    gPool5p18_pool18_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0475 : BasePool := (.node gPool5p18_pool18_part_0459
    gPool5p18_pool18_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0476 : BasePool := (.leaf ⟨((-315, 5880, -2880), (-6408,
    315, 1344), (1344,
    2880, 5733)), 0, 3, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0477 : BasePool := (.leaf ⟨((5157, 3240, 2424), (-3624,
    5445, 432), (-1800, -1680,
    6075)), 0, 3, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0478 : BasePool := (.node gPool5p18_pool18_part_0476
    gPool5p18_pool18_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0479 : BasePool := (.leaf ⟨((5931, 2220, 1692), (-2700,
    3555, 4800), (708, -5040,
    4131)), 0, 3, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0480 : BasePool := (.leaf ⟨((4221, 3240, -3828), (4920,
    -3645, 2340), (-972, -4380,
    -4779)), 0, 3, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0481 : BasePool := (.node gPool5p18_pool18_part_0479
    gPool5p18_pool18_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0482 : BasePool := (.node gPool5p18_pool18_part_0478
    gPool5p18_pool18_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0483 : BasePool := (.leaf ⟨((405, -180, -6540), (588,
    -6525,
    216), (-6516,
    -600, -387)), 0, 3, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0484 : BasePool := (.leaf ⟨((2493, 3240, -5124), (-3624,
    -3645, -4068), (-4860,
    4380, 405)), 0, 3, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0485 : BasePool := (.node gPool5p18_pool18_part_0483
    gPool5p18_pool18_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0486 : BasePool := (.leaf ⟨((-747, -6204, 1980), (1980,
    -2115, -5880), (6204,
    -72, 2115)), 0, 4, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0487 : BasePool := (.leaf ⟨((1755, 3960, -4920), (-2424,
    -4293, -4320), (-5832, 2976,
    315)), 0, 4, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0488 : BasePool := (.node gPool5p18_pool18_part_0486
    gPool5p18_pool18_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0489 : BasePool := (.node gPool5p18_pool18_part_0485
    gPool5p18_pool18_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0490 : BasePool := (.node gPool5p18_pool18_part_0482
    gPool5p18_pool18_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0491 : BasePool := (.leaf ⟨((-3435, -3492, -4356), (5220,
    -195,
    -3960), (1980, -5544, 2883)), 0, 5, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0492 : BasePool := (.leaf ⟨((-315, -6528, 504), (-2880,
    -315, -5880),
    (5880, -504, -2853)), 0, 6, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0493 : BasePool := (.node gPool5p18_pool18_part_0491
    gPool5p18_pool18_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0494 : BasePool := (.leaf ⟨((405, 4068, -5124), (4380,
    3645,
    3240),
    (4860, -3624, -2493)), 0, 6, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0495 : BasePool := (.leaf ⟨((5355, -3780, -60), (-60,
    -189,
    6552), (-3780,
    -5352, -189)), 0, 6, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0496 : BasePool := (.node gPool5p18_pool18_part_0494
    gPool5p18_pool18_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0497 : BasePool := (.node gPool5p18_pool18_part_0493
    gPool5p18_pool18_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0498 : BasePool := (.leaf ⟨((-405, -3780, 5340), (-4380,
    4131,
    2592), (-4860, -3408, -2781)), 0, 6, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0499 : BasePool := (.leaf ⟨((-765, -6228, -1896), (6420,
    -405,
    -1260), (1080, -2004, 6147)), 0, 6, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0500 : BasePool := (.node gPool5p18_pool18_part_0498
    gPool5p18_pool18_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0501 : BasePool := (.leaf ⟨((-1155, 6264, 1548), (3240,
    1923,
    -5364), (-5580, -180, -3435)), 0, 6, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0502 : BasePool := (.leaf ⟨((-5593, -574, -3370), (3326,
    -2407,
    -5110), (-790, -6070, 2345)), 1, 1, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0503 : BasePool := (.node gPool5p18_pool18_part_0501
    gPool5p18_pool18_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0504 : BasePool := (.node gPool5p18_pool18_part_0500
    gPool5p18_pool18_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0505 : BasePool := (.node gPool5p18_pool18_part_0497
    gPool5p18_pool18_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0506 : BasePool := (.node gPool5p18_pool18_part_0490
    gPool5p18_pool18_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0507 : BasePool := (.node gPool5p18_pool18_part_0475
    gPool5p18_pool18_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0508 : BasePool := (.node gPool5p18_pool18_part_0444
    gPool5p18_pool18_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0509 : BasePool := (.node gPool5p18_pool18_part_0381
    gPool5p18_pool18_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p18_pool18_part_0510 : BasePool := (.node gPool5p18_pool18_part_0254
    gPool5p18_pool18_part_0509)

/-- Generated certificate root. -/
noncomputable def pool18 : BasePool := gPool5p18_pool18_part_0510

theorem pool18_ok : poolValid 19 23 dirs19 dirs23 pool18 = true := by
  decide +kernel

end Sun273568.Quad.Geo5
