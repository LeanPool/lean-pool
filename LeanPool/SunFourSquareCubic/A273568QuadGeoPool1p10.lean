/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable1

/-! # Quad Geo Pool1p10 -/

@[expose] public section

namespace Sun273568.Quad.Geo1
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool10` for the quad geo pool1p10 case. -/
noncomputable abbrev gPool1p10_pool10_part_0000 : BasePool := (.leaf ⟨((-3475, -2720, 2000), (-800,
    -2125, -4280), (3280, -3400, 1075)), 3, 0, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0001 : BasePool := (.leaf ⟨((4195, -2020, -1340), (-2180,
    -4315, -320), (-1060, 880, -4645)), 3, 0, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0002 : BasePool := (.node gPool1p10_pool10_part_0000
    gPool1p10_pool10_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0003 : BasePool := (.leaf ⟨((-1565, -220, -4580),
    (-1220, -4645, 640), (-4420, 1360, 1445)), 3, 0, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0004 : BasePool := (.leaf ⟨((3995, -1580, 2240), (2380,
    35, -4220), (1360, 4580, 805)), 3, 0, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0005 : BasePool := (.node gPool1p10_pool10_part_0003
    gPool1p10_pool10_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0006 : BasePool := (.node gPool1p10_pool10_part_0002
    gPool1p10_pool10_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0007 : BasePool := (.leaf ⟨((-4165, 1780, -1720),
    (-2380, -1955, 3740), (680, 4060, 2555)), 3, 0, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0008 : BasePool := (.leaf ⟨((4833, -306, 150), (150,
    3825, 2970), (-306, -2958, 3825)), 0, 1, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0009 : BasePool := (.node gPool1p10_pool10_part_0007
    gPool1p10_pool10_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0010 : BasePool := (.leaf ⟨((-4113, -234, 2550), (-690,
    -4545, -1530), (2466, -1662, 3825)), 0, 1, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0011 : BasePool := (.leaf ⟨((4305, 1890, -1170), (2214,
    -3873,
    1890), (-198, -2214, -4305)), 0, 1, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0012 : BasePool := (.node gPool1p10_pool10_part_0010
    gPool1p10_pool10_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0013 : BasePool := (.node gPool1p10_pool10_part_0009
    gPool1p10_pool10_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0014 : BasePool := (.node gPool1p10_pool10_part_0006
    gPool1p10_pool10_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0015 : BasePool := (.leaf ⟨((3873, 2214,
    -1890), (1890, -4305, -1170), (-2214, 198, -4305)), 0, 1, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0016 : BasePool := (.leaf ⟨((2385, 630, 4170),
    (2226, -4257, -630), (3582, 2226, -2385)), 0, 1, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0017 : BasePool := (.node gPool1p10_pool10_part_0015
    gPool1p10_pool10_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0018 : BasePool := (.leaf ⟨((4545, 1530, -690),
    (1662, -3825, 2466), (234, -2550, -4113)), 0, 2, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0019 : BasePool := (.leaf ⟨((1041, 1890, 4338), (-810,
    -4305, 2070), (4662, -1170, -609)), 0, 2, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0020 : BasePool := (.node gPool1p10_pool10_part_0018
    gPool1p10_pool10_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0021 : BasePool := (.node gPool1p10_pool10_part_0017
    gPool1p10_pool10_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0022 : BasePool := (.leaf ⟨((-3519, -2550,
    -2142), (3330, -2655, -2310), (42, -3150, 3681)), 0, 2, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0023 : BasePool := (.leaf ⟨((1713, 4050, 2034),
    (-4266, 2175, -738), (-1530, -1530, 4335)), 0, 2, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0024 : BasePool := (.node gPool1p10_pool10_part_0022
    gPool1p10_pool10_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0025 : BasePool := (.leaf ⟨((-255, 4770, 810),
    (3978, -255, 2754), (2754, 810, -3903)), 0, 2, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0026 : BasePool := (.leaf ⟨((-3825, 2970, 150), (2958,
    3825, -306), (-306, -150, -4833)), 0, 2, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0027 : BasePool := (.node gPool1p10_pool10_part_0025
    gPool1p10_pool10_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0028 : BasePool := (.node gPool1p10_pool10_part_0024
    gPool1p10_pool10_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0029 : BasePool := (.node gPool1p10_pool10_part_0021
    gPool1p10_pool10_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0030 : BasePool := (.node gPool1p10_pool10_part_0014
    gPool1p10_pool10_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0031 : BasePool := (.leaf ⟨((-2511, 3510, -2202), (3630,
    3105, 810), (1998, -1230, -4239)), 0, 3, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0032 : BasePool := (.leaf ⟨((-3519, -2550, 2142), (3330,
    -2655, 2310), (-42, 3150, 3681)), 0, 3, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0033 : BasePool := (.node gPool1p10_pool10_part_0031
    gPool1p10_pool10_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0034 : BasePool := (.leaf ⟨((1041, -810, 4662), (1890,
    -4305, -1170), (4338, 2070, -609)), 0, 3, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0035 : BasePool := (.leaf ⟨((4113,
    -690, 2466), (234, -4545, -1662), (2550, 1530, -3825)), 0, 3, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0036 : BasePool := (.node gPool1p10_pool10_part_0034
    gPool1p10_pool10_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0037 : BasePool := (.node gPool1p10_pool10_part_0033
    gPool1p10_pool10_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0038 : BasePool := (.leaf ⟨((-3087, 2310, -2934), (1566,
    -2655, -3738), (-3390, -3330, 945)), 0, 3, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0039 : BasePool := (.leaf ⟨((-3519, -3090, 1242), (1530,
    -3105, -3390), (2958, -2070, 3231)), 0, 3, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0040 : BasePool := (.node gPool1p10_pool10_part_0038
    gPool1p10_pool10_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0041 : BasePool := (.leaf ⟨((3231, -2958, 2070), (1242,
    3519, 3090), (-3390, -1530, 3105)), 0, 4, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0042 : BasePool := (.leaf ⟨((-3375, -3150, -1470),
    (-3066,
    3663, -810), (1638, 366, -4545)), 0, 4, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0043 : BasePool := (.node gPool1p10_pool10_part_0041
    gPool1p10_pool10_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0044 : BasePool := (.node gPool1p10_pool10_part_0040
    gPool1p10_pool10_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0045 : BasePool := (.node gPool1p10_pool10_part_0037
    gPool1p10_pool10_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0046 : BasePool := (.leaf ⟨((3105, 3510, 1230), (1794,
    -2817, 3510), (3258, -1794, -3105)), 0, 4,
    10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0047 : BasePool := (.leaf ⟨((4545, -810, -1470), (366,
    -3663, 3150), (-1638, -3066, -3375)), 0, 4, 11,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0048 : BasePool := (.node gPool1p10_pool10_part_0046
    gPool1p10_pool10_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0049 : BasePool := (.leaf ⟨((-3681, -42, 3150), (2142,
    3519,
    2550), (-2310, 3330, -2655)), 0, 4, 14,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0050 : BasePool := (.leaf ⟨((3519, 2958, 1530), (-1242,
    3231, -3390), (-3090, 2070, 3105)), 0, 4, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0051 : BasePool := (.node gPool1p10_pool10_part_0049
    gPool1p10_pool10_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0052 : BasePool := (.node gPool1p10_pool10_part_0048
    gPool1p10_pool10_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0053 : BasePool := (.leaf ⟨((3441, -738, 3330), (-1962,
    3441, 2790), (-2790, -3330, 2145)), 0, 4,
    14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0054 : BasePool := (.leaf ⟨((3633, 1206, 2970), (-3150,
    2175, 2970), (-594, -4158, 2415)), 0, 4, 15,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0055 : BasePool := (.node gPool1p10_pool10_part_0053
    gPool1p10_pool10_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0056 : BasePool := (.leaf ⟨((-4095, -450, -2550), (-1770,
    3969, 2142), (1890, 2742, -3519)), 0, 5,
    1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0057 : BasePool := (.leaf ⟨((-4095, -2550, 450), (-1890,
    3519, 2742), (-1770, 2142, -3969)), 0, 5, 3,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0058 : BasePool := (.node gPool1p10_pool10_part_0056
    gPool1p10_pool10_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0059 : BasePool := (.node gPool1p10_pool10_part_0055
    gPool1p10_pool10_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0060 : BasePool := (.node gPool1p10_pool10_part_0052
    gPool1p10_pool10_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0061 : BasePool := (.node gPool1p10_pool10_part_0045
    gPool1p10_pool10_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0062 : BasePool := (.node gPool1p10_pool10_part_0030
    gPool1p10_pool10_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0063 : BasePool := (.leaf ⟨((945, -630, 4710), (-1230,
    -4671, -378),
    (4590, -1122, -1071)), 0, 5, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0064 : BasePool := (.leaf ⟨((-2655, -2310, -3330), (3150,
    -3681, 42),
    (-2550, -2142, 3519)), 0, 5, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0065 : BasePool := (.node gPool1p10_pool10_part_0063
    gPool1p10_pool10_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0066 : BasePool := (.leaf ⟨((2385, 2226, -3582), (-630,
    4257, 2226),
    (4170, -630, 2385)), 0, 5, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0067 : BasePool := (.leaf ⟨((255, 1530, 4590), (-3330,
    -3279, 1278), (3510,
    -3222, 879)), 0, 5, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0068 : BasePool := (.node gPool1p10_pool10_part_0066
    gPool1p10_pool10_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0069 : BasePool := (.node gPool1p10_pool10_part_0065
    gPool1p10_pool10_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0070 : BasePool := (.leaf ⟨((4335, -2142, -306), (2070,
    4305, -810),
    (630, 594, 4767)), 0, 5, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0071 : BasePool := (.leaf ⟨((3825, 1122, -2754), (-1530,
    -3105, -3390), (-2550,
    3546, -2097)), 0, 5, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0072 : BasePool := (.node gPool1p10_pool10_part_0070
    gPool1p10_pool10_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0073 : BasePool := (.leaf ⟨((-495, 4230, 2310), (-1470,
    2079, -4122),
    (-4590, -1122, 1071)), 0, 6, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0074 : BasePool := (.leaf ⟨((-495, -2790, -3930), (-690,
    3951, -2718),
    (4770, 282, -801)), 0, 6, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0075 : BasePool := (.node gPool1p10_pool10_part_0073
    gPool1p10_pool10_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0076 : BasePool := (.node gPool1p10_pool10_part_0072
    gPool1p10_pool10_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0077 : BasePool := (.node gPool1p10_pool10_part_0069
    gPool1p10_pool10_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0078 : BasePool := (.leaf ⟨((-4095, -1890, 1770),
    (-2550, 3519, -2142), (-450, -2742, -3969)), 0, 6, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0079 : BasePool := (.leaf ⟨((-4335, -1746, 1278),
    (-1530, 4497, 954), (-1530, 450, -4575)), 0, 6, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0080 : BasePool := (.node gPool1p10_pool10_part_0078
    gPool1p10_pool10_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0081 : BasePool := (.leaf ⟨((-1955, -2380,
    -3740), (1780, -4165, 1720), (-4060, -680, 2555)), 3, 0, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0082 : BasePool := (.leaf ⟨((3105, 3390, -1530),
    (3546, -2097, 2550), (1122, -2754, -3825)), 0, 1, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0083 : BasePool := (.node gPool1p10_pool10_part_0081
    gPool1p10_pool10_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0084 : BasePool := (.node gPool1p10_pool10_part_0080
    gPool1p10_pool10_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0085 : BasePool := (.leaf ⟨((-3231,
    -2958, -2070), (-1242, 3519, -3090), (3390, -1530, -3105)), 0, 1, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0086 : BasePool := (.leaf ⟨((-2655,
    2310, -3330), (-1566, 3087, 3390), (3738, 2934, -945)), 0, 1, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0087 : BasePool := (.node gPool1p10_pool10_part_0085
    gPool1p10_pool10_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0088 : BasePool := (.leaf ⟨((2529,
    -1278, 3930), (-822, -4671, -990), (4050, -150, -2655)), 0, 1, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0089 : BasePool := (.leaf ⟨((2145, -990,
    4230), (-234, -4737, -990), (4338, 234, -2145)), 0, 1, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0090 : BasePool := (.node gPool1p10_pool10_part_0088
    gPool1p10_pool10_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0091 : BasePool := (.node gPool1p10_pool10_part_0087
    gPool1p10_pool10_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0092 : BasePool := (.node gPool1p10_pool10_part_0084
    gPool1p10_pool10_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0093 : BasePool := (.node gPool1p10_pool10_part_0077
    gPool1p10_pool10_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0094 : BasePool := (.leaf ⟨((-2385, -1530, -3930), (2958,
    -3825, -306), (-3006, -2550, 2817)), 0, 2, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0095 : BasePool := (.leaf ⟨((4671, 630, -1122), (-1230,
    945,
    -4590), (-378, 4710, 1071)), 0, 2, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0096 : BasePool := (.node gPool1p10_pool10_part_0094
    gPool1p10_pool10_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0097 : BasePool := (.leaf ⟨((63, 4710, 1134), (-2466,
    -945,
    4062), (4170, -630, 2385)), 0, 2, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0098 : BasePool := (.leaf ⟨((4305, -2070, -810), (2142,
    4335, 306), (594, -630, 4767)), 0, 2, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0099 : BasePool := (.node gPool1p10_pool10_part_0097
    gPool1p10_pool10_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0100 : BasePool := (.node gPool1p10_pool10_part_0096
    gPool1p10_pool10_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0101 : BasePool := (.leaf ⟨((-1983, -4410, -306), (3906,
    -1905, 2142), (-2070, 630, 4335)), 0, 3, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0102 : BasePool := (.leaf ⟨((1473, 4590, 486), (2214,
    -255,
    -4302), (-4050, 1530, -2175)), 0, 3, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0103 : BasePool := (.node gPool1p10_pool10_part_0101
    gPool1p10_pool10_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0104 : BasePool := (.leaf ⟨((-1935, 1530, -4170), (1902,
    -3825, -2286), (-4014, -2550, 927)), 0, 3, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0105 : BasePool := (.leaf ⟨((-2847, 2790, -2754), (1746,
    -2145, -3978), (-3510, -3330, 255)), 0, 3, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0106 : BasePool := (.node gPool1p10_pool10_part_0104
    gPool1p10_pool10_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0107 : BasePool := (.node gPool1p10_pool10_part_0103
    gPool1p10_pool10_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0108 : BasePool := (.node gPool1p10_pool10_part_0100
    gPool1p10_pool10_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0109 : BasePool := (.leaf ⟨((-3663, -810, -3066), (366,
    4545, -1638), (3150, -1470, -3375)), 0, 3,
    6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0110 : BasePool := (.leaf ⟨((2145, 4230, 990), (4338,
    -2145,
    -234), (234, 990, -4737)), 0, 3, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0111 : BasePool := (.node gPool1p10_pool10_part_0109
    gPool1p10_pool10_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0112 : BasePool := (.leaf ⟨((-4335, 1530, 1530), (-2034,
    -1713, -4050), (-738, -4266, 2175)), 0, 4, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0113 : BasePool := (.leaf ⟨((4257, -2226, -630), (-630,
    -2385, 4170), (-2226, -3582, -2385)), 0, 4, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0114 : BasePool := (.node gPool1p10_pool10_part_0112
    gPool1p10_pool10_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0115 : BasePool := (.node gPool1p10_pool10_part_0111
    gPool1p10_pool10_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0116 : BasePool := (.leaf ⟨((-2655, 990, -3930), (-3846,
    -2097, 2070), (-1278, 4254, 1935)), 0, 4,
    9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0117 : BasePool := (.leaf ⟨((-3951, 2718, -690), (282,
    -801,
    -4770), (-2790, -3930, 495)), 0, 4, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0118 : BasePool := (.node gPool1p10_pool10_part_0116
    gPool1p10_pool10_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0119 : BasePool := (.leaf ⟨((945, -714, 4698), (-4590,
    -1377, 714), (1230, -4590, -945)), 0, 5, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0120 : BasePool := (.leaf ⟨((-4305, 2142, -594), (-2070,
    -4335, -630), (-810, -306, 4767)), 0, 5, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0121 : BasePool := (.node gPool1p10_pool10_part_0119
    gPool1p10_pool10_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0122 : BasePool := (.node gPool1p10_pool10_part_0118
    gPool1p10_pool10_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0123 : BasePool := (.node gPool1p10_pool10_part_0115
    gPool1p10_pool10_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0124 : BasePool := (.node gPool1p10_pool10_part_0108
    gPool1p10_pool10_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0125 : BasePool := (.node gPool1p10_pool10_part_0093
    gPool1p10_pool10_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0126 : BasePool := (.node gPool1p10_pool10_part_0062
    gPool1p10_pool10_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0127 : BasePool := (.leaf ⟨((945, 4062, 2466), (-630,
    -2385,
    4170),
    (4710, -1134, 63)), 0, 5, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0128 : BasePool := (.leaf ⟨((3105, -1530, 3390), (-3090,
    -3519, 1242), (2070,
    -2958, -3231)), 0, 6, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0129 : BasePool := (.node gPool1p10_pool10_part_0127
    gPool1p10_pool10_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0130 : BasePool := (.leaf ⟨((-2655, 2550, -3150), (-3150,
    1071, 3522),
    (2550, 3978, 1071)), 0, 6, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0131 : BasePool := (.leaf ⟨((-4095, 450, 2550), (-2310,
    1521, -3978), (-1170,
    -4578, -1071)), 0, 6, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0132 : BasePool := (.node gPool1p10_pool10_part_0130
    gPool1p10_pool10_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0133 : BasePool := (.node gPool1p10_pool10_part_0129
    gPool1p10_pool10_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0134 : BasePool := (.leaf ⟨((4545, 366, -1638), (-810,
    -3663,
    -3066), (-1470, 3150, -3375)), 0, 6, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0135 : BasePool := (.leaf ⟨((-255, -810, -4770), (4590,
    -1551, 18),
    (-1530, -4518, 849)), 0, 6, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0136 : BasePool := (.node gPool1p10_pool10_part_0134
    gPool1p10_pool10_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0137 : BasePool := (.leaf ⟨((2765, 680, 3920), (3880,
    595,
    -2840),
    (-880, 4760, -205)), 1, 0, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0138 : BasePool := (.leaf ⟨((1885, 620, 4420), (3980,
    -2405,
    -1360), (2020,
    4160, -1445)), 3, 0, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0139 : BasePool := (.node gPool1p10_pool10_part_0137
    gPool1p10_pool10_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0140 : BasePool := (.node gPool1p10_pool10_part_0136
    gPool1p10_pool10_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0141 : BasePool := (.node gPool1p10_pool10_part_0133
    gPool1p10_pool10_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0142 : BasePool := (.leaf ⟨((2097, 3390, -2754), (-3546,
    3105, 1122), (2550, 1530, 3825)), 0, 2, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0143 : BasePool := (.leaf ⟨((-4767, -630, -594), (-306,
    4335,
    -2142), (810, -2070, -4305)), 0, 3, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0144 : BasePool := (.node gPool1p10_pool10_part_0142
    gPool1p10_pool10_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0145 : BasePool := (.leaf ⟨((2961, 3330, 1902), (1770,
    945,
    -4410), (-3402, 3390, -639)), 0, 3, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0146 : BasePool := (.leaf ⟨((3969, -1470, 2358), (-810,
    -4545,
    -1470), (2658, 810, -3969)), 0, 3, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0147 : BasePool := (.node gPool1p10_pool10_part_0145
    gPool1p10_pool10_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0148 : BasePool := (.node gPool1p10_pool10_part_0144
    gPool1p10_pool10_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0149 : BasePool := (.leaf ⟨((1983, 306, 4410), (2070,
    -4335, -630), (3906, 2142, -1905)), 0, 4, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0150 : BasePool := (.leaf ⟨((-2079, 1122, -4230), (-4122,
    1071,
    2310), (1470, 4590, 495)), 0, 4, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0151 : BasePool := (.node gPool1p10_pool10_part_0149
    gPool1p10_pool10_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0152 : BasePool := (.leaf ⟨((-3375, -714, 3402), (-3150,
    -1377,
    -3414), (1470, -4590, 495)), 0, 6, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0153 : BasePool := (.leaf ⟨((-4095, 2322, -1146), (1770,
    945, -4410),
    (-1890, -4146, -1647)), 0, 6, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0154 : BasePool := (.node gPool1p10_pool10_part_0152
    gPool1p10_pool10_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0155 : BasePool := (.node gPool1p10_pool10_part_0151
    gPool1p10_pool10_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0156 : BasePool := (.node gPool1p10_pool10_part_0148
    gPool1p10_pool10_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0157 : BasePool := (.node gPool1p10_pool10_part_0141
    gPool1p10_pool10_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0158 : BasePool := (.leaf ⟨((4421, -1972,
    200), (-1780, -4165, -1720), (872, 1496, -4525)), 1, 1, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0159 : BasePool := (.leaf ⟨((-539, -4352, -2060),
    (800, -2125, 4280), (-4748, 136, 955)), 1, 1, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0160 : BasePool := (.node gPool1p10_pool10_part_0158
    gPool1p10_pool10_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0161 : BasePool := (.leaf ⟨((4189, 1852, -1580),
    (-1460, -605, -4580), (-1948, 4436, 35)), 1, 1, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0162 : BasePool := (.leaf ⟨((-635, -2180, -4280), (1148,
    -4261, 2000), (-4664, -752, 1075)), 1, 1, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0163 : BasePool := (.node gPool1p10_pool10_part_0161
    gPool1p10_pool10_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0164 : BasePool := (.node gPool1p10_pool10_part_0160
    gPool1p10_pool10_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0165 : BasePool := (.leaf ⟨((-4835, 220, 220),
    (-308, -3869, -2900), (44, -2908, 3875)), 1, 1, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0166 : BasePool := (.leaf ⟨((4645, 1060, 880), (-548,
    4261, -2240), (-1264, 2048, 4205)), 1, 1, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0167 : BasePool := (.node gPool1p10_pool10_part_0165
    gPool1p10_pool10_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0168 : BasePool := (.leaf ⟨((1627, -464, 4540), (1136,
    -4627, -880), (4420, 1360, -1445)), 1, 1, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0169 : BasePool := (.leaf ⟨((-173, -2264, -4280), (1736,
    -4027, 2060), (-4520, -1460, 955)), 1, 1, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0170 : BasePool := (.node gPool1p10_pool10_part_0168
    gPool1p10_pool10_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0171 : BasePool := (.node gPool1p10_pool10_part_0167
    gPool1p10_pool10_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0172 : BasePool := (.node gPool1p10_pool10_part_0164
    gPool1p10_pool10_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0173 : BasePool := (.leaf ⟨((4195,
    1060, -2180), (-812, -3491, -3260), (-2284, 3188, -2845)), 1, 1, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0174 : BasePool := (.leaf ⟨((-2333,
    -4244, -140), (3644, -2083, 2420), (-2180, 1060, 4195)), 1, 1, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0175 : BasePool := (.node gPool1p10_pool10_part_0173
    gPool1p10_pool10_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0176 : BasePool := (.leaf ⟨((-1915, -4420, -520), (-2236,
    1445, -4048), (3848, -1360, -2611)), 1, 2, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0177 : BasePool := (.leaf ⟨((-1811, 640, -4448), (-4352,
    -1445, 1564), (-1120, 4580, 1115)), 1, 2, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0178 : BasePool := (.node gPool1p10_pool10_part_0176
    gPool1p10_pool10_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0179 : BasePool := (.node gPool1p10_pool10_part_0175
    gPool1p10_pool10_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0180 : BasePool := (.leaf ⟨((-2245, -3820, -1960), (4204,
    -2405, -128), (-872, -1760, 4429)), 1, 2, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0181 : BasePool := (.leaf ⟨((3869, -220, -2908), (308,
    4835,
    44), (2900, -220, 3875)), 1, 2, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0182 : BasePool := (.node gPool1p10_pool10_part_0180
    gPool1p10_pool10_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0183 : BasePool := (.leaf ⟨((-179, 4000, 2728), (-128,
    2725,
    -4004), (-4840, -220, 5)), 1, 2, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0184 : BasePool := (.leaf ⟨((-955, -3880, -2740), (4216,
    595, -2312), (2188, -2840, 3259)), 1, 2, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0185 : BasePool := (.node gPool1p10_pool10_part_0183
    gPool1p10_pool10_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0186 : BasePool := (.node gPool1p10_pool10_part_0182
    gPool1p10_pool10_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0187 : BasePool := (.node gPool1p10_pool10_part_0179
    gPool1p10_pool10_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0188 : BasePool := (.node gPool1p10_pool10_part_0172
    gPool1p10_pool10_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0189 : BasePool := (.node gPool1p10_pool10_part_0157
    gPool1p10_pool10_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0190 : BasePool := (.leaf ⟨((-1445, -4580, 640), (1564,
    -1115, -4448), (4352, -1120,
    1811)), 1, 2, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0191 : BasePool := (.leaf ⟨((2125, 1720, 4000), (4216,
    -1925, -1412), (1088, 4100, -2341)),
    1, 2, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0192 : BasePool := (.node gPool1p10_pool10_part_0190
    gPool1p10_pool10_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0193 : BasePool := (.leaf ⟨((-4379, 640, 1972), (-1472,
    -4205, -1904), (1460, -2320,
    3995)), 1, 3, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0194 : BasePool := (.leaf ⟨((-4435, -520, 1880), (296,
    -4795, -628), (1928, -460, 4421)),
    1, 3, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0195 : BasePool := (.node gPool1p10_pool10_part_0193
    gPool1p10_pool10_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0196 : BasePool := (.node gPool1p10_pool10_part_0192
    gPool1p10_pool10_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0197 : BasePool := (.leaf ⟨((-4435, 1880, -520), (824,
    635,
    -4732), (-1768, -4420,
    -901)), 1, 3, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0198 : BasePool := (.leaf ⟨((-3491, -3260, -812), (3188,
    -2845, -2284), (1060, -2180,
    4195)), 1, 3, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0199 : BasePool := (.node gPool1p10_pool10_part_0197
    gPool1p10_pool10_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0200 : BasePool := (.leaf ⟨((-805, -4480, -1660), (-3424,
    1715, -2968), (3332, 680,
    -3451)), 1, 3, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0201 : BasePool := (.leaf ⟨((4403, -1360, 1496), (-2000,
    -2405, 3700), (-296, -3980,
    -2747)), 1, 3, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0202 : BasePool := (.node gPool1p10_pool10_part_0200
    gPool1p10_pool10_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0203 : BasePool := (.node gPool1p10_pool10_part_0199
    gPool1p10_pool10_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0204 : BasePool := (.node gPool1p10_pool10_part_0196
    gPool1p10_pool10_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0205 : BasePool := (.leaf ⟨((-2405, -620, -4160), (-3476,
    -2405,
    2368), (-2368, 4160, 749)), 1, 3, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0206 : BasePool := (.leaf ⟨((-3077, -3740, 136), (-2980,
    2555, 2840),
    (-2264, 1720, -3923)), 1, 3, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0207 : BasePool := (.node gPool1p10_pool10_part_0205
    gPool1p10_pool10_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0208 : BasePool := (.leaf ⟨((493, 4720, 976), (1360, 805,
    -4580),
    (-4624, 740, -1243)), 1, 3, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0209 : BasePool := (.leaf ⟨((1075, 3400, 3280), (-4168,
    -901, 2300), (2224,
    -3332, 2725)), 1, 4, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0210 : BasePool := (.node gPool1p10_pool10_part_0208
    gPool1p10_pool10_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0211 : BasePool := (.node gPool1p10_pool10_part_0207
    gPool1p10_pool10_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0212 : BasePool := (.leaf ⟨((3299, -3532, -340), (1220,
    1565,
    -4420), (3332, 2924, 1955)), 1, 4, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0213 : BasePool := (.leaf ⟨((2909, -1012, 3740), (-3740,
    -1955, 2380),
    (1012, -4316, -1955)), 1, 4, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0214 : BasePool := (.node gPool1p10_pool10_part_0212
    gPool1p10_pool10_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0215 : BasePool := (.leaf ⟨((-4069, -2608, -340), (-2000,
    3475,
    -2720), (1708, -2144, -3995)), 1, 4, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0216 : BasePool := (.leaf ⟨((3451, -68, 3400), (2620,
    -3035,
    -2720),
    (2168, 3776, -2125)), 1, 4, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0217 : BasePool := (.node gPool1p10_pool10_part_0215
    gPool1p10_pool10_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0218 : BasePool := (.node gPool1p10_pool10_part_0214
    gPool1p10_pool10_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0219 : BasePool := (.node gPool1p10_pool10_part_0211
    gPool1p10_pool10_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0220 : BasePool := (.node gPool1p10_pool10_part_0204
    gPool1p10_pool10_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0221 : BasePool := (.leaf ⟨((-3475, 800,
    -3280), (3232, 2149, -2900), (976, -4268, -2075)), 1, 4, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0222 : BasePool := (.leaf ⟨((-91, 4688, 1220),
    (2000, -1075, 4280), (4412, 584, -1915)), 1, 4, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0223 : BasePool := (.node gPool1p10_pool10_part_0221
    gPool1p10_pool10_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0224 : BasePool := (.leaf ⟨((-1445, -3740, -2720),
    (-668, -2651, 4000), (-4576, 1568, 275)), 1, 4, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0225 : BasePool := (.leaf ⟨((2725, 4000, 220), (3808,
    -2669, 1360), (1244, -592, -4645)), 1, 4, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0226 : BasePool := (.node gPool1p10_pool10_part_0224
    gPool1p10_pool10_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0227 : BasePool := (.node gPool1p10_pool10_part_0223
    gPool1p10_pool10_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0228 : BasePool := (.leaf ⟨((-1979, -1928,
    -3980), (-3400, -2125, 2720), (-2828, 3904, -485)), 1, 4, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0229 : BasePool := (.leaf ⟨((3869, 308, 2900),
    (-220, 4835, -220), (-2908, 44, 3875)), 1, 4, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0230 : BasePool := (.node gPool1p10_pool10_part_0228
    gPool1p10_pool10_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0231 : BasePool := (.leaf ⟨((-4435, -1720, 920),
    (-1192, 581, -4660), (1544, -4492, -955)), 1, 4, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0232 : BasePool := (.leaf ⟨((-2467, -3244, -2620),
    (1244, 2333, -4060), (3980, -2740, -355)), 1, 4, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0233 : BasePool := (.node gPool1p10_pool10_part_0231
    gPool1p10_pool10_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0234 : BasePool := (.node gPool1p10_pool10_part_0230
    gPool1p10_pool10_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0235 : BasePool := (.node gPool1p10_pool10_part_0227
    gPool1p10_pool10_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0236 : BasePool := (.leaf ⟨((-4475, 1852, 136), (-700,
    -2011, 4352), (1720, 4000, 2125)), 1, 5, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0237 : BasePool := (.leaf ⟨((-1115,
    1564, -4448), (-4580, -1445, 640), (-1120, 4352, 1811)), 1, 5, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0238 : BasePool := (.node gPool1p10_pool10_part_0236
    gPool1p10_pool10_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0239 : BasePool := (.leaf ⟨((4805,
    -340, -520), (620, 2363, 4184), (-40, -4216, 2387)), 1, 5, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0240 : BasePool := (.leaf ⟨((-925, 476, -4732),
    (3220, -3485, -980), (-3500, -3332, 349)), 1, 5, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0241 : BasePool := (.node gPool1p10_pool10_part_0239
    gPool1p10_pool10_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0242 : BasePool := (.node gPool1p10_pool10_part_0238
    gPool1p10_pool10_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0243 : BasePool := (.leaf ⟨((2125,
    -1088, 4216), (800, 4709, 812), (-4280, 340, 2245)), 1, 5, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0244 : BasePool := (.leaf ⟨((3805, 2980, 340),
    (-2740, 3677, -1564), (-1220, 1036, 4573)), 1, 5, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0245 : BasePool := (.node gPool1p10_pool10_part_0243
    gPool1p10_pool10_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0246 : BasePool := (.leaf ⟨((3685, 1108, 2944),
    (-1580, -3269, 3208), (2720, -3400, -2125)), 1, 5, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0247 : BasePool := (.leaf ⟨((4525, -1256, 1192), (1720,
    2875, -3500), (200, 3692, 3131)), 1, 5, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0248 : BasePool := (.node gPool1p10_pool10_part_0246
    gPool1p10_pool10_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0249 : BasePool := (.node gPool1p10_pool10_part_0245
    gPool1p10_pool10_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0250 : BasePool := (.node gPool1p10_pool10_part_0242
    gPool1p10_pool10_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0251 : BasePool := (.node gPool1p10_pool10_part_0235
    gPool1p10_pool10_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0252 : BasePool := (.node gPool1p10_pool10_part_0220
    gPool1p10_pool10_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0253 : BasePool := (.node gPool1p10_pool10_part_0189
    gPool1p10_pool10_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0254 : BasePool := (.node gPool1p10_pool10_part_0126
    gPool1p10_pool10_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0255 : BasePool := (.leaf ⟨((-3365, -2912, -1916), (2720,
    -3859, 1088), (-2180, -320, 4315)), 1, 5,
    6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0256 : BasePool := (.leaf ⟨((-2875, -724, -3832), (-3220,
    -2245, 2840), (-2200, 4232, 851)), 1, 5, 7,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0257 : BasePool := (.node gPool1p10_pool10_part_0255
    gPool1p10_pool10_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0258 : BasePool := (.leaf ⟨((1955, 2924, 3332), (2180,
    -3805, 2060), (3860, 668, -2851)), 1, 5, 8,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0259 : BasePool := (.leaf ⟨((3995, 2720, -340), (-2240,
    2893, -3176), (-1580, 2776, 3643)), 1, 5, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0260 : BasePool := (.node gPool1p10_pool10_part_0258
    gPool1p10_pool10_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0261 : BasePool := (.node gPool1p10_pool10_part_0257
    gPool1p10_pool10_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0262 : BasePool := (.leaf ⟨((4445, 212, 1916), (740,
    4259,
    -2188), (-1780, 2300, 3875)), 1, 5, 11,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0263 : BasePool := (.leaf ⟨((-35, -4676, -1268), (-3220,
    -925, 3500), (-3620, 868, -3101)), 1, 5, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0264 : BasePool := (.node gPool1p10_pool10_part_0262
    gPool1p10_pool10_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0265 : BasePool := (.leaf ⟨((-2075, -3824, -2132), (3280,
    205, -3560), (2900, -2968, 2501)), 1, 5, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0266 : BasePool := (.leaf ⟨((-4165, 1496, -1972), (-520,
    3245, 3560), (2420, 3272, -2629)), 1, 5, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0267 : BasePool := (.node gPool1p10_pool10_part_0265
    gPool1p10_pool10_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0268 : BasePool := (.node gPool1p10_pool10_part_0264
    gPool1p10_pool10_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0269 : BasePool := (.node gPool1p10_pool10_part_0261
    gPool1p10_pool10_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0270 : BasePool := (.leaf ⟨((355, 1516, 4588), (2620,
    3805,
    -1460), (-4060, 2588, -541)), 1,
    5, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0271 : BasePool := (.leaf ⟨((595, 3400, 3400), (3880,
    -2363,
    1684), (2840, 2516, -3013)), 1, 6, 2,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0272 : BasePool := (.node gPool1p10_pool10_part_0270
    gPool1p10_pool10_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0273 : BasePool := (.leaf ⟨((-4195, -2380, -460), (-1340,
    3043, -3524), (2020, -2924, -3293)), 1, 6,
    3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0274 : BasePool := (.leaf ⟨((355, 4060, 2620), (-2740,
    2333,
    -3244), (-3980, -1244, 2467)), 1, 6, 10,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0275 : BasePool := (.node gPool1p10_pool10_part_0273
    gPool1p10_pool10_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0276 : BasePool := (.node gPool1p10_pool10_part_0272
    gPool1p10_pool10_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0277 : BasePool := (.leaf ⟨((4795, -296, 628), (520,
    4435,
    -1880), (-460, 1928, 4421)), 1, 6,
    10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0278 : BasePool := (.leaf ⟨((-4805, 40, -620), (-520,
    2387,
    4184), (340, 4216, -2363)), 1, 6, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0279 : BasePool := (.node gPool1p10_pool10_part_0277
    gPool1p10_pool10_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0280 : BasePool := (.leaf ⟨((-2555, 2980, -2840), (3740,
    3077, -136), (1720, -2264, -3923)), 1, 6, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0281 : BasePool := (.leaf ⟨((-3805, -1516, 2588), (-2620,
    -355, -4060), (1460, -4588, -541)), 1, 6, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0282 : BasePool := (.node gPool1p10_pool10_part_0280
    gPool1p10_pool10_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0283 : BasePool := (.node gPool1p10_pool10_part_0279
    gPool1p10_pool10_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0284 : BasePool := (.node gPool1p10_pool10_part_0276
    gPool1p10_pool10_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0285 : BasePool := (.node gPool1p10_pool10_part_0269
    gPool1p10_pool10_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0286 : BasePool := (.leaf ⟨((-4195, -1060, 2180), (-2420,
    2083, -3644), (-140, -4244,
    -2333)), 1, 6, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0287 : BasePool := (.leaf ⟨((1955, 4148, -1564), (3740,
    -2461, -1852), (-2380, -460,
    -4195)), 1, 6, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0288 : BasePool := (.node gPool1p10_pool10_part_0286
    gPool1p10_pool10_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0289 : BasePool := (.leaf ⟨((3259, -3188, 1640), (-1780,
    485, 4480), (-3112,
    -3616, -845)), 2, 1, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0290 : BasePool := (.leaf ⟨((-1285, 920, -4580), (-1768,
    4301, 1360), (4324, 2032,
    -805)), 2, 1, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0291 : BasePool := (.node gPool1p10_pool10_part_0289
    gPool1p10_pool10_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0292 : BasePool := (.node gPool1p10_pool10_part_0288
    gPool1p10_pool10_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0293 : BasePool := (.leaf ⟨((-3805, 2060, -2180), (668,
    -2851, -3860),
    (-2924, -3332, 1955)), 2, 1, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0294 : BasePool := (.leaf ⟨((3101, 1268, -3500), (-3620,
    -35, -3220), (-868,
    4676, 925)), 2, 1, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0295 : BasePool := (.node gPool1p10_pool10_part_0293
    gPool1p10_pool10_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0296 : BasePool := (.leaf ⟨((-4259, -212, 2300), (740,
    4445,
    1780), (-2188,
    1916, -3875)), 2, 1, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0297 : BasePool := (.leaf ⟨((-3635, -3080, -880), (-2552,
    3589, -2020), (1936,
    -1052, -4315)), 2, 1, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0298 : BasePool := (.node gPool1p10_pool10_part_0296
    gPool1p10_pool10_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0299 : BasePool := (.node gPool1p10_pool10_part_0295
    gPool1p10_pool10_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0300 : BasePool := (.node gPool1p10_pool10_part_0292
    gPool1p10_pool10_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0301 : BasePool := (.leaf ⟨((-1307, -3776, -2740), (-224,
    2893, -3880), (4660, -920, -955)), 2, 1, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0302 : BasePool := (.leaf ⟨((4429, -128, -1960), (1760,
    2405,
    3820), (872, -4204, 2245)), 2, 1, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0303 : BasePool := (.node gPool1p10_pool10_part_0301
    gPool1p10_pool10_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0304 : BasePool := (.leaf ⟨((-1445, -3260, -3280), (-68,
    3451,
    -3400), (4624, -968, -1075)), 2, 1, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0305 : BasePool := (.leaf ⟨((-2363, 1816, -3820), (-4216,
    -1363,
    1960), (-340, 4280, 2245)), 2, 1, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0306 : BasePool := (.node gPool1p10_pool10_part_0304
    gPool1p10_pool10_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0307 : BasePool := (.node gPool1p10_pool10_part_0303
    gPool1p10_pool10_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0308 : BasePool := (.leaf ⟨((1627, 4420, 1136), (4540,
    -1445, -880), (-464, 1360, -4627)), 2, 2, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0309 : BasePool := (.leaf ⟨((4781, 680, -392), (392,
    -4165,
    -2444), (-680, 2380, -4165)), 2, 2, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0310 : BasePool := (.node gPool1p10_pool10_part_0308
    gPool1p10_pool10_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0311 : BasePool := (.leaf ⟨((2501, 2900, 2968), (-2132,
    -2075,
    3824), (3560, -3280, 205)), 2, 2, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0312 : BasePool := (.leaf ⟨((-3619, -3220, -92), (-92,
    -35,
    4844),
    (-3220, 3620, -35)), 2, 2, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0313 : BasePool := (.node gPool1p10_pool10_part_0311
    gPool1p10_pool10_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0314 : BasePool := (.node gPool1p10_pool10_part_0310
    gPool1p10_pool10_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0315 : BasePool := (.node gPool1p10_pool10_part_0307
    gPool1p10_pool10_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0316 : BasePool := (.node gPool1p10_pool10_part_0300
    gPool1p10_pool10_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0317 : BasePool := (.node gPool1p10_pool10_part_0285
    gPool1p10_pool10_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0318 : BasePool := (.leaf ⟨((541, 4060,
    2588), (-4588, -355, 1516), (1460, -2620, 3805)), 2, 2, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0319 : BasePool := (.leaf ⟨((3677, -2980, 1036),
    (-2740, -3805, -1220), (1564, 340, -4573)), 2, 2, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0320 : BasePool := (.node gPool1p10_pool10_part_0318
    gPool1p10_pool10_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0321 : BasePool := (.leaf ⟨((-3931, 2180,
    -1808), (-2692, -1915, 3544), (880, 3880, 2765)), 2, 2, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0322 : BasePool := (.leaf ⟨((3155, -520, 3640),
    (-3224, 1915, 3068), (-1768, -4420, 901)), 2, 2, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0323 : BasePool := (.node gPool1p10_pool10_part_0321
    gPool1p10_pool10_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0324 : BasePool := (.node gPool1p10_pool10_part_0320
    gPool1p10_pool10_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0325 : BasePool := (.leaf ⟨((4445,
    -1780, -740), (-1916, -3875, -2188), (212, 2300, -4259)), 2, 2, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0326 : BasePool := (.leaf ⟨((-3859, 2720,
    -1088), (1888, 3685, 2516), (2240, 1580, -3995)), 2, 3, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0327 : BasePool := (.node gPool1p10_pool10_part_0325
    gPool1p10_pool10_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0328 : BasePool := (.leaf ⟨((3677, -2740,
    1564), (2980, 3805, -340), (-1036, 1220, 4573)), 2, 3, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0329 : BasePool := (.leaf ⟨((-3875, 1780, 2300),
    (-1564, 1955, -4148), (-2452, -4060, -989)), 2, 3, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0330 : BasePool := (.node gPool1p10_pool10_part_0328
    gPool1p10_pool10_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0331 : BasePool := (.node gPool1p10_pool10_part_0327
    gPool1p10_pool10_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0332 : BasePool := (.node gPool1p10_pool10_part_0324
    gPool1p10_pool10_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0333 : BasePool := (.leaf ⟨((-3923, 1720, 2264), (-2840,
    -2555, -2980), (136, -3740, 3077)), 2, 3, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0334 : BasePool := (.leaf ⟨((4667, 620, 1144), (-1300,
    2405,
    4000), (-56, -4160, 2483)), 2, 3, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0335 : BasePool := (.node gPool1p10_pool10_part_0333
    gPool1p10_pool10_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0336 : BasePool := (.leaf ⟨((3365, -3280, 1180), (3376,
    3475, 32), (-868, 800, 4699)), 2, 3, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0337 : BasePool := (.leaf ⟨((-4771,
    -772, 340), (620, -1885, 4420), (-572, 4396, 1955)), 2, 4, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0338 : BasePool := (.node gPool1p10_pool10_part_0336
    gPool1p10_pool10_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0339 : BasePool := (.node gPool1p10_pool10_part_0335
    gPool1p10_pool10_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0340 : BasePool := (.leaf ⟨((-3475, 2000, -2720), (-1328,
    2779, 3740), (3104, 3428, -1445)), 2, 4, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0341 : BasePool := (.leaf ⟨((-2125, -3400, -2720),
    (-4232,
    901, 2180), (-1024, 3332, -3365)), 2, 4, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0342 : BasePool := (.node gPool1p10_pool10_part_0340
    gPool1p10_pool10_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0343 : BasePool := (.leaf ⟨((-2995, -3640, 1120), (-1288,
    2309, 4060), (-3584, 2212, -2395)), 2, 4, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0344 : BasePool := (.leaf ⟨((-1883, -1856, -4060),
    (-1856,
    4333, -1120), (4060, 1120, -2395)), 2, 4, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0345 : BasePool := (.node gPool1p10_pool10_part_0343
    gPool1p10_pool10_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0346 : BasePool := (.node gPool1p10_pool10_part_0342
    gPool1p10_pool10_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0347 : BasePool := (.node gPool1p10_pool10_part_0339
    gPool1p10_pool10_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0348 : BasePool := (.node gPool1p10_pool10_part_0332
    gPool1p10_pool10_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0349 : BasePool := (.leaf ⟨((1309, 2788, 3740), (4660,
    -605,
    -1180), (-212, 3916,
    -2845)), 2, 4, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0350 : BasePool := (.leaf ⟨((2597, -496, 4060), (1904,
    4403,
    -680), (-3620, 1960, 2555)),
    2, 4, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0351 : BasePool := (.node gPool1p10_pool10_part_0349
    gPool1p10_pool10_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0352 : BasePool := (.leaf ⟨((-1571, 628, -4540), (-4580,
    -35, 1580), (172, 4804, 605)), 2,
    4, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0353 : BasePool := (.leaf ⟨((4445, -1660, -980), (1868,
    3101, 3220), (-476, -3332, 3485)), 2, 4, 8,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0354 : BasePool := (.node gPool1p10_pool10_part_0352
    gPool1p10_pool10_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0355 : BasePool := (.node gPool1p10_pool10_part_0351
    gPool1p10_pool10_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0356 : BasePool := (.leaf ⟨((3301, 3532, 320), (-1460,
    955,
    4520), (3232, -3176, 1715)), 2,
    4, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0357 : BasePool := (.leaf ⟨((1363, 1816, 4280), (4216,
    -2363, -340), (1960, 3820, -2245)), 2, 4, 13,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0358 : BasePool := (.node gPool1p10_pool10_part_0356
    gPool1p10_pool10_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0359 : BasePool := (.leaf ⟨((2669, -592, 4000), (-1360,
    -4645, 220), (3808, -1244, -2725)), 2, 4, 17,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0360 : BasePool := (.leaf ⟨((-1955, -3860, 2180), (-3332,
    2851, 2060), (-2924, -668, -3805)), 2, 4, 17,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0361 : BasePool := (.node gPool1p10_pool10_part_0359
    gPool1p10_pool10_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0362 : BasePool := (.node gPool1p10_pool10_part_0358
    gPool1p10_pool10_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0363 : BasePool := (.node gPool1p10_pool10_part_0355
    gPool1p10_pool10_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0364 : BasePool := (.leaf ⟨((493, 3376, 3440), (-4624,
    1307,
    -620), (-1360, -3220,
    3355)), 2, 4, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0365 : BasePool := (.leaf ⟨((1955, -340, 4420), (-3332,
    -3299, 1220), (2924, -3532,
    -1565)), 2, 4, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0366 : BasePool := (.node gPool1p10_pool10_part_0364
    gPool1p10_pool10_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0367 : BasePool := (.leaf ⟨((-3043, 3524, -1340), (-2924,
    -3293, -2020), (-2380,
    -460, 4195)), 2, 4, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0368 : BasePool := (.leaf ⟨((-2395, 2576, -3332), (-3920,
    -2765, 680), (-1540, 3032,
    3451)), 2, 5, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0369 : BasePool := (.node gPool1p10_pool10_part_0367
    gPool1p10_pool10_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0370 : BasePool := (.node gPool1p10_pool10_part_0366
    gPool1p10_pool10_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0371 : BasePool := (.leaf ⟨((3685, 2944, -1108), (2720,
    -2125, 3400),
    (1580, -3208, -3269)), 2, 5, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0372 : BasePool := (.leaf ⟨((-4195, 2420, -140), (1060,
    2083, 4244), (2180,
    3644, -2333)), 2, 5, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0373 : BasePool := (.node gPool1p10_pool10_part_0371
    gPool1p10_pool10_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0374 : BasePool := (.leaf ⟨((2405, 4160, -620), (-4000,
    2483, 1144), (1300,
    -56, 4667)), 2, 5, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0375 : BasePool := (.leaf ⟨((-2765, -1808, -3544), (880,
    3931, -2692), (3880, -2180,
    -1915)), 2, 5, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0376 : BasePool := (.node gPool1p10_pool10_part_0374
    gPool1p10_pool10_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0377 : BasePool := (.node gPool1p10_pool10_part_0373
    gPool1p10_pool10_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0378 : BasePool := (.node gPool1p10_pool10_part_0370
    gPool1p10_pool10_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0379 : BasePool := (.node gPool1p10_pool10_part_0363
    gPool1p10_pool10_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0380 : BasePool := (.node gPool1p10_pool10_part_0348
    gPool1p10_pool10_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0381 : BasePool := (.node gPool1p10_pool10_part_0317
    gPool1p10_pool10_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0382 : BasePool := (.leaf ⟨((-3155, -3560,
    920), (3400, -2363, 2516), (-1400, 2284, 4037)), 2, 5, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0383 : BasePool := (.leaf ⟨((595, -1400, -4600),
    (-680, -4613, 1316), (-4760, 484, -763)), 2, 5, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0384 : BasePool := (.node gPool1p10_pool10_part_0382
    gPool1p10_pool10_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0385 : BasePool := (.leaf ⟨((3995, -1708, -2144),
    (340, 4069, -2608), (2720, 2000, 3475)), 2, 5, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0386 : BasePool := (.leaf ⟨((2275, 4012, 1484), (700,
    1309, -4612), (-4220, 2380, 35)), 2, 6, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0387 : BasePool := (.node gPool1p10_pool10_part_0385
    gPool1p10_pool10_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0388 : BasePool := (.node gPool1p10_pool10_part_0384
    gPool1p10_pool10_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0389 : BasePool := (.leaf ⟨((-2725, 2576, -3068),
    (3280, 3565, 80), (2300, -2032, -3749)), 2, 6, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0390 : BasePool := (.leaf ⟨((1915, 4156, 1592), (-2180,
    -635, 4280), (3880, -2408, 1619)), 2, 6, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0391 : BasePool := (.node gPool1p10_pool10_part_0389
    gPool1p10_pool10_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0392 : BasePool := (.leaf ⟨((1075, 2488, 4016), (-200,
    -4091, 2588), (4720, -740, -805)), 2, 6, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0393 : BasePool := (.leaf ⟨((-3995, -2720, -340), (2560,
    -3917,
    1256), (-980, 856, 4667)), 2, 6, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0394 : BasePool := (.node gPool1p10_pool10_part_0392
    gPool1p10_pool10_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0395 : BasePool := (.node gPool1p10_pool10_part_0391
    gPool1p10_pool10_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0396 : BasePool := (.node gPool1p10_pool10_part_0388
    gPool1p10_pool10_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0397 : BasePool := (.leaf ⟨((-3995, -752,
    2636), (-1360, 4589, -752), (-2380, -1360, -3995)), 2, 6, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0398 : BasePool := (.leaf ⟨((3365, -2180,
    2720), (-3332, -901, 3400), (-1024, -4232, -2125)), 3, 1, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0399 : BasePool := (.node gPool1p10_pool10_part_0397
    gPool1p10_pool10_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0400 : BasePool := (.leaf ⟨((-3869,
    308, -2900), (220, 4835, 220), (2908, 44, -3875)), 3, 1, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0401 : BasePool := (.leaf ⟨((-4315, 880, -2020),
    (1552, -1939, -4160), (-1564, -4352, 1445)), 3, 1, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0402 : BasePool := (.node gPool1p10_pool10_part_0400
    gPool1p10_pool10_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0403 : BasePool := (.node gPool1p10_pool10_part_0399
    gPool1p10_pool10_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0404 : BasePool := (.leaf ⟨((-1115,
    -1120, -4580), (4448, -1811, -640), (-1564, -4352, 1445)), 3, 1, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0405 : BasePool := (.leaf ⟨((4091,
    -2012, 1640), (-1180, 1285, 4520), (-2312, -4216, 595)), 3, 1, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0406 : BasePool := (.node gPool1p10_pool10_part_0404
    gPool1p10_pool10_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0407 : BasePool := (.leaf ⟨((-3877, 2464, -1540), (-2464,
    -1427, 3920), (1540, 3920, 2395)), 3, 1, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0408 : BasePool := (.leaf ⟨((-3245, -3160, 1720), (2552,
    -389, 4100), (-2536, 3652, 1925)), 3, 1, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0409 : BasePool := (.node gPool1p10_pool10_part_0407
    gPool1p10_pool10_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0410 : BasePool := (.node gPool1p10_pool10_part_0406
    gPool1p10_pool10_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0411 : BasePool := (.node gPool1p10_pool10_part_0403
    gPool1p10_pool10_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0412 : BasePool := (.node gPool1p10_pool10_part_0396
    gPool1p10_pool10_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0413 : BasePool := (.leaf ⟨((-4805, -40, -620), (-472,
    3379,
    3440), (404, 3472, -3355)), 3,
    1, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0414 : BasePool := (.leaf ⟨((-2875, -3500, -1720), (-172,
    -2021, 4400), (-3896, 2672, 1075)), 3, 1,
    13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0415 : BasePool := (.node gPool1p10_pool10_part_0413
    gPool1p10_pool10_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0416 : BasePool := (.leaf ⟨((1573, -2236, 4000), (964,
    -3973, -2600), (4480, 1640, -845)), 3, 1,
    13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0417 : BasePool := (.leaf ⟨((187, -3784, -3020), (4216,
    1613, -1760), (2380, -2560, 3355)), 3, 1, 17,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0418 : BasePool := (.node gPool1p10_pool10_part_0416
    gPool1p10_pool10_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0419 : BasePool := (.node gPool1p10_pool10_part_0415
    gPool1p10_pool10_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0420 : BasePool := (.leaf ⟨((4573, -436, 1540), (1564,
    227,
    -4580), (340, 4820, 355)), 3, 1,
    17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0421 : BasePool := (.leaf ⟨((-731, -4708, 880), (3740,
    -5,
    3080), (-2992, 1144, 3635)), 3, 1, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0422 : BasePool := (.node gPool1p10_pool10_part_0420
    gPool1p10_pool10_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0423 : BasePool := (.leaf ⟨((2885, 2380, 3080), (-1036,
    4165, -2248), (-3752, 680, 2989)), 3, 2, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0424 : BasePool := (.leaf ⟨((-635, 1880, 4420), (824,
    4435,
    -1768), (-4732, 520, -901)), 3, 2, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0425 : BasePool := (.node gPool1p10_pool10_part_0423
    gPool1p10_pool10_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0426 : BasePool := (.node gPool1p10_pool10_part_0422
    gPool1p10_pool10_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0427 : BasePool := (.node gPool1p10_pool10_part_0419
    gPool1p10_pool10_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0428 : BasePool := (.leaf ⟨((-1939, -4160, -1552), (4352,
    -1445, -1564), (880, -2020, 4315)), 3, 2,
    6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0429 : BasePool := (.leaf ⟨((3245, 520, 3560), (-1496,
    -4165, 1972), (3272, -2420, -2629)), 3, 2, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0430 : BasePool := (.node gPool1p10_pool10_part_0428
    gPool1p10_pool10_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0431 : BasePool := (.leaf ⟨((-4475, -1720, 700), (136,
    -2125, -4352), (1852, -4000, 2011)), 3, 2, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0432 : BasePool := (.leaf ⟨((-3475, 3280, 800), (-3376,
    -3365, -868), (-32, -1180, 4699)), 3, 2, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0433 : BasePool := (.node gPool1p10_pool10_part_0431
    gPool1p10_pool10_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0434 : BasePool := (.node gPool1p10_pool10_part_0430
    gPool1p10_pool10_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0435 : BasePool := (.leaf ⟨((3869, 220, -2908), (-308,
    4835,
    -44), (2900, 220, 3875)), 3, 2, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0436 : BasePool := (.leaf ⟨((4133, -1340, 2144), (1340,
    4645, 320), (-2144, 320, 4333)), 3, 2, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0437 : BasePool := (.node gPool1p10_pool10_part_0435
    gPool1p10_pool10_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0438 : BasePool := (.leaf ⟨((-3035, -2980, 2320), (-604,
    -2555, -4072), (3728, -2840, 1229)), 3, 2, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0439 : BasePool := (.leaf ⟨((3293, 1780, -3076), (-740,
    4445, 1780), (3476, -740, 3293)), 3, 2, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0440 : BasePool := (.node gPool1p10_pool10_part_0438
    gPool1p10_pool10_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0441 : BasePool := (.node gPool1p10_pool10_part_0437
    gPool1p10_pool10_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0442 : BasePool := (.node gPool1p10_pool10_part_0434
    gPool1p10_pool10_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0443 : BasePool := (.node gPool1p10_pool10_part_0427
    gPool1p10_pool10_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0444 : BasePool := (.node gPool1p10_pool10_part_0412
    gPool1p10_pool10_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0445 : BasePool := (.leaf ⟨((-3491, -1060, -3188), (-812,
    -4195, 2284),
    (-3260, 2180, 2845)), 3, 2, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0446 : BasePool := (.leaf ⟨((4645, -880, 1060), (1264,
    4205,
    -2048), (-548,
    2240, 4261)), 3, 2, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0447 : BasePool := (.node gPool1p10_pool10_part_0445
    gPool1p10_pool10_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0448 : BasePool := (.leaf ⟨((-2725, 220, -4000), (-4004,
    5,
    2728), (128,
    4840, 179)), 3, 2, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0449 : BasePool := (.leaf ⟨((-4573, 340, -1564), (1540,
    -355, -4580), (-436, -4820,
    227)), 3, 2, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0450 : BasePool := (.node gPool1p10_pool10_part_0448
    gPool1p10_pool10_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0451 : BasePool := (.node gPool1p10_pool10_part_0447
    gPool1p10_pool10_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0452 : BasePool := (.leaf ⟨((-3485, -3220, -980), (-476,
    -925, 4732),
    (-3332, 3500, 349)), 3, 2, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0453 : BasePool := (.leaf ⟨((4403, -680, 1904), (-680,
    -4795, -140), (1904,
    -140, -4453)), 3, 2, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0454 : BasePool := (.node gPool1p10_pool10_part_0452
    gPool1p10_pool10_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0455 : BasePool := (.leaf ⟨((-2587, -884, -4000), (-4084,
    187, 2600), (-320,
    4760, -845)), 3, 4, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0456 : BasePool := (.leaf ⟨((-2011, -4352, -700), (4000,
    -2125, 1720), (-1852, 136,
    4475)), 3, 4, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0457 : BasePool := (.node gPool1p10_pool10_part_0455
    gPool1p10_pool10_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0458 : BasePool := (.node gPool1p10_pool10_part_0454
    gPool1p10_pool10_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0459 : BasePool := (.node gPool1p10_pool10_part_0451
    gPool1p10_pool10_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0460 : BasePool := (.leaf ⟨((-3995, -340, -2720), (1708,
    -4069,
    -2000), (-2144, -2608, 3475)), 3, 4, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0461 : BasePool := (.leaf ⟨((3181, -2608, 2560), (1360,
    3995, 2380),
    (-3392, -844, 3355)), 3, 4, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0462 : BasePool := (.node gPool1p10_pool10_part_0460
    gPool1p10_pool10_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0463 : BasePool := (.leaf ⟨((-2915, 3020, -2420), (-3428,
    -3421,
    -140), (-1796, 1628, 4195)), 3, 4, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0464 : BasePool := (.leaf ⟨((173, 3736, 3080), (136,
    3077,
    -3740),
    (-4840, 220, 5)), 3, 4, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0465 : BasePool := (.node gPool1p10_pool10_part_0463
    gPool1p10_pool10_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0466 : BasePool := (.node gPool1p10_pool10_part_0462
    gPool1p10_pool10_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0467 : BasePool := (.leaf ⟨((2875, 3500, 1720), (3692,
    -3131,
    200), (1256, 1192, -4525)), 3, 4, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0468 : BasePool := (.leaf ⟨((4133, -2144, 1340), (-2144,
    -4333, -320),
    (1340, -320, -4645)), 3, 4, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0469 : BasePool := (.node gPool1p10_pool10_part_0467
    gPool1p10_pool10_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0470 : BasePool := (.leaf ⟨((-851, -3832, -2840), (2200,
    -2875,
    3220), (-4232, -724, 2245)), 3, 4, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0471 : BasePool := (.leaf ⟨((3043, 3476, -1460), (-476,
    -1507,
    -4580), (-3740, 3020, -605)), 3, 4, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0472 : BasePool := (.node gPool1p10_pool10_part_0470
    gPool1p10_pool10_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0473 : BasePool := (.node gPool1p10_pool10_part_0469
    gPool1p10_pool10_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0474 : BasePool := (.node gPool1p10_pool10_part_0466
    gPool1p10_pool10_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0475 : BasePool := (.node gPool1p10_pool10_part_0459
    gPool1p10_pool10_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0476 : BasePool := (.leaf ⟨((4403,
    -1904, 680), (1904, 4453, 140), (-680, 140, 4795)), 3, 4, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0477 : BasePool := (.leaf ⟨((-4165, 1720,
    -1780), (2312, 1459, -4000), (-884, -4288, -2075)), 3, 4, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0478 : BasePool := (.node gPool1p10_pool10_part_0476
    gPool1p10_pool10_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0479 : BasePool := (.leaf ⟨((-2995,
    1120, -3640), (2240, -3227, -2836), (-3080, -3436, 1477)), 3, 5, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0480 : BasePool := (.leaf ⟨((605, -1580,
    -4540), (1180, -4387, 1684), (-4660, -1316, -163)), 3, 5, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0481 : BasePool := (.node gPool1p10_pool10_part_0479
    gPool1p10_pool10_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0482 : BasePool := (.node gPool1p10_pool10_part_0478
    gPool1p10_pool10_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0483 : BasePool := (.leaf ⟨((4525, -1192, -1256), (-200,
    3131, -3692), (1720, 3500, 2875)), 3, 5, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0484 : BasePool := (.leaf ⟨((4805, -404, -472), (-620,
    -3355, -3440), (-40, 3472, -3379)), 3, 5, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0485 : BasePool := (.node gPool1p10_pool10_part_0483
    gPool1p10_pool10_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0486 : BasePool := (.leaf ⟨((-2845, 1300, -3700), (-1180,
    -4643, -724), (-3740, 476, 3043)), 3, 5, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0487 : BasePool := (.leaf ⟨((-4165, 1972, 1496), (-2420,
    -2629, -3272), (-520, -3560, 3245)), 3, 5, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0488 : BasePool := (.node gPool1p10_pool10_part_0486
    gPool1p10_pool10_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0489 : BasePool := (.node gPool1p10_pool10_part_0485
    gPool1p10_pool10_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0490 : BasePool := (.node gPool1p10_pool10_part_0482
    gPool1p10_pool10_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0491 : BasePool := (.leaf ⟨((-1445, -1564, -4352),
    (-2020,
    4315, -880), (4160, 1552, -1939)), 3, 5,
    14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0492 : BasePool := (.leaf ⟨((3475, 3104, -1328), (-2720,
    1445, -3740), (-2000, 3428, 2779)), 3, 5, 14,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0493 : BasePool := (.node gPool1p10_pool10_part_0491
    gPool1p10_pool10_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0494 : BasePool := (.leaf ⟨((-4765, 124, -868), (-620,
    2915,
    3820), (620, 3868, -2851)), 3, 5, 14,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0495 : BasePool := (.leaf ⟨((4205, -2240, -880), (640,
    -667,
    4756), (-2320, -4244, -283)), 3, 6, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0496 : BasePool := (.node gPool1p10_pool10_part_0494
    gPool1p10_pool10_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0497 : BasePool := (.node gPool1p10_pool10_part_0493
    gPool1p10_pool10_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0498 : BasePool := (.leaf ⟨((2405, -3440, 2420), (-2000,
    1517, 4144), (-3700, -3056, -667)), 3, 6,
    6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0499 : BasePool := (.leaf ⟨((1445, 4420, -1360), (-3260,
    -37, -3584), (-3280, 1984, 2963)), 3, 6, 6,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0500 : BasePool := (.node gPool1p10_pool10_part_0498
    gPool1p10_pool10_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0501 : BasePool := (.leaf ⟨((3805, 1460, 2620), (-2180,
    4253, 796), (-2060, -1804, 3997)), 3, 6, 6,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0502 : BasePool := (.leaf ⟨((3565, 2576, 2032), (-3280,
    2725, 2300), (80, -3068, 3749)), 3, 6, 8,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0503 : BasePool := (.node gPool1p10_pool10_part_0501
    gPool1p10_pool10_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0504 : BasePool := (.node gPool1p10_pool10_part_0500
    gPool1p10_pool10_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0505 : BasePool := (.node gPool1p10_pool10_part_0497
    gPool1p10_pool10_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0506 : BasePool := (.node gPool1p10_pool10_part_0490
    gPool1p10_pool10_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0507 : BasePool := (.node gPool1p10_pool10_part_0475
    gPool1p10_pool10_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0508 : BasePool := (.node gPool1p10_pool10_part_0444
    gPool1p10_pool10_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0509 : BasePool := (.node gPool1p10_pool10_part_0381
    gPool1p10_pool10_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p10_pool10_part_0510 : BasePool := (.node gPool1p10_pool10_part_0254
    gPool1p10_pool10_part_0509)

/-- Generated certificate root. -/
noncomputable def pool10 : BasePool := gPool1p10_pool10_part_0510

theorem pool10_ok : poolValid 17 19 dirs17 dirs19 pool10 = true := by
  decide +kernel

end Sun273568.Quad.Geo1
