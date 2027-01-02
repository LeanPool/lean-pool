/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable1

/-! # Quad Geo Pool1p2 -/

@[expose] public section

namespace Sun273568.Quad.Geo1
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool2` for the quad geo pool1p2 case. -/
noncomputable abbrev gPool1p2_pool2Part0000 : BasePool := (.leaf ⟨((-3105, 3510, -1230), (3630,
    2511, -1998), (-810, -2202, -4239)), 0, 6, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0001 : BasePool := (.leaf ⟨((-945, 4146, 2322), (4410,
    1647,
    -1146), (-1770, 1890, -4095)), 0, 6, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0002 : BasePool := (.node gPool1p2_pool2Part0000
    gPool1p2_pool2Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0003 : BasePool := (.leaf ⟨((-3825, 1122, 2754), (-1530,
    3105, -3390), (-2550, -3546, -2097)), 0, 6, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0004 : BasePool := (.leaf ⟨((-3475, 2720, -2000), (800,
    -2125, -4280), (-3280, -3400, 1075)), 2, 0, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0005 : BasePool := (.node gPool1p2_pool2Part0003
    gPool1p2_pool2Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0006 : BasePool := (.node gPool1p2_pool2Part0002
    gPool1p2_pool2Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0007 : BasePool := (.leaf ⟨((4195, 2020,
    1340), (2180, -4315, -320), (1060, 880, -4645)), 2, 0, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0008 : BasePool := (.leaf ⟨((-1565, 220, 4580),
    (1220, -4645, 640), (4420, 1360, 1445)), 2, 0, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0009 : BasePool := (.node gPool1p2_pool2Part0007
    gPool1p2_pool2Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0010 : BasePool := (.leaf ⟨((2275, -4220, -700),
    (4100, 1925, 1720), (-1220, -1400, 4475)), 2, 0, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0011 : BasePool := (.leaf ⟨((3995, 1580, -2240),
    (-2380, 35, -4220), (-1360, 4580, 805)), 2, 0, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0012 : BasePool := (.node gPool1p2_pool2Part0010
    gPool1p2_pool2Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0013 : BasePool := (.node gPool1p2_pool2Part0009
    gPool1p2_pool2Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0014 : BasePool := (.node gPool1p2_pool2Part0006
    gPool1p2_pool2Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0015 : BasePool := (.leaf ⟨((-4165, -1780, 1720), (2380,
    -1955, 3740), (-680, 4060, 2555)), 2, 0, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0016 : BasePool := (.leaf ⟨((3231, 2958, -2070), (-1242,
    3519,
    3090), (3390, -1530, 3105)), 0, 1, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0017 : BasePool := (.node gPool1p2_pool2Part0015
    gPool1p2_pool2Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0018 : BasePool := (.leaf ⟨((3633, -1206, -2970), (3150,
    2175,
    2970), (594, -4158, 2415)), 0, 1, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0019 : BasePool := (.leaf ⟨((-3681, 42, -3150), (-2142,
    3519,
    2550), (2310, 3330, -2655)), 0, 1, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0020 : BasePool := (.node gPool1p2_pool2Part0018
    gPool1p2_pool2Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0021 : BasePool := (.node gPool1p2_pool2Part0017
    gPool1p2_pool2Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0022 : BasePool := (.leaf ⟨((3519, -2958, -1530), (1242,
    3231,
    -3390), (3090, 2070, 3105)), 0, 1, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0023 : BasePool := (.leaf ⟨((3441, 738, -3330), (1962,
    3441,
    2790), (2790, -3330, 2145)), 0, 1, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0024 : BasePool := (.node gPool1p2_pool2Part0022
    gPool1p2_pool2Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0025 : BasePool := (.leaf ⟨((4545, 810, 1470), (-366,
    -3663,
    3150), (1638, -3066, -3375)), 0, 1, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0026 : BasePool := (.leaf ⟨((3969, -2358, 1470), (-2658,
    -3969, 810), (810, -1470, -4545)), 0, 1, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0027 : BasePool := (.node gPool1p2_pool2Part0025
    gPool1p2_pool2Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0028 : BasePool := (.node gPool1p2_pool2Part0024
    gPool1p2_pool2Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0029 : BasePool := (.node gPool1p2_pool2Part0021
    gPool1p2_pool2Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0030 : BasePool := (.node gPool1p2_pool2Part0014
    gPool1p2_pool2Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0031 : BasePool := (.leaf ⟨((-3375, 3150, 1470), (3066,
    3663,
    -810), (-1638, 366, -4545)),
    0, 1, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0032 : BasePool := (.leaf ⟨((3105, -3510, -1230), (-1794,
    -2817, 3510), (-3258, -1794, -3105)), 0,
    1, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0033 : BasePool := (.node gPool1p2_pool2Part0031
    gPool1p2_pool2Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0034 : BasePool := (.leaf ⟨((-2511, -3510, 2202), (-3630,
    3105, 810), (-1998, -1230, -4239)),
    0, 2, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0035 : BasePool := (.leaf ⟨((-3087, -2310, 2934), (-1566,
    -2655, -3738), (3390, -3330, 945)), 0, 2,
    10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0036 : BasePool := (.node gPool1p2_pool2Part0034
    gPool1p2_pool2Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0037 : BasePool := (.node gPool1p2_pool2Part0033
    gPool1p2_pool2Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0038 : BasePool := (.leaf ⟨((4113, 690, -2466), (-234,
    -4545,
    -1662), (-2550, 1530,
    -3825)), 0, 2, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0039 : BasePool := (.leaf ⟨((-3519, 2550, -2142), (-3330,
    -2655, 2310), (42, 3150,
    3681)), 0, 2, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0040 : BasePool := (.node gPool1p2_pool2Part0038
    gPool1p2_pool2Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0041 : BasePool := (.leaf ⟨((1041, 810, -4662), (-1890,
    -4305,
    -1170), (-4338,
    2070, -609)), 0, 2, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0042 : BasePool := (.leaf ⟨((-3519, 3090, -1242), (-1530,
    -3105, -3390), (-2958,
    -2070, 3231)), 0, 2, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0043 : BasePool := (.node gPool1p2_pool2Part0041
    gPool1p2_pool2Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0044 : BasePool := (.node gPool1p2_pool2Part0040
    gPool1p2_pool2Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0045 : BasePool := (.node gPool1p2_pool2Part0037
    gPool1p2_pool2Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0046 : BasePool := (.leaf ⟨((4545, -1530, 690), (-1662,
    -3825, 2466), (-234, -2550, -4113)), 0, 3, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0047 : BasePool := (.leaf ⟨((1041, -1890, -4338), (810,
    -4305,
    2070), (-4662, -1170, -609)), 0, 3, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0048 : BasePool := (.node gPool1p2_pool2Part0046
    gPool1p2_pool2Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0049 : BasePool := (.leaf ⟨((1713, -4050, -2034), (4266,
    2175, -738), (1530, -1530, 4335)), 0, 3, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0050 : BasePool := (.leaf ⟨((-3519, 2550, 2142), (-3330,
    -2655,
    -2310), (-42, -3150, 3681)), 0, 3, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0051 : BasePool := (.node gPool1p2_pool2Part0049
    gPool1p2_pool2Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0052 : BasePool := (.node gPool1p2_pool2Part0048
    gPool1p2_pool2Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0053 : BasePool := (.leaf ⟨((-255, -4770, -810),
    (-3978, -255, 2754), (-2754, 810, -3903)), 0, 3, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0054 : BasePool := (.leaf ⟨((-3825, -2970, -150),
    (-2958, 3825, -306), (306, -150, -4833)), 0, 3, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0055 : BasePool := (.node gPool1p2_pool2Part0053
    gPool1p2_pool2Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0056 : BasePool := (.leaf ⟨((-4113, 234, -2550),
    (690, -4545, -1530), (-2466, -1662, 3825)), 0, 4, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0057 : BasePool := (.leaf ⟨((4833, 306, -150), (-150,
    3825, 2970), (306, -2958, 3825)), 0, 4, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0058 : BasePool := (.node gPool1p2_pool2Part0056
    gPool1p2_pool2Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0059 : BasePool := (.node gPool1p2_pool2Part0055
    gPool1p2_pool2Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0060 : BasePool := (.node gPool1p2_pool2Part0052
    gPool1p2_pool2Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0061 : BasePool := (.node gPool1p2_pool2Part0045
    gPool1p2_pool2Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0062 : BasePool := (.node gPool1p2_pool2Part0030
    gPool1p2_pool2Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0063 : BasePool := (.leaf ⟨((4305, -1890, 1170), (-2214,
    -3873, 1890), (198, -2214, -4305)), 0, 4, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0064 : BasePool := (.leaf ⟨((2385, -630, -4170), (-2226,
    -4257, -630), (-3582, 2226, -2385)), 0, 4, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0065 : BasePool := (.node gPool1p2_pool2Part0063
    gPool1p2_pool2Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0066 : BasePool := (.leaf ⟨((3873, -2214, 1890), (-1890,
    -4305, -1170), (2214, 198, -4305)), 0, 4, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0067 : BasePool := (.leaf ⟨((-3825, -2550, 1530), (2754,
    -2097, 3390), (-1122, 3546, 3105)), 0, 4, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0068 : BasePool := (.node gPool1p2_pool2Part0066
    gPool1p2_pool2Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0069 : BasePool := (.node gPool1p2_pool2Part0065
    gPool1p2_pool2Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0070 : BasePool := (.leaf ⟨((-4095, 2550, -450), (1890,
    3519,
    2742), (1770, 2142, -3969)), 0, 5, 2,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0071 : BasePool := (.leaf ⟨((-4095, 450, 2550), (1770,
    3969,
    2142), (-1890, 2742, -3519)), 0, 5, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0072 : BasePool := (.node gPool1p2_pool2Part0070
    gPool1p2_pool2Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0073 : BasePool := (.leaf ⟨((-2655, 2310, 3330), (-3150,
    -3681, 42), (2550, -2142, 3519)), 0, 5, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0074 : BasePool := (.leaf ⟨((945, 630, -4710), (1230,
    -4671,
    -378), (-4590, -1122, -1071)), 0, 5, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0075 : BasePool := (.node gPool1p2_pool2Part0073
    gPool1p2_pool2Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0076 : BasePool := (.node gPool1p2_pool2Part0072
    gPool1p2_pool2Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0077 : BasePool := (.node gPool1p2_pool2Part0069
    gPool1p2_pool2Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0078 : BasePool := (.leaf ⟨((4335, 2142, 306), (-2070,
    4305,
    -810), (-630, 594, 4767)), 0,
    5, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0079 : BasePool := (.leaf ⟨((255, -1530, -4590), (3330,
    -3279,
    1278), (-3510, -3222, 879)), 0, 5, 14,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0080 : BasePool := (.node gPool1p2_pool2Part0078
    gPool1p2_pool2Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0081 : BasePool := (.leaf ⟨((2385, -2226, 3582), (630,
    4257,
    2226), (-4170, -630, 2385)), 0, 5, 16,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0082 : BasePool := (.leaf ⟨((3825, -1122, 2754), (1530,
    -3105,
    -3390), (2550, 3546, -2097)), 0, 5, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0083 : BasePool := (.node gPool1p2_pool2Part0081
    gPool1p2_pool2Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0084 : BasePool := (.node gPool1p2_pool2Part0080
    gPool1p2_pool2Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0085 : BasePool := (.leaf ⟨((-4545, -690, -1530), (-1530,
    3519, 2958), (690, 3258, -3519)), 0, 6,
    1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0086 : BasePool := (.leaf ⟨((-4095, 1890, -1770), (2550,
    3519,
    -2142), (450, -2742, -3969)), 0, 6, 10,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0087 : BasePool := (.node gPool1p2_pool2Part0085
    gPool1p2_pool2Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0088 : BasePool := (.leaf ⟨((-495, 2790, 3930), (690, 3951,
    -2718), (-4770, 282, -801)), 0, 6, 14,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0089 : BasePool := (.leaf ⟨((-495, -4230, -2310), (1470,
    2079,
    -4122), (4590, -1122, 1071)), 0, 6, 16,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0090 : BasePool := (.node gPool1p2_pool2Part0088
    gPool1p2_pool2Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0091 : BasePool := (.node gPool1p2_pool2Part0087
    gPool1p2_pool2Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0092 : BasePool := (.node gPool1p2_pool2Part0084
    gPool1p2_pool2Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0093 : BasePool := (.node gPool1p2_pool2Part0077
    gPool1p2_pool2Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0094 : BasePool := (.leaf ⟨((-4335, 1746, -1278), (1530,
    4497,
    954), (1530,
    450, -4575)), 0, 6, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0095 : BasePool := (.leaf ⟨((-3475, 2000, -2720), (3280,
    1075,
    -3400), (-800, -4280,
    -2125)), 2, 0, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0096 : BasePool := (.node gPool1p2_pool2Part0094
    gPool1p2_pool2Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0097 : BasePool := (.leaf ⟨((-1955, 2380, 3740), (-1780,
    -4165, 1720), (4060,
    -680, 2555)), 2, 0, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0098 : BasePool := (.leaf ⟨((4257, 2226, 630), (630, -2385,
    4170), (2226, -3582,
    -2385)), 0, 1, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0099 : BasePool := (.node gPool1p2_pool2Part0097
    gPool1p2_pool2Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0100 : BasePool := (.node gPool1p2_pool2Part0096
    gPool1p2_pool2Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0101 : BasePool := (.leaf ⟨((-4335, -1530, -1530), (2034,
    -1713, -4050),
    (738, -4266, 2175)), 0, 1, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0102 : BasePool := (.leaf ⟨((-3951, -2718, 690), (-282,
    -801,
    -4770), (2790,
    -3930, 495)), 0, 1, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0103 : BasePool := (.node gPool1p2_pool2Part0101
    gPool1p2_pool2Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0104 : BasePool := (.leaf ⟨((-2655, -990, 3930), (3846,
    -2097,
    2070), (1278,
    4254, 1935)), 0, 1, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0105 : BasePool := (.leaf ⟨((-3825, 2550, -1530), (-2754,
    -2097, 3390), (1122, 3546,
    3105)), 0, 1, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0106 : BasePool := (.node gPool1p2_pool2Part0104
    gPool1p2_pool2Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0107 : BasePool := (.node gPool1p2_pool2Part0103
    gPool1p2_pool2Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0108 : BasePool := (.node gPool1p2_pool2Part0100
    gPool1p2_pool2Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0109 : BasePool := (.leaf ⟨((-2847, -2790, 2754), (-1746,
    -2145,
    -3978), (3510, -3330, 255)), 0, 2, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0110 : BasePool := (.leaf ⟨((-1935, -1530, 4170), (-1902,
    -3825,
    -2286), (4014, -2550, 927)), 0, 2, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0111 : BasePool := (.node gPool1p2_pool2Part0109
    gPool1p2_pool2Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0112 : BasePool := (.leaf ⟨((1473, -4590, -486), (-2214,
    -255,
    -4302), (4050, 1530, -2175)), 0, 2, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0113 : BasePool := (.leaf ⟨((-1983, 4410, 306), (-3906,
    -1905,
    2142),
    (2070, 630, 4335)), 0, 2, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0114 : BasePool := (.node gPool1p2_pool2Part0112
    gPool1p2_pool2Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0115 : BasePool := (.node gPool1p2_pool2Part0111
    gPool1p2_pool2Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0116 : BasePool := (.leaf ⟨((-3663, 810, 3066), (-366,
    4545,
    -1638), (-3150, -1470, -3375)), 0, 2, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0117 : BasePool := (.leaf ⟨((3441, 2790, -1962), (3330,
    -2145,
    2790), (738, -3330, -3441)), 0, 2, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0118 : BasePool := (.node gPool1p2_pool2Part0116
    gPool1p2_pool2Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0119 : BasePool := (.leaf ⟨((2145, -4230, -990), (-4338,
    -2145, -234), (-234, 990, -4737)), 0, 2, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0120 : BasePool := (.leaf ⟨((4671, -630, 1122), (1230, 945,
    -4590), (378, 4710, 1071)), 0, 3, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0121 : BasePool := (.node gPool1p2_pool2Part0119
    gPool1p2_pool2Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0122 : BasePool := (.node gPool1p2_pool2Part0118
    gPool1p2_pool2Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0123 : BasePool := (.node gPool1p2_pool2Part0115
    gPool1p2_pool2Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0124 : BasePool := (.node gPool1p2_pool2Part0108
    gPool1p2_pool2Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0125 : BasePool := (.node gPool1p2_pool2Part0093
    gPool1p2_pool2Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0126 : BasePool := (.node gPool1p2_pool2Part0062
    gPool1p2_pool2Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0127 : BasePool := (.leaf ⟨((-2385, 1530, 3930), (-2958,
    -3825, -306), (3006, -2550, 2817)), 0, 3, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0128 : BasePool := (.leaf ⟨((4305, 2070, 810), (-2142,
    4335,
    306), (-594, -630, 4767)), 0, 3, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0129 : BasePool := (.node gPool1p2_pool2Part0127
    gPool1p2_pool2Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0130 : BasePool := (.leaf ⟨((63, -4710, -1134), (2466,
    -945,
    4062), (-4170, -630, 2385)), 0, 3, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0131 : BasePool := (.leaf ⟨((-3231,
    2958, 2070), (1242, 3519, -3090), (-3390, -1530, -3105)), 0, 4, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0132 : BasePool := (.node gPool1p2_pool2Part0130
    gPool1p2_pool2Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0133 : BasePool := (.node gPool1p2_pool2Part0129
    gPool1p2_pool2Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0134 : BasePool := (.leaf ⟨((3105, -3390, 1530), (-3546,
    -2097, 2550), (-1122, -2754, -3825)), 0, 4, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0135 : BasePool := (.leaf ⟨((2529, 1278, -3930), (822,
    -4671,
    -990), (-4050, -150, -2655)), 0, 4, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0136 : BasePool := (.node gPool1p2_pool2Part0134
    gPool1p2_pool2Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0137 : BasePool := (.leaf ⟨((-2655, -2310, 3330), (1566,
    3087,
    3390), (-3738, 2934, -945)), 0, 4, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0138 : BasePool := (.leaf ⟨((2145,
    990, -4230), (234, -4737, -990), (-4338, 234, -2145)), 0, 4, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0139 : BasePool := (.node gPool1p2_pool2Part0137
    gPool1p2_pool2Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0140 : BasePool := (.node gPool1p2_pool2Part0136
    gPool1p2_pool2Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0141 : BasePool := (.node gPool1p2_pool2Part0133
    gPool1p2_pool2Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0142 : BasePool := (.leaf ⟨((945, 714, -4698), (4590,
    -1377,
    714), (-1230, -4590, -945)), 0, 5, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0143 : BasePool := (.leaf ⟨((-4305, -2142, 594), (2070,
    -4335,
    -630), (810, -306, 4767)), 0, 5, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0144 : BasePool := (.node gPool1p2_pool2Part0142
    gPool1p2_pool2Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0145 : BasePool := (.leaf ⟨((945, -4062, -2466), (630,
    -2385,
    4170), (-4710, -1134, 63)), 0, 5, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0146 : BasePool := (.leaf ⟨((-4095,
    -450, -2550), (2310, 1521, -3978), (1170, -4578, -1071)), 0, 6, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0147 : BasePool := (.node gPool1p2_pool2Part0145
    gPool1p2_pool2Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0148 : BasePool := (.node gPool1p2_pool2Part0144
    gPool1p2_pool2Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0149 : BasePool := (.leaf ⟨((3105, 1530, -3390), (3090,
    -3519,
    1242), (-2070, -2958, -3231)), 0, 6, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0150 : BasePool := (.leaf ⟨((-2655, -2550, 3150), (3150,
    1071,
    3522), (-2550, 3978, 1071)), 0, 6, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0151 : BasePool := (.node gPool1p2_pool2Part0149
    gPool1p2_pool2Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0152 : BasePool := (.leaf ⟨((4545, -366, 1638), (810,
    -3663,
    -3066), (1470, 3150, -3375)), 0, 6, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0153 : BasePool := (.leaf ⟨((-255,
    810, 4770), (-4590, -1551, 18), (1530, -4518, 849)), 0, 6, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0154 : BasePool := (.node gPool1p2_pool2Part0152
    gPool1p2_pool2Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0155 : BasePool := (.node gPool1p2_pool2Part0151
    gPool1p2_pool2Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0156 : BasePool := (.node gPool1p2_pool2Part0148
    gPool1p2_pool2Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0157 : BasePool := (.node gPool1p2_pool2Part0141
    gPool1p2_pool2Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0158 : BasePool := (.leaf ⟨((1885, -620, -4420), (-3980,
    -2405, -1360), (-2020, 4160, -1445)), 2, 0, 4,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0159 : BasePool := (.leaf ⟨((2765, -680, -3920), (-3880,
    595,
    -2840), (880, 4760, -205)), 4, 0, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0160 : BasePool := (.node gPool1p2_pool2Part0158
    gPool1p2_pool2Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0161 : BasePool := (.leaf ⟨((1983, -306, -4410), (-2070,
    -4335, -630), (-3906, 2142, -1905)), 0, 1, 3,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0162 : BasePool := (.leaf ⟨((-2079, -1122, 4230), (4122,
    1071,
    2310), (-1470, 4590, 495)), 0, 1, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0163 : BasePool := (.node gPool1p2_pool2Part0161
    gPool1p2_pool2Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0164 : BasePool := (.node gPool1p2_pool2Part0160
    gPool1p2_pool2Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0165 : BasePool := (.leaf ⟨((2961, -3330, -1902), (-1770,
    945,
    -4410), (3402, 3390, -639)), 0, 2,
    5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0166 : BasePool := (.leaf ⟨((-4767, 630, 594), (306, 4335,
    -2142), (-810, -2070, -4305)), 0, 2, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0167 : BasePool := (.node gPool1p2_pool2Part0165
    gPool1p2_pool2Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0168 : BasePool := (.leaf ⟨((3969, 1470, -2358), (810,
    -4545,
    -1470), (-2658, 810, -3969)), 0, 2, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0169 : BasePool := (.leaf ⟨((2097, -3390, 2754), (3546,
    3105,
    1122), (-2550, 1530, 3825)), 0, 3, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0170 : BasePool := (.node gPool1p2_pool2Part0168
    gPool1p2_pool2Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0171 : BasePool := (.node gPool1p2_pool2Part0167
    gPool1p2_pool2Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0172 : BasePool := (.node gPool1p2_pool2Part0164
    gPool1p2_pool2Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0173 : BasePool := (.leaf ⟨((-3375, 714, -3402), (3150,
    -1377,
    -3414), (-1470, -4590, 495)),
    0, 6, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0174 : BasePool := (.leaf ⟨((-4095, -2322, 1146), (-1770,
    945,
    -4410), (1890, -4146, -1647)), 0, 6,
    5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0175 : BasePool := (.node gPool1p2_pool2Part0173
    gPool1p2_pool2Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0176 : BasePool := (.leaf ⟨((-4795, 140, 680), (692, 581,
    4760), (56, 4808, -595)), 1, 1, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0177 : BasePool := (.leaf ⟨((4667, 1256, -340), (856,
    -3917,
    -2720), (-980, 2560, -3995)), 1, 1, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0178 : BasePool := (.node gPool1p2_pool2Part0176
    gPool1p2_pool2Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0179 : BasePool := (.node gPool1p2_pool2Part0175
    gPool1p2_pool2Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0180 : BasePool := (.leaf ⟨((-3035, 2620, -2720), (-68,
    3451,
    3400), (3776, 2168, -2125)), 1, 1, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0181 : BasePool := (.leaf ⟨((-4205, -2240, 880), (2048,
    -4261,
    -1060), (1264, -548, 4645)), 1, 1, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0182 : BasePool := (.node gPool1p2_pool2Part0180
    gPool1p2_pool2Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0183 : BasePool := (.leaf ⟨((2765, -880, -3880), (1808,
    -3931,
    2180), (-3544, -2692, -1915)), 1, 1, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0184 : BasePool := (.leaf ⟨((739, -4748, -620), (2980, -35,
    3820), (-3748, -964, 2915)), 1, 1, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0185 : BasePool := (.node gPool1p2_pool2Part0183
    gPool1p2_pool2Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0186 : BasePool := (.node gPool1p2_pool2Part0182
    gPool1p2_pool2Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0187 : BasePool := (.node gPool1p2_pool2Part0179
    gPool1p2_pool2Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0188 : BasePool := (.node gPool1p2_pool2Part0172
    gPool1p2_pool2Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0189 : BasePool := (.node gPool1p2_pool2Part0157
    gPool1p2_pool2Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0190 : BasePool := (.leaf ⟨((-2125, -3400, 2720), (-1928,
    -1979, -3980),
    (3904, -2828, -485)), 1, 1, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0191 : BasePool := (.leaf ⟨((-4435, 920, -1720), (-712,
    -4741,
    -700), (-1816,
    -388, 4475)), 1, 1, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0192 : BasePool := (.node gPool1p2_pool2Part0190
    gPool1p2_pool2Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0193 : BasePool := (.leaf ⟨((-35, -1580, -4580), (-1948,
    -4189, 1460),
    (-4436, 1852, -605)), 1, 1, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0194 : BasePool := (.leaf ⟨((-3475, 2720, 2000), (2144,
    3995,
    -1708), (-2608,
    -340, -4069)), 1, 2, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0195 : BasePool := (.node gPool1p2_pool2Part0193
    gPool1p2_pool2Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0196 : BasePool := (.node gPool1p2_pool2Part0192
    gPool1p2_pool2Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0197 : BasePool := (.leaf ⟨((-4573, -340, -1564), (-1220,
    3805,
    2740), (1036, 2980, -3677)), 1, 2, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0198 : BasePool := (.leaf ⟨((-35, 2980, 3820), (-404, 3805,
    -2972),
    (-4828, -340, 221)), 1, 2, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0199 : BasePool := (.node gPool1p2_pool2Part0197
    gPool1p2_pool2Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0200 : BasePool := (.leaf ⟨((-4091, -200, -2588), (2488,
    1075,
    -4016),
    (740, -4720, -805)), 1, 2, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0201 : BasePool := (.leaf ⟨((-2363, 340, 4216), (-3820,
    -2245,
    -1960), (1816,
    -4280, 1363)), 1, 2, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0202 : BasePool := (.node gPool1p2_pool2Part0200
    gPool1p2_pool2Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0203 : BasePool := (.node gPool1p2_pool2Part0199
    gPool1p2_pool2Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0204 : BasePool := (.node gPool1p2_pool2Part0196
    gPool1p2_pool2Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0205 : BasePool := (.leaf ⟨((-1075, 4280, 2000), (-584,
    1915, -4412), (-4688, -1220, 91)), 1, 2, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0206 : BasePool := (.leaf ⟨((-1445, 880, 4540), (4624, 205,
    1432), (68, 4760, -901)), 1, 2, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0207 : BasePool := (.node gPool1p2_pool2Part0205
    gPool1p2_pool2Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0208 : BasePool := (.leaf ⟨((-1939, -880, 4352), (1552,
    4315,
    1564), (-4160, 2020, -1445)), 1, 3, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0209 : BasePool := (.leaf ⟨((-3323, 3160, 1564), (1400,
    3155,
    -3400),
    (-3236, -1880, -3077)), 1, 3, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0210 : BasePool := (.node gPool1p2_pool2Part0208
    gPool1p2_pool2Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0211 : BasePool := (.node gPool1p2_pool2Part0207
    gPool1p2_pool2Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0212 : BasePool := (.leaf ⟨((3485, -2380, -2380), (-3164,
    -3485, -1148), (-1148, 2380, -4061)), 1, 3, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0213 : BasePool := (.leaf ⟨((-3475, -3280, 800), (-976,
    2075,
    4268), (-3232, 2900, -2149)), 1, 3, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0214 : BasePool := (.node gPool1p2_pool2Part0212
    gPool1p2_pool2Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0215 : BasePool := (.leaf ⟨((-4699, 800, -868), (32, -3475,
    -3376), (-1180, -3280, 3365)), 1, 3, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0216 : BasePool := (.leaf ⟨((2501, 2900, -2968), (-2132,
    -2075,
    -3824), (-3560, 3280, 205)), 1, 3, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0217 : BasePool := (.node gPool1p2_pool2Part0215
    gPool1p2_pool2Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0218 : BasePool := (.node gPool1p2_pool2Part0214
    gPool1p2_pool2Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0219 : BasePool := (.node gPool1p2_pool2Part0211
    gPool1p2_pool2Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0220 : BasePool := (.node gPool1p2_pool2Part0204
    gPool1p2_pool2Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0221 : BasePool := (.leaf ⟨((1699, 220,
    -4532), (4268, 1565, 1676), (1540, -4580, 355)), 1, 3, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0222 : BasePool := (.leaf ⟨((-1075, 4280, 2000),
    (-4664, -635, -1148), (-752, -2180, 4261)), 1, 3, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0223 : BasePool := (.node gPool1p2_pool2Part0221
    gPool1p2_pool2Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0224 : BasePool := (.leaf ⟨((-4091, -740,
    2488), (-2588, 805, -4016), (200, -4720, -1075)), 1, 3, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0225 : BasePool := (.leaf ⟨((-4403, -2000,
    -296), (1360, -2405, -3980), (1496, -3700, 2747)), 1, 3, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0226 : BasePool := (.node gPool1p2_pool2Part0224
    gPool1p2_pool2Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0227 : BasePool := (.node gPool1p2_pool2Part0223
    gPool1p2_pool2Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0228 : BasePool := (.leaf ⟨((187, -1460, -4616), (2380,
    -3995,
    1360), (-4216, -2320, 563)), 1, 3, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0229 : BasePool := (.leaf ⟨((-3077, 220, 3736), (-3740, -5,
    -3080), (-136, -4840, 173)), 1, 3, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0230 : BasePool := (.node gPool1p2_pool2Part0228
    gPool1p2_pool2Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0231 : BasePool := (.leaf ⟨((2611, -3848, 1360), (520,
    1915,
    4420), (-4048, -2236, 1445)), 1, 4, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0232 : BasePool := (.leaf ⟨((2363,
    2516, -3400), (1684, 3013, 3400), (3880, -2840, 595)), 1, 4, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0233 : BasePool := (.node gPool1p2_pool2Part0231
    gPool1p2_pool2Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0234 : BasePool := (.node gPool1p2_pool2Part0230
    gPool1p2_pool2Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0235 : BasePool := (.node gPool1p2_pool2Part0227
    gPool1p2_pool2Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0236 : BasePool := (.leaf ⟨((-3875, -2300, 1780), (2188,
    -4259, -740), (1916, 212, 4445)), 1, 4, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0237 : BasePool := (.leaf ⟨((-2075, -884, 4288), (1780,
    4165,
    1720), (-4000, 2312, -1459)), 1, 5, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0238 : BasePool := (.node gPool1p2_pool2Part0236
    gPool1p2_pool2Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0239 : BasePool := (.leaf ⟨((3565, -1904, -2672), (80,
    3995,
    -2740), (3280, 1972, 2971)), 1, 5, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0240 : BasePool := (.leaf ⟨((4645,
    592, -1244), (1360, -2669, 3808), (-220, -4000, -2725)), 1, 5, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0241 : BasePool := (.node gPool1p2_pool2Part0239
    gPool1p2_pool2Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0242 : BasePool := (.node gPool1p2_pool2Part0238
    gPool1p2_pool2Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0243 : BasePool := (.leaf ⟨((1565, -2572, -3796), (4420,
    -221,
    1972), (-1220, -4100, 2275)), 1, 5, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0244 : BasePool := (.leaf ⟨((-1075, 2672, 3896), (-4400,
    -2021, 172), (1720, -3500, 2875)), 1, 5, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0245 : BasePool := (.node gPool1p2_pool2Part0243
    gPool1p2_pool2Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0246 : BasePool := (.leaf ⟨((2725, -128, -4004), (4000,
    -179,
    2728), (-220, -4840, 5)), 1, 5, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0247 : BasePool := (.leaf ⟨((-4195,
    812, -2284), (1060, -3491, -3188), (-2180, -3260, 2845)), 1, 5, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0248 : BasePool := (.node gPool1p2_pool2Part0246
    gPool1p2_pool2Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0249 : BasePool := (.node gPool1p2_pool2Part0245
    gPool1p2_pool2Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0250 : BasePool := (.node gPool1p2_pool2Part0242
    gPool1p2_pool2Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0251 : BasePool := (.node gPool1p2_pool2Part0235
    gPool1p2_pool2Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0252 : BasePool := (.node gPool1p2_pool2Part0220
    gPool1p2_pool2Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0253 : BasePool := (.node gPool1p2_pool2Part0189
    gPool1p2_pool2Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0254 : BasePool := (.node gPool1p2_pool2Part0126
    gPool1p2_pool2Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0255 : BasePool := (.leaf ⟨((485, -4816, 212), (80, -205,
    -4840), (4820, 488,
    59)), 1, 5, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0256 : BasePool := (.leaf ⟨((-1885, 2156, 3908), (-2020,
    -4195, 1340), (3980, -1108, 2531)),
    1, 5, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0257 : BasePool := (.node gPool1p2_pool2Part0255
    gPool1p2_pool2Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0258 : BasePool := (.leaf ⟨((4165, -2456, -308), (-680,
    -1715,
    4480), (-2380, -3808,
    -1819)), 1, 5, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0259 : BasePool := (.leaf ⟨((4435, 1768, -824), (520, 901,
    4732), (1880, -4420, 635)), 1,
    6, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0260 : BasePool := (.node gPool1p2_pool2Part0258
    gPool1p2_pool2Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0261 : BasePool := (.node gPool1p2_pool2Part0257
    gPool1p2_pool2Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0262 : BasePool := (.leaf ⟨((1445, 68, -4624), (4540, 901,
    1432), (880, -4760, 205)),
    1, 6, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0263 : BasePool := (.leaf ⟨((-925, 4676, -868), (3220, -35,
    -3620), (-3500, -1268, -3101)), 1, 6,
    6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0264 : BasePool := (.node gPool1p2_pool2Part0262
    gPool1p2_pool2Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0265 : BasePool := (.leaf ⟨((2125, -4352, 136), (800, 539,
    4748), (-4280, -2060, 955)), 1, 6, 6,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0266 : BasePool := (.leaf ⟨((-3875, -1916, 2188), (-1780,
    4445, 740), (-2300, -212, -4259)), 1, 6, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0267 : BasePool := (.node gPool1p2_pool2Part0265
    gPool1p2_pool2Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0268 : BasePool := (.node gPool1p2_pool2Part0264
    gPool1p2_pool2Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0269 : BasePool := (.node gPool1p2_pool2Part0261
    gPool1p2_pool2Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0270 : BasePool := (.leaf ⟨((-4475, 388, 1816), (-700,
    -4741,
    -712), (1720, -920, 4435)), 1,
    6, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0271 : BasePool := (.leaf ⟨((-2885, 3892, -56), (-2380,
    -1819,
    -3808), (-3080, -2240, 2995)), 1, 6,
    10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0272 : BasePool := (.node gPool1p2_pool2Part0270
    gPool1p2_pool2Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0273 : BasePool := (.leaf ⟨((2555, -4024, -868), (680,
    -595,
    4760), (-4060, -2632, 251)), 1, 6,
    11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0274 : BasePool := (.leaf ⟨((595, -680, -4760), (-1400,
    -4613,
    484), (-4600, 1316, -763)), 1, 6, 11,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0275 : BasePool := (.node gPool1p2_pool2Part0273
    gPool1p2_pool2Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0276 : BasePool := (.node gPool1p2_pool2Part0272
    gPool1p2_pool2Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0277 : BasePool := (.leaf ⟨((4475, 956, 1592), (-1220,
    4645,
    640), (-1400, -992, 4531)), 1,
    6, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0278 : BasePool := (.leaf ⟨((-595, 4520, 1640), (3400,
    -773,
    3364), (3400, 1564, -3077)), 1, 6, 17,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0279 : BasePool := (.node gPool1p2_pool2Part0277
    gPool1p2_pool2Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0280 : BasePool := (.leaf ⟨((-1955, 4420, 340), (-2380,
    -733,
    -4156), (-3740, -1844, 2467)), 1, 6,
    18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0281 : BasePool := (.leaf ⟨((-1955, 1780, 4060), (-4420,
    -1123, -1636), (340, -4364, 2077)), 1, 6, 18,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0282 : BasePool := (.node gPool1p2_pool2Part0280
    gPool1p2_pool2Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0283 : BasePool := (.node gPool1p2_pool2Part0279
    gPool1p2_pool2Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0284 : BasePool := (.node gPool1p2_pool2Part0276
    gPool1p2_pool2Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0285 : BasePool := (.node gPool1p2_pool2Part0269
    gPool1p2_pool2Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0286 : BasePool := (.leaf ⟨((-2011, 4352, 700), (-4000,
    -2125,
    1720), (1852,
    136, 4475)), 2, 1, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0287 : BasePool := (.leaf ⟨((-2587, 884, 4000), (4084, 187,
    2600), (320, 4760, -845)),
    2, 1, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0288 : BasePool := (.node gPool1p2_pool2Part0286
    gPool1p2_pool2Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0289 : BasePool := (.leaf ⟨((3181, 2608, -2560), (-1360,
    3995,
    2380), (3392, -844, 3355)),
    2, 1, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0290 : BasePool := (.leaf ⟨((-2915, -3020, 2420), (3428,
    -3421, -140), (1796, 1628, 4195)), 2, 1, 5,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0291 : BasePool := (.node gPool1p2_pool2Part0289
    gPool1p2_pool2Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0292 : BasePool := (.node gPool1p2_pool2Part0288
    gPool1p2_pool2Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0293 : BasePool := (.leaf ⟨((-3995, 340, 2720), (-1708,
    -4069,
    -2000), (2144, -2608, 3475)),
    2, 1, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0294 : BasePool := (.leaf ⟨((-851, 3832, 2840), (-2200,
    -2875,
    3220), (4232, -724, 2245)), 2, 1,
    10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0295 : BasePool := (.node gPool1p2_pool2Part0293
    gPool1p2_pool2Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0296 : BasePool := (.leaf ⟨((4133, 2144, -1340), (2144,
    -4333,
    -320), (-1340, -320, -4645)), 2,
    1, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0297 : BasePool := (.leaf ⟨((2875, -3500, -1720), (-3692,
    -3131, 200), (-1256, 1192, -4525)), 2, 1,
    12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0298 : BasePool := (.node gPool1p2_pool2Part0296
    gPool1p2_pool2Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0299 : BasePool := (.node gPool1p2_pool2Part0295
    gPool1p2_pool2Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0300 : BasePool := (.node gPool1p2_pool2Part0292
    gPool1p2_pool2Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0301 : BasePool := (.leaf ⟨((-2555, 1960, 3620), (4088,
    1709,
    1960), (-484,
    4088, -2555)), 2, 1, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0302 : BasePool := (.leaf ⟨((173, -3736, -3080), (-136,
    3077,
    -3740), (4840, 220,
    5)), 2, 1, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0303 : BasePool := (.node gPool1p2_pool2Part0301
    gPool1p2_pool2Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0304 : BasePool := (.leaf ⟨((3043, -3476, 1460), (476,
    -1507,
    -4580), (3740, 3020,
    -605)), 2, 1, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0305 : BasePool := (.leaf ⟨((4403, 1904, -680), (-1904,
    4453,
    140), (680, 140, 4795)), 2,
    1, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0306 : BasePool := (.node gPool1p2_pool2Part0304
    gPool1p2_pool2Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0307 : BasePool := (.node gPool1p2_pool2Part0303
    gPool1p2_pool2Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0308 : BasePool := (.leaf ⟨((-4165, -1720, 1780), (-2312,
    1459, -4000), (884, -4288,
    -2075)), 2, 1, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0309 : BasePool := (.leaf ⟨((-635, -1880, -4420), (-824,
    4435,
    -1768), (4732, 520,
    -901)), 2, 3, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0310 : BasePool := (.node gPool1p2_pool2Part0308
    gPool1p2_pool2Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0311 : BasePool := (.leaf ⟨((2885, -2380, -3080), (1036,
    4165,
    -2248), (3752, 680,
    2989)), 2, 3, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0312 : BasePool := (.leaf ⟨((3869, -220, 2908), (308, 4835,
    -44), (-2900, 220, 3875)), 2,
    3, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0313 : BasePool := (.node gPool1p2_pool2Part0311
    gPool1p2_pool2Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0314 : BasePool := (.node gPool1p2_pool2Part0310
    gPool1p2_pool2Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0315 : BasePool := (.node gPool1p2_pool2Part0307
    gPool1p2_pool2Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0316 : BasePool := (.node gPool1p2_pool2Part0300
    gPool1p2_pool2Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0317 : BasePool := (.node gPool1p2_pool2Part0285
    gPool1p2_pool2Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0318 : BasePool := (.leaf ⟨((-3475, -3280, -800), (3376,
    -3365, -868), (32, -1180, 4699)), 2, 3, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0319 : BasePool := (.leaf ⟨((-4475, 1720, -700), (-136,
    -2125,
    -4352), (-1852, -4000, 2011)), 2, 3, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0320 : BasePool := (.node gPool1p2_pool2Part0318
    gPool1p2_pool2Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0321 : BasePool := (.leaf ⟨((-1939, 4160, 1552), (-4352,
    -1445, -1564), (-880, -2020, 4315)), 2, 3, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0322 : BasePool := (.leaf ⟨((3245, -520, -3560), (1496,
    -4165,
    1972), (-3272, -2420, -2629)), 2, 3, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0323 : BasePool := (.node gPool1p2_pool2Part0321
    gPool1p2_pool2Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0324 : BasePool := (.node gPool1p2_pool2Part0320
    gPool1p2_pool2Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0325 : BasePool := (.leaf ⟨((-4573, -340, 1564),
    (-1540, -355, -4580), (436, -4820, 227)), 2, 3, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0326 : BasePool := (.leaf ⟨((-2725, -220, 4000), (4004,
    5, 2728), (-128, 4840, 179)), 2, 3, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0327 : BasePool := (.node gPool1p2_pool2Part0325
    gPool1p2_pool2Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0328 : BasePool := (.leaf ⟨((3293, -1780, 3076), (740,
    4445,
    1780), (-3476, -740, 3293)), 2, 3, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0329 : BasePool := (.leaf ⟨((-3491, 1060, 3188), (812,
    -4195,
    2284),
    (3260, 2180, 2845)), 2, 3, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0330 : BasePool := (.node gPool1p2_pool2Part0328
    gPool1p2_pool2Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0331 : BasePool := (.node gPool1p2_pool2Part0327
    gPool1p2_pool2Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0332 : BasePool := (.node gPool1p2_pool2Part0324
    gPool1p2_pool2Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0333 : BasePool := (.leaf ⟨((4645, 880, -1060),
    (-1264, 4205, -2048), (548, 2240, 4261)), 2, 3, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0334 : BasePool := (.leaf ⟨((4133, 1340, -2144), (-1340,
    4645, 320), (2144, 320, 4333)), 2, 3, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0335 : BasePool := (.node gPool1p2_pool2Part0333
    gPool1p2_pool2Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0336 : BasePool := (.leaf ⟨((-3035, 2980, -2320), (604,
    -2555, -4072), (-3728, -2840, 1229)), 2, 3, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0337 : BasePool := (.leaf ⟨((-3485, 3220, 980), (476, -925,
    4732), (3332, 3500, 349)), 2, 3, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0338 : BasePool := (.node gPool1p2_pool2Part0336
    gPool1p2_pool2Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0339 : BasePool := (.node gPool1p2_pool2Part0335
    gPool1p2_pool2Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0340 : BasePool := (.leaf ⟨((4403, 680, -1904), (680,
    -4795, -140), (-1904, -140, -4453)), 2, 3, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0341 : BasePool := (.leaf ⟨((3365, 2180, -2720), (3332,
    -901,
    3400), (1024, -4232, -2125)), 2, 4, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0342 : BasePool := (.node gPool1p2_pool2Part0340
    gPool1p2_pool2Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0343 : BasePool := (.leaf ⟨((-4805, 40, 620), (472, 3379,
    3440), (-404, 3472, -3355)), 2, 4, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0344 : BasePool := (.leaf ⟨((-2875, 3500, 1720), (172,
    -2021,
    4400),
    (3896, 2672, 1075)), 2, 4, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0345 : BasePool := (.node gPool1p2_pool2Part0343
    gPool1p2_pool2Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0346 : BasePool := (.node gPool1p2_pool2Part0342
    gPool1p2_pool2Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0347 : BasePool := (.node gPool1p2_pool2Part0339
    gPool1p2_pool2Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0348 : BasePool := (.node gPool1p2_pool2Part0332
    gPool1p2_pool2Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0349 : BasePool := (.leaf ⟨((1573, 2236,
    -4000), (-964, -3973, -2600), (-4480, 1640, -845)), 2, 4, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0350 : BasePool := (.leaf ⟨((-3877, -2464,
    1540), (2464, -1427, 3920), (-1540, 3920, 2395)), 2, 4, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0351 : BasePool := (.node gPool1p2_pool2Part0349
    gPool1p2_pool2Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0352 : BasePool := (.leaf ⟨((4091, 2012,
    -1640), (1180, 1285, 4520), (2312, -4216, 595)), 2, 4, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0353 : BasePool := (.leaf ⟨((-3245, 3160, -1720),
    (-2552, -389, 4100), (2536, 3652, 1925)), 2, 4, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0354 : BasePool := (.node gPool1p2_pool2Part0352
    gPool1p2_pool2Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0355 : BasePool := (.node gPool1p2_pool2Part0351
    gPool1p2_pool2Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0356 : BasePool := (.leaf ⟨((-1115,
    1120, 4580), (-4448, -1811, -640), (1564, -4352, 1445)), 2, 4, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0357 : BasePool := (.leaf ⟨((-3869, -308,
    2900), (-220, 4835, 220), (-2908, 44, -3875)), 2, 4, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0358 : BasePool := (.node gPool1p2_pool2Part0356
    gPool1p2_pool2Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0359 : BasePool := (.leaf ⟨((-4315, -880,
    2020), (-1552, -1939, -4160), (1564, -4352, 1445)), 2, 4, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0360 : BasePool := (.leaf ⟨((187, 3784, 3020),
    (-4216, 1613, -1760), (-2380, -2560, 3355)), 2, 4, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0361 : BasePool := (.node gPool1p2_pool2Part0359
    gPool1p2_pool2Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0362 : BasePool := (.node gPool1p2_pool2Part0358
    gPool1p2_pool2Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0363 : BasePool := (.node gPool1p2_pool2Part0355
    gPool1p2_pool2Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0364 : BasePool := (.leaf ⟨((4573, 436, -1540), (-1564,
    227,
    -4580), (-340, 4820, 355)), 2, 4, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0365 : BasePool := (.leaf ⟨((-731,
    4708, -880), (-3740, -5, 3080), (2992, 1144, 3635)), 2, 4, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0366 : BasePool := (.node gPool1p2_pool2Part0364
    gPool1p2_pool2Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0367 : BasePool := (.leaf ⟨((4805,
    404, 472), (620, -3355, -3440), (40, 3472, -3379)), 2, 5, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0368 : BasePool := (.leaf ⟨((4525, 1192, 1256),
    (200, 3131, -3692), (-1720, 3500, 2875)), 2, 5, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0369 : BasePool := (.node gPool1p2_pool2Part0367
    gPool1p2_pool2Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0370 : BasePool := (.node gPool1p2_pool2Part0366
    gPool1p2_pool2Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0371 : BasePool := (.leaf ⟨((605, 1580,
    4540), (-1180, -4387, 1684), (4660, -1316, -163)), 2, 5, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0372 : BasePool := (.leaf ⟨((-2995, -1120, 3640),
    (-2240, -3227, -2836), (3080, -3436, 1477)), 2, 5, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0373 : BasePool := (.node gPool1p2_pool2Part0371
    gPool1p2_pool2Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0374 : BasePool := (.leaf ⟨((3475, -3104,
    1328), (2720, 1445, -3740), (2000, 3428, 2779)), 2, 5, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0375 : BasePool := (.leaf ⟨((-1445, 1564, 4352),
    (2020, 4315, -880), (-4160, 1552, -1939)), 2, 5, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0376 : BasePool := (.node gPool1p2_pool2Part0374
    gPool1p2_pool2Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0377 : BasePool := (.node gPool1p2_pool2Part0373
    gPool1p2_pool2Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0378 : BasePool := (.node gPool1p2_pool2Part0370
    gPool1p2_pool2Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0379 : BasePool := (.node gPool1p2_pool2Part0363
    gPool1p2_pool2Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0380 : BasePool := (.node gPool1p2_pool2Part0348
    gPool1p2_pool2Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0381 : BasePool := (.node gPool1p2_pool2Part0317
    gPool1p2_pool2Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0382 : BasePool := (.leaf ⟨((-4165, -1972, -1496), (2420,
    -2629, -3272), (520, -3560, 3245)), 2, 5,
    11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0383 : BasePool := (.leaf ⟨((-4765, -124, 868), (620, 2915,
    3820), (-620, 3868, -2851)), 2, 5, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0384 : BasePool := (.node gPool1p2_pool2Part0382
    gPool1p2_pool2Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0385 : BasePool := (.leaf ⟨((-2845, -1300, 3700), (1180,
    -4643, -724), (3740, 476, 3043)), 2, 5, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0386 : BasePool := (.leaf ⟨((3565, -2576, -2032), (3280,
    2725,
    2300), (-80, -3068, 3749)), 2, 6, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0387 : BasePool := (.node gPool1p2_pool2Part0385
    gPool1p2_pool2Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0388 : BasePool := (.node gPool1p2_pool2Part0384
    gPool1p2_pool2Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0389 : BasePool := (.leaf ⟨((2245, -872, -4204), (1960,
    4429,
    128), (3820, -1760, 2405)), 2, 6, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0390 : BasePool := (.leaf ⟨((2405, 3440, -2420), (2000,
    1517,
    4144), (3700, -3056, -667)), 2, 6, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0391 : BasePool := (.node gPool1p2_pool2Part0389
    gPool1p2_pool2Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0392 : BasePool := (.leaf ⟨((3805, -1460, -2620), (2180,
    4253,
    796), (2060, -1804, 3997)), 2, 6, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0393 : BasePool := (.leaf ⟨((1445, -4420, 1360), (3260,
    -37,
    -3584), (3280, 1984, 2963)), 2, 6, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0394 : BasePool := (.node gPool1p2_pool2Part0392
    gPool1p2_pool2Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0395 : BasePool := (.node gPool1p2_pool2Part0391
    gPool1p2_pool2Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0396 : BasePool := (.node gPool1p2_pool2Part0388
    gPool1p2_pool2Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0397 : BasePool := (.leaf ⟨((4205, 2240, 880), (-640, -667,
    4756), (2320, -4244, -283)), 2, 6, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0398 : BasePool := (.leaf ⟨((2245, 2296, -3628), (1880,
    3155,
    3160), (3860, -2872, 571)), 2, 6, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0399 : BasePool := (.node gPool1p2_pool2Part0397
    gPool1p2_pool2Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0400 : BasePool := (.leaf ⟨((205, -3824, -2968), (-3280,
    2075,
    -2900), (3560, 2132, -2501)), 2, 6, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0401 : BasePool := (.leaf ⟨((4445, 212, -1916), (740, 4259,
    2188), (1780, -2300, 3875)), 2, 6, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0402 : BasePool := (.node gPool1p2_pool2Part0400
    gPool1p2_pool2Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0403 : BasePool := (.node gPool1p2_pool2Part0399
    gPool1p2_pool2Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0404 : BasePool := (.leaf ⟨((2405, 620, -4160), (-1300,
    4667,
    -56), (4000, 1144, 2483)), 2, 6, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0405 : BasePool := (.leaf ⟨((3355, -3440, 620), (1360, 493,
    -4624), (3220, 3376, 1307)), 2, 6, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0406 : BasePool := (.node gPool1p2_pool2Part0404
    gPool1p2_pool2Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0407 : BasePool := (.leaf ⟨((1955, -1564, -4148), (-2380,
    -4195, 460), (-3740, 1852, -2461)), 2, 6, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0408 : BasePool := (.leaf ⟨((-2125, 3400, 2720), (4232,
    901,
    2180), (1024, 3332, -3365)), 3, 1, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0409 : BasePool := (.node gPool1p2_pool2Part0407
    gPool1p2_pool2Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0410 : BasePool := (.node gPool1p2_pool2Part0406
    gPool1p2_pool2Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0411 : BasePool := (.node gPool1p2_pool2Part0403
    gPool1p2_pool2Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0412 : BasePool := (.node gPool1p2_pool2Part0396
    gPool1p2_pool2Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0413 : BasePool := (.leaf ⟨((-4771, 772, -340), (-620,
    -1885,
    4420), (572, 4396, 1955)), 3, 1, 4,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0414 : BasePool := (.leaf ⟨((-3475, -2000, 2720), (1328,
    2779,
    3740), (-3104, 3428, -1445)), 3, 1, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0415 : BasePool := (.node gPool1p2_pool2Part0413
    gPool1p2_pool2Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0416 : BasePool := (.leaf ⟨((2597, 496, -4060), (-1904,
    4403,
    -680), (3620, 1960, 2555)), 3, 1, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0417 : BasePool := (.leaf ⟨((-1571, -628, 4540), (4580,
    -35,
    1580), (-172, 4804, 605)), 3, 1, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0418 : BasePool := (.node gPool1p2_pool2Part0416
    gPool1p2_pool2Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0419 : BasePool := (.node gPool1p2_pool2Part0415
    gPool1p2_pool2Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0420 : BasePool := (.leaf ⟨((4445, 1660, 980), (-1868,
    3101,
    3220), (476, -3332, 3485)), 3, 1, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0421 : BasePool := (.leaf ⟨((-1883, 1856, 4060), (1856,
    4333,
    -1120), (-4060, 1120, -2395)), 3, 1, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0422 : BasePool := (.node gPool1p2_pool2Part0420
    gPool1p2_pool2Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0423 : BasePool := (.leaf ⟨((1309, -2788, -3740), (-4660,
    -605, -1180), (212, 3916, -2845)), 3, 1, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0424 : BasePool := (.leaf ⟨((4643, 724, -1180), (-476,
    -3043,
    -3740), (-1300, 3700, -2845)), 3, 1, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0425 : BasePool := (.node gPool1p2_pool2Part0423
    gPool1p2_pool2Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0426 : BasePool := (.node gPool1p2_pool2Part0422
    gPool1p2_pool2Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0427 : BasePool := (.node gPool1p2_pool2Part0419
    gPool1p2_pool2Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0428 : BasePool := (.leaf ⟨((-2995, 3640, -1120), (1288,
    2309,
    4060), (3584, 2212, -2395)), 3, 1,
    8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0429 : BasePool := (.leaf ⟨((1363, -1816, -4280), (-4216,
    -2363, -340), (-1960, 3820, -2245)), 3, 1, 12,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0430 : BasePool := (.node gPool1p2_pool2Part0428
    gPool1p2_pool2Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0431 : BasePool := (.leaf ⟨((3301, -3532, -320), (1460,
    955,
    4520), (-3232, -3176, 1715)), 3, 1, 15,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0432 : BasePool := (.leaf ⟨((2669, 592, -4000), (1360,
    -4645,
    220), (-3808, -1244, -2725)), 3, 1, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0433 : BasePool := (.node gPool1p2_pool2Part0431
    gPool1p2_pool2Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0434 : BasePool := (.node gPool1p2_pool2Part0430
    gPool1p2_pool2Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0435 : BasePool := (.leaf ⟨((-1955, 3860, -2180), (3332,
    2851,
    2060), (2924, -668, -3805)), 3, 1,
    17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0436 : BasePool := (.leaf ⟨((1955, 340, -4420), (3332,
    -3299,
    1220), (-2924, -3532, -1565)), 3, 1, 18,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0437 : BasePool := (.node gPool1p2_pool2Part0435
    gPool1p2_pool2Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0438 : BasePool := (.leaf ⟨((493, -3376, -3440), (4624,
    1307,
    -620), (1360, -3220, 3355)), 3, 1, 18,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0439 : BasePool := (.leaf ⟨((-3043, -3524, 1340), (2924,
    -3293, -2020), (2380, -460, 4195)), 3, 1, 18,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0440 : BasePool := (.node gPool1p2_pool2Part0438
    gPool1p2_pool2Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0441 : BasePool := (.node gPool1p2_pool2Part0437
    gPool1p2_pool2Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0442 : BasePool := (.node gPool1p2_pool2Part0434
    gPool1p2_pool2Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0443 : BasePool := (.node gPool1p2_pool2Part0427
    gPool1p2_pool2Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0444 : BasePool := (.node gPool1p2_pool2Part0412
    gPool1p2_pool2Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0445 : BasePool := (.leaf ⟨((-3859, -2720, 1088), (-1888,
    3685,
    2516), (-2240, 1580, -3995)), 3, 2, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0446 : BasePool := (.leaf ⟨((3677, 2740, -1564), (-2980,
    3805,
    -340),
    (1036, 1220, 4573)), 3, 2, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0447 : BasePool := (.node gPool1p2_pool2Part0445
    gPool1p2_pool2Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0448 : BasePool := (.leaf ⟨((-3923, -1720, -2264), (2840,
    -2555,
    -2980), (-136, -3740, 3077)), 3, 2, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0449 : BasePool := (.leaf ⟨((-3875, -1780, -2300), (1564,
    1955,
    -4148), (2452, -4060, -989)), 3, 2, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0450 : BasePool := (.node gPool1p2_pool2Part0448
    gPool1p2_pool2Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0451 : BasePool := (.node gPool1p2_pool2Part0447
    gPool1p2_pool2Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0452 : BasePool := (.leaf ⟨((3365, 3280, -1180),
    (-3376, 3475, 32), (868, 800, 4699)), 3, 2, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0453 : BasePool := (.leaf ⟨((4667, -620, -1144), (1300,
    2405,
    4000), (56, -4160, 2483)), 3, 2, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0454 : BasePool := (.node gPool1p2_pool2Part0452
    gPool1p2_pool2Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0455 : BasePool := (.leaf ⟨((2725, -3280, -2300), (2576,
    3565,
    -2032), (3068, -80, 3749)), 3, 2, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0456 : BasePool := (.leaf ⟨((4781, -680, 392), (-392,
    -4165,
    -2444),
    (680, 2380, -4165)), 3, 3, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0457 : BasePool := (.node gPool1p2_pool2Part0455
    gPool1p2_pool2Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0458 : BasePool := (.node gPool1p2_pool2Part0454
    gPool1p2_pool2Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0459 : BasePool := (.node gPool1p2_pool2Part0451
    gPool1p2_pool2Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0460 : BasePool := (.leaf ⟨((1627, -4420, -1136),
    (-4540, -1445, -880), (464, 1360, -4627)), 3, 3, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0461 : BasePool := (.leaf ⟨((-3619, 3220, 92), (92, -35,
    4844), (3220, 3620, -35)), 3, 3, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0462 : BasePool := (.node gPool1p2_pool2Part0460
    gPool1p2_pool2Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0463 : BasePool := (.leaf ⟨((2501, -2900, -2968), (2132,
    -2075,
    3824), (-3560, -3280, 205)), 3, 3, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0464 : BasePool := (.leaf ⟨((4445, 1780, 740), (1916,
    -3875,
    -2188),
    (-212, 2300, -4259)), 3, 3, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0465 : BasePool := (.node gPool1p2_pool2Part0463
    gPool1p2_pool2Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0466 : BasePool := (.node gPool1p2_pool2Part0462
    gPool1p2_pool2Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0467 : BasePool := (.leaf ⟨((3155, 520, -3640), (3224,
    1915,
    3068), (1768, -4420, 901)), 3, 3, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0468 : BasePool := (.leaf ⟨((3677, 2980, -1036), (2740,
    -3805,
    -1220),
    (-1564, 340, -4573)), 3, 3, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0469 : BasePool := (.node gPool1p2_pool2Part0467
    gPool1p2_pool2Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0470 : BasePool := (.leaf ⟨((-3931, -2180, 1808), (2692,
    -1915,
    3544), (-880, 3880, 2765)), 3, 3, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0471 : BasePool := (.leaf ⟨((541, -4060, -2588), (4588,
    -355,
    1516),
    (-1460, -2620, 3805)), 3, 3, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0472 : BasePool := (.node gPool1p2_pool2Part0470
    gPool1p2_pool2Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0473 : BasePool := (.node gPool1p2_pool2Part0469
    gPool1p2_pool2Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0474 : BasePool := (.node gPool1p2_pool2Part0466
    gPool1p2_pool2Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0475 : BasePool := (.node gPool1p2_pool2Part0459
    gPool1p2_pool2Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0476 : BasePool := (.leaf ⟨((3259, 3188,
    -1640), (1780, 485, 4480), (3112, -3616, -845)), 3, 4, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0477 : BasePool := (.leaf ⟨((-1307, 3776, 2740),
    (224, 2893, -3880), (-4660, -920, -955)), 3, 4, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0478 : BasePool := (.node gPool1p2_pool2Part0476
    gPool1p2_pool2Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0479 : BasePool := (.leaf ⟨((-3635, 3080, 880),
    (2552, 3589, -2020), (-1936, -1052, -4315)), 3, 4, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0480 : BasePool := (.leaf ⟨((-4259, 212, -2300),
    (-740, 4445, 1780), (2188, 1916, -3875)), 3, 4, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0481 : BasePool := (.node gPool1p2_pool2Part0479
    gPool1p2_pool2Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0482 : BasePool := (.node gPool1p2_pool2Part0478
    gPool1p2_pool2Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0483 : BasePool := (.leaf ⟨((4429, 128,
    1960), (-1760, 2405, 3820), (-872, -4204, 2245)), 3, 4, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0484 : BasePool := (.leaf ⟨((3101, -1268, 3500),
    (3620, -35, -3220), (868, 4676, 925)), 3, 4, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0485 : BasePool := (.node gPool1p2_pool2Part0483
    gPool1p2_pool2Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0486 : BasePool := (.leaf ⟨((-3805, -2060, 2180),
    (-668, -2851, -3860), (2924, -3332, 1955)), 3, 4, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0487 : BasePool := (.leaf ⟨((-1285, -920, 4580), (1768,
    4301, 1360), (-4324, 2032, -805)), 3, 4, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0488 : BasePool := (.node gPool1p2_pool2Part0486
    gPool1p2_pool2Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0489 : BasePool := (.node gPool1p2_pool2Part0485
    gPool1p2_pool2Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0490 : BasePool := (.node gPool1p2_pool2Part0482
    gPool1p2_pool2Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0491 : BasePool := (.leaf ⟨((-1445,
    3260, 3280), (68, 3451, -3400), (-4624, -968, -1075)), 3, 4, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0492 : BasePool := (.leaf ⟨((-2363, -1816,
    3820), (4216, -1363, 1960), (340, 4280, 2245)), 3, 4, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0493 : BasePool := (.node gPool1p2_pool2Part0491
    gPool1p2_pool2Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0494 : BasePool := (.leaf ⟨((-2395, -2576,
    3332), (3920, -2765, 680), (1540, 3032, 3451)), 3, 5, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0495 : BasePool := (.leaf ⟨((3685, -2944, 1108),
    (-2720, -2125, 3400), (-1580, -3208, -3269)), 3, 5, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0496 : BasePool := (.node gPool1p2_pool2Part0494
    gPool1p2_pool2Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0497 : BasePool := (.node gPool1p2_pool2Part0493
    gPool1p2_pool2Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0498 : BasePool := (.leaf ⟨((-2765,
    1808, 3544), (-880, 3931, -2692), (-3880, -2180, -1915)), 3, 5, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0499 : BasePool := (.leaf ⟨((-3155, 3560,
    -920), (-3400, -2363, 2516), (1400, 2284, 4037)), 3, 5, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0500 : BasePool := (.node gPool1p2_pool2Part0498
    gPool1p2_pool2Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0501 : BasePool := (.leaf ⟨((-4195,
    -2420, 140), (-1060, 2083, 4244), (-2180, 3644, -2333)), 3, 5, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0502 : BasePool := (.leaf ⟨((2405, -4160,
    620), (4000, 2483, 1144), (-1300, -56, 4667)), 3, 5, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0503 : BasePool := (.node gPool1p2_pool2Part0501
    gPool1p2_pool2Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0504 : BasePool := (.node gPool1p2_pool2Part0500
    gPool1p2_pool2Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0505 : BasePool := (.node gPool1p2_pool2Part0497
    gPool1p2_pool2Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0506 : BasePool := (.node gPool1p2_pool2Part0490
    gPool1p2_pool2Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0507 : BasePool := (.node gPool1p2_pool2Part0475
    gPool1p2_pool2Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0508 : BasePool := (.node gPool1p2_pool2Part0444
    gPool1p2_pool2Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0509 : BasePool := (.node gPool1p2_pool2Part0381
    gPool1p2_pool2Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p2_pool2Part0510 : BasePool := (.node gPool1p2_pool2Part0254
    gPool1p2_pool2Part0509)

/-- Generated certificate root. -/
noncomputable def pool2 : BasePool := gPool1p2_pool2Part0510

theorem pool2_ok : poolValid 17 19 dirs17 dirs19 pool2 = true := by
  decide +kernel

end Sun273568.Quad.Geo1
