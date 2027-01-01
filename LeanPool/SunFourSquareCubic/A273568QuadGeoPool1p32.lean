/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable1

/-! # Quad Geo Pool1p32 -/

@[expose] public section

namespace Sun273568.Quad.Geo1
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool32` for the quad geo pool1p32 case. -/
noncomputable abbrev gPool1p32_pool32Part0000 : BasePool := (.leaf ⟨((2033, 4370, 494), (950, 95,
    -4750), (-4294, 2090, -817)), 1, 2, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0001 : BasePool := (.leaf ⟨((3995, -340, -2720), (2516,
    2363, 3400),
    (1088, -4216, 2125)), 2, 1, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0002 : BasePool := (.node gPool1p32_pool32Part0000
    gPool1p32_pool32Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0003 : BasePool := (.leaf ⟨((-3077, -3400, -1564), (136,
    -2125,
    4352), (-3740, 2720, 1445)), 4, 3, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0004 : BasePool := (.leaf ⟨((-3077, -1564, -3400), (3740,
    -1445,
    -2720), (-136, -4352, 2125)), 4, 4, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0005 : BasePool := (.node gPool1p32_pool32Part0003
    gPool1p32_pool32Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0006 : BasePool := (.node gPool1p32_pool32Part0002
    gPool1p32_pool32Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0007 : BasePool := (.leaf ⟨((3155, 920, 3560), (1880,
    -4435, -520), (3160, 1720, -3245)), 1, 0, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0008 : BasePool := (.leaf ⟨((-635, -4420, -1880), (-2180,
    1955, -3860), (4280, 340, -2245)), 3, 0, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0009 : BasePool := (.node gPool1p32_pool32Part0007
    gPool1p32_pool32Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0010 : BasePool := (.leaf ⟨((4195, 1060, -2180), (1340,
    -4645, 320), (-2020, -880, -4315)), 1, 0, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0011 : BasePool := (.leaf ⟨((2885, 3080, 2380), (3080, 5,
    -3740), (-2380, 3740, -1955)), 2, 0, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0012 : BasePool := (.node gPool1p32_pool32Part0010
    gPool1p32_pool32Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0013 : BasePool := (.node gPool1p32_pool32Part0009
    gPool1p32_pool32Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0014 : BasePool := (.node gPool1p32_pool32Part0006
    gPool1p32_pool32Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0015 : BasePool := (.leaf ⟨((3995, -2380,
    1360), (-980, -3485, -3220), (2560, 2380, -3355)), 2, 0, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0016 : BasePool := (.leaf ⟨((3635, 3080, 880),
    (-3080, 2995, 2240), (880, -2240, 4205)), 2, 0, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0017 : BasePool := (.node gPool1p32_pool32Part0015
    gPool1p32_pool32Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0018 : BasePool := (.leaf ⟨((-2885, -2380,
    -3080), (2380, 1955, -3740), (3080, -3740, 5)), 3, 0, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0019 : BasePool := (.leaf ⟨((1715, -680, 4480),
    (4520, 595, -1640), (-320, 4760, 845)), 4, 0, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0020 : BasePool := (.node gPool1p32_pool32Part0018
    gPool1p32_pool32Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0021 : BasePool := (.node gPool1p32_pool32Part0017
    gPool1p32_pool32Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0022 : BasePool := (.leaf ⟨((-3825, 1530,
    2550), (2958, 2385, 3006), (-306, 3930, -2817)), 0, 3, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0023 : BasePool := (.leaf ⟨((-3279, -1278, 3330),
    (3222, 879, 3510), (-1530, 4590, 255)), 0, 4, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0024 : BasePool := (.node gPool1p32_pool32Part0022
    gPool1p32_pool32Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0025 : BasePool := (.leaf ⟨((-955, -4660, -920),
    (1460, 605, -4580), (4520, -1180, 1285)), 2, 0, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0026 : BasePool := (.leaf ⟨((-2125, -3400, -2720), (4280,
    -1075, -2000), (800, -3280, 3475)), 2, 0, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0027 : BasePool := (.node gPool1p32_pool32Part0025
    gPool1p32_pool32Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0028 : BasePool := (.node gPool1p32_pool32Part0024
    gPool1p32_pool32Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0029 : BasePool := (.node gPool1p32_pool32Part0021
    gPool1p32_pool32Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0030 : BasePool := (.node gPool1p32_pool32Part0014
    gPool1p32_pool32Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0031 : BasePool := (.leaf ⟨((3365, -1180, 3280), (2180,
    -2845, -3260), (2720, 3740, -1445)), 2, 0, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0032 : BasePool := (.leaf ⟨((595, 4600, 1400), (-3400,
    -595,
    3400), (3400, -1400, 3155)), 2, 0, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0033 : BasePool := (.node gPool1p32_pool32Part0031
    gPool1p32_pool32Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0034 : BasePool := (.leaf ⟨((955, 920, 4660), (-4520,
    -1285,
    1180), (1460, -4580, 605)), 3, 0, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0035 : BasePool := (.leaf ⟨((4475,
    700, -1720), (1220, 2275, 4100), (1400, -4220, 1925)), 3, 0, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0036 : BasePool := (.node gPool1p32_pool32Part0034
    gPool1p32_pool32Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0037 : BasePool := (.node gPool1p32_pool32Part0033
    gPool1p32_pool32Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0038 : BasePool := (.leaf ⟨((2125, 2720, 3400), (800,
    3475,
    -3280), (-4280, 2000, 1075)), 3, 0, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0039 : BasePool := (.leaf ⟨((-3969,
    -2742, 450), (2142, -3519, -2550), (1770, -1890, 4095)), 0, 1, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0040 : BasePool := (.node gPool1p32_pool32Part0038
    gPool1p32_pool32Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0041 : BasePool := (.leaf ⟨((-4671, 1230, -378), (630,
    945,
    -4710), (-1122, -4590, -1071)), 0, 2, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0042 : BasePool := (.leaf ⟨((-4767, 630, -594), (306,
    4335,
    2142), (810, 2070, -4305)), 0, 3, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0043 : BasePool := (.node gPool1p32_pool32Part0041
    gPool1p32_pool32Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0044 : BasePool := (.node gPool1p32_pool32Part0040
    gPool1p32_pool32Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0045 : BasePool := (.node gPool1p32_pool32Part0037
    gPool1p32_pool32Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0046 : BasePool := (.leaf ⟨((4095, -1170, -2310), (282,
    -4095, 2574), (-2574, -2310, -3393)), 0, 3, 16,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0047 : BasePool := (.leaf ⟨((-1647, 1146, -4410), (1890,
    -4095, -1770), (-4146, -2322, 945)), 0, 4, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0048 : BasePool := (.node gPool1p32_pool32Part0046
    gPool1p32_pool32Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0049 : BasePool := (.leaf ⟨((4305, -1890, -1170), (-2214,
    -3873, -1890), (-198, 2214, -4305)), 0, 4, 6,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0050 : BasePool := (.leaf ⟨((2097, 4254, -990), (2070,
    -1935, -3930), (-3846, 1278, -2655)), 0, 4, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0051 : BasePool := (.node gPool1p32_pool32Part0049
    gPool1p32_pool32Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0052 : BasePool := (.node gPool1p32_pool32Part0048
    gPool1p32_pool32Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0053 : BasePool := (.leaf ⟨((-1551, -4482, 990), (-1782,
    1551, 4230), (-4230, 990, -2145)), 0, 4,
    16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0054 : BasePool := (.leaf ⟨((-1377, -3714, -2790),
    (-1530,
    -2385, 3930), (-4386, 1998, -495)), 0, 4, 17,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0055 : BasePool := (.node gPool1p32_pool32Part0053
    gPool1p32_pool32Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0056 : BasePool := (.leaf ⟨((-3825, 150, 2970), (-2754,
    1647, -3630), (-1122, -4554, -1215)), 0, 4,
    17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0057 : BasePool := (.leaf ⟨((495, 126, 4818), (2310,
    -4257,
    -126), (4230, 2310, -495)), 0, 5, 5,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0058 : BasePool := (.node gPool1p32_pool32Part0056
    gPool1p32_pool32Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0059 : BasePool := (.node gPool1p32_pool32Part0055
    gPool1p32_pool32Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0060 : BasePool := (.node gPool1p32_pool32Part0052
    gPool1p32_pool32Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0061 : BasePool := (.node gPool1p32_pool32Part0045
    gPool1p32_pool32Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0062 : BasePool := (.node gPool1p32_pool32Part0030
    gPool1p32_pool32Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0063 : BasePool := (.leaf ⟨((4575, -1278, -954), (1530,
    4335, 1530),
    (450, -1746, 4497)), 0, 5, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0064 : BasePool := (.leaf ⟨((-255, -2214, -4302), (-4590,
    1473, -486), (1530,
    4050, -2175)), 0, 5, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0065 : BasePool := (.node gPool1p32_pool32Part0063
    gPool1p32_pool32Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0066 : BasePool := (.leaf ⟨((-4335, -1278, 1746), (1530,
    -4575, 450), (1530,
    954, 4497)), 0, 5, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0067 : BasePool := (.leaf ⟨((-1215, -198, -4686), (-3630,
    3105, 810), (2970, 3714,
    -927)), 0, 6, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0068 : BasePool := (.node gPool1p32_pool32Part0066
    gPool1p32_pool32Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0069 : BasePool := (.node gPool1p32_pool32Part0065
    gPool1p32_pool32Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0070 : BasePool := (.leaf ⟨((3105, 3090, 2070), (-2826,
    207,
    3930), (2418,
    -3726, 1935)), 0, 1, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0071 : BasePool := (.leaf ⟨((-879, -3222, -3510), (1278,
    3279, -3330), (4590, -1530,
    255)), 0, 1, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0072 : BasePool := (.node gPool1p32_pool32Part0070
    gPool1p32_pool32Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0073 : BasePool := (.leaf ⟨((-3825, -2550, 1530), (-2286,
    927, -4170), (1902, -4014,
    -1935)), 0, 1, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0074 : BasePool := (.leaf ⟨((-3519, -2142, -2550), (42,
    3681, -3150), (3330, -2310,
    -2655)), 0, 1, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0075 : BasePool := (.node gPool1p32_pool32Part0073
    gPool1p32_pool32Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0076 : BasePool := (.node gPool1p32_pool32Part0072
    gPool1p32_pool32Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0077 : BasePool := (.node gPool1p32_pool32Part0069
    gPool1p32_pool32Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0078 : BasePool := (.leaf ⟨((-1071, -4590, 1122), (-2310,
    -495,
    -4230), (4122, -1470, -2079)), 0, 2, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0079 : BasePool := (.leaf ⟨((3519, 3330, 42), (2550,
    -2655,
    -3150),
    (-2142, 2310, -3681)), 0, 2, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0080 : BasePool := (.node gPool1p32_pool32Part0078
    gPool1p32_pool32Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0081 : BasePool := (.leaf ⟨((4737, -990, 234), (-234,
    -2145,
    -4338),
    (990, 4230, -2145)), 0, 3, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0082 : BasePool := (.leaf ⟨((-2385, 630, -4170), (-4062,
    945, 2466), (1134,
    4710, 63)), 0, 3, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0083 : BasePool := (.node gPool1p32_pool32Part0081
    gPool1p32_pool32Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0084 : BasePool := (.node gPool1p32_pool32Part0080
    gPool1p32_pool32Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0085 : BasePool := (.leaf ⟨((4335, 2070, -630), (2142,
    -4305, 594),
    (-306, -810, -4767)), 0, 3, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0086 : BasePool := (.leaf ⟨((4737, 234, -990), (990,
    -2145,
    4230), (-234,
    -4338, -2145)), 0, 4, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0087 : BasePool := (.node gPool1p32_pool32Part0085
    gPool1p32_pool32Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0088 : BasePool := (.leaf ⟨((-1935, -4014, -1902), (4170,
    -927, -2286),
    (1530, -2550, 3825)), 0, 5, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0089 : BasePool := (.leaf ⟨((1215, 2970, 3630), (4686,
    -927,
    -810), (198,
    3714, -3105)), 0, 1, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0090 : BasePool := (.node gPool1p32_pool32Part0088
    gPool1p32_pool32Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0091 : BasePool := (.node gPool1p32_pool32Part0087
    gPool1p32_pool32Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0092 : BasePool := (.node gPool1p32_pool32Part0084
    gPool1p32_pool32Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0093 : BasePool := (.node gPool1p32_pool32Part0077
    gPool1p32_pool32Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0094 : BasePool := (.leaf ⟨((4095, 1890, -1770),
    (-1146, -1647, -4410), (-2322, 4146, -945)), 0, 4, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0095 : BasePool := (.leaf ⟨((3269, -1108, -3400),
    (1580, -3685, 2720), (-3208, -2944, -2125)), 1, 1, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0096 : BasePool := (.node gPool1p32_pool32Part0094
    gPool1p32_pool32Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0097 : BasePool := (.leaf ⟨((-187, 884, 4760),
    (-4084, -2587, 320), (2600, -4000, 845)), 1, 1, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0098 : BasePool := (.leaf ⟨((-2851, -868, -3820), (620,
    -4765, 620), (-3868, -124, 2915)), 1, 1, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0099 : BasePool := (.node gPool1p32_pool32Part0097
    gPool1p32_pool32Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0100 : BasePool := (.node gPool1p32_pool32Part0096
    gPool1p32_pool32Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0101 : BasePool := (.leaf ⟨((-4259, 2188, -740),
    (-2300, -3875, 1780), (212, 1916, 4445)), 1, 1, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0102 : BasePool := (.leaf ⟨((1715, 320, 4520), (3232,
    3301, -1460), (-3176, 3532, 955)), 1, 1, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0103 : BasePool := (.node gPool1p32_pool32Part0101
    gPool1p32_pool32Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0104 : BasePool := (.leaf ⟨((-1339, -4552, 980), (-200,
    1075, 4720), (-4652, 1264, -485)), 1, 1, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0105 : BasePool := (.leaf ⟨((4685, -520, -1120), (1208,
    1019,
    4580), (-256, -4708, 1115)), 1, 1, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0106 : BasePool := (.node gPool1p32_pool32Part0104
    gPool1p32_pool32Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0107 : BasePool := (.node gPool1p32_pool32Part0103
    gPool1p32_pool32Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0108 : BasePool := (.node gPool1p32_pool32Part0100
    gPool1p32_pool32Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0109 : BasePool := (.leaf ⟨((-1619, -1592,
    -4280), (-3880, -1915, 2180), (-2408, 4156, -635)), 1, 1, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0110 : BasePool := (.leaf ⟨((3269, -3400,
    -1108), (3208, 2125, 2944), (-1580, -2720, 3685)), 1, 2, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0111 : BasePool := (.node gPool1p32_pool32Part0109
    gPool1p32_pool32Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0112 : BasePool := (.leaf ⟨((4795, -680,
    -140), (56, -595, 4808), (-692, -4760, -581)), 1, 2, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0113 : BasePool := (.leaf ⟨((-187, 4760, 884),
    (-2600, -845, 4000), (4084, -320, 2587)), 1, 2, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0114 : BasePool := (.node gPool1p32_pool32Part0112
    gPool1p32_pool32Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0115 : BasePool := (.node gPool1p32_pool32Part0111
    gPool1p32_pool32Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0116 : BasePool := (.leaf ⟨((-2021,
    -4400, 172), (2672, -1075, 3896), (-3500, 1720, 2875)), 1, 2, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0117 : BasePool := (.leaf ⟨((2851, 3820,
    868), (-3868, 2915, -124), (-620, -620, 4765)), 1, 2, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0118 : BasePool := (.node gPool1p32_pool32Part0116
    gPool1p32_pool32Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0119 : BasePool := (.leaf ⟨((-4259, -740,
    2188), (-212, -4445, -1916), (2300, -1780, 3875)), 1, 2, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0120 : BasePool := (.leaf ⟨((-1339, 980, -4552),
    (4652, 485, -1264), (200, -4720, -1075)), 1, 2, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0121 : BasePool := (.node gPool1p32_pool32Part0119
    gPool1p32_pool32Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0122 : BasePool := (.node gPool1p32_pool32Part0118
    gPool1p32_pool32Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0123 : BasePool := (.node gPool1p32_pool32Part0115
    gPool1p32_pool32Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0124 : BasePool := (.node gPool1p32_pool32Part0108
    gPool1p32_pool32Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0125 : BasePool := (.node gPool1p32_pool32Part0093
    gPool1p32_pool32Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0126 : BasePool := (.node gPool1p32_pool32Part0062
    gPool1p32_pool32Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0127 : BasePool := (.leaf ⟨((3077, 1880, 3236), (-3400,
    3155, 1400), (-1564, -3160, 3323)), 1, 2,
    18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0128 : BasePool := (.leaf ⟨((3101, -1660, 3332), (1868,
    4445, 476), (-3220, 980, 3485)), 1, 3, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0129 : BasePool := (.node gPool1p32_pool32Part0127
    gPool1p32_pool32Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0130 : BasePool := (.leaf ⟨((-4771, -340, -772), (572,
    1955,
    -4396), (620, -4420, -1885)), 1, 3, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0131 : BasePool := (.leaf ⟨((-4667, -980, 856), (-340,
    3995,
    2720), (-1256, 2560, -3917)), 1, 3, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0132 : BasePool := (.node gPool1p32_pool32Part0130
    gPool1p32_pool32Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0133 : BasePool := (.node gPool1p32_pool32Part0129
    gPool1p32_pool32Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0134 : BasePool := (.leaf ⟨((-2387, 520, -4184), (-40,
    4805,
    620), (4216, 340, -2363)), 1, 3, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0135 : BasePool := (.leaf ⟨((3301, -320, 3532), (-3232,
    1715, 3176), (-1460, -4520, 955)), 1, 3, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0136 : BasePool := (.node gPool1p32_pool32Part0134
    gPool1p32_pool32Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0137 : BasePool := (.leaf ⟨((-4435, 920, -1720), (1544,
    -955, -4492), (-1192, -4660, 581)), 1, 3, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0138 : BasePool := (.leaf ⟨((-1075, -4720, 200), (1264,
    -485, -4652), (4552, -980, 1339)), 1, 3, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0139 : BasePool := (.node gPool1p32_pool32Part0137
    gPool1p32_pool32Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0140 : BasePool := (.node gPool1p32_pool32Part0136
    gPool1p32_pool32Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0141 : BasePool := (.node gPool1p32_pool32Part0133
    gPool1p32_pool32Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0142 : BasePool := (.leaf ⟨((3997, -2060, 1804), (-2620,
    -3805, 1460), (796, -2180, -4253)), 1, 3,
    15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0143 : BasePool := (.leaf ⟨((2747, 2804, 2840), (1804,
    2203,
    -3920), (-3560, 3280, 205)), 1, 4, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0144 : BasePool := (.node gPool1p32_pool32Part0142
    gPool1p32_pool32Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0145 : BasePool := (.leaf ⟨((3997, 1804, -2060), (796,
    -4253, -2180), (-2620, 1460, -3805)), 1, 4, 12,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0146 : BasePool := (.leaf ⟨((-595, -3400, -3400), (2840,
    -3013, 2516), (-3880, -1684, 2363)), 1, 5, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0147 : BasePool := (.node gPool1p32_pool32Part0145
    gPool1p32_pool32Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0148 : BasePool := (.node gPool1p32_pool32Part0144
    gPool1p32_pool32Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0149 : BasePool := (.leaf ⟨((2915, 1796, 3428), (-2420,
    4195, -140), (-3020, -1628, 3421)), 1, 5,
    5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0150 : BasePool := (.leaf ⟨((3995, -1972, 1904), (-1460,
    -4379, -1472), (2320, 640, -4205)), 1, 5, 5,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0151 : BasePool := (.node gPool1p32_pool32Part0149
    gPool1p32_pool32Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0152 : BasePool := (.leaf ⟨((3565, -2576, 2032), (3280,
    2725, -2300), (80, 3068, 3749)), 1, 5, 6,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0153 : BasePool := (.leaf ⟨((-3805, 2060, 2180), (-2620,
    -3997, -796), (1460, -1804, 4253)), 1, 5, 12,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0154 : BasePool := (.node gPool1p32_pool32Part0152
    gPool1p32_pool32Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0155 : BasePool := (.node gPool1p32_pool32Part0151
    gPool1p32_pool32Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0156 : BasePool := (.node gPool1p32_pool32Part0148
    gPool1p32_pool32Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0157 : BasePool := (.node gPool1p32_pool32Part0141
    gPool1p32_pool32Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0158 : BasePool := (.leaf ⟨((-2555, -1892, -3656), (3740,
    731, -2992), (1720,
    -4400, 1075)), 1, 5, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0159 : BasePool := (.leaf ⟨((4795, 628, -296), (-460,
    4421,
    1928), (520, -1880,
    4435)), 1, 5, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0160 : BasePool := (.node gPool1p32_pool32Part0158
    gPool1p32_pool32Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0161 : BasePool := (.leaf ⟨((-2845, -3700, -1300),
    (-3740,
    3043, -476), (1180,
    724, -4643)), 1, 5, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0162 : BasePool := (.leaf ⟨((-845, -1376, -4568), (-320,
    4645, -1340), (4760, 68,
    -901)), 1, 5, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0163 : BasePool := (.node gPool1p32_pool32Part0161
    gPool1p32_pool32Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0164 : BasePool := (.node gPool1p32_pool32Part0160
    gPool1p32_pool32Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0165 : BasePool := (.leaf ⟨((3685, 2896, 1228), (-880,
    2765,
    -3880),
    (-3020, 2728, 2629)), 1, 5, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0166 : BasePool := (.leaf ⟨((-2915, -3428, -1796),
    (-3020,
    3421, -1628),
    (2420, 140, -4195)), 1, 6, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0167 : BasePool := (.node gPool1p32_pool32Part0165
    gPool1p32_pool32Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0168 : BasePool := (.leaf ⟨((-3995, -1904, 1972), (-2320,
    4205, -640),
    (-1460, -1472, -4379)), 1, 6, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0169 : BasePool := (.leaf ⟨((3565, 2032, -2576), (80,
    3749,
    3068), (3280,
    -2300, 2725)), 1, 6, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0170 : BasePool := (.node gPool1p32_pool32Part0168
    gPool1p32_pool32Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0171 : BasePool := (.node gPool1p32_pool32Part0167
    gPool1p32_pool32Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0172 : BasePool := (.node gPool1p32_pool32Part0164
    gPool1p32_pool32Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0173 : BasePool := (.leaf ⟨((-845, -4568, -1376), (4760,
    -901, 68), (-320, -1340, 4645)), 1, 6, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0174 : BasePool := (.leaf ⟨((3685, 1228, 2896), (-3020,
    2629,
    2728), (-880, -3880, 2765)), 1, 6, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0175 : BasePool := (.node gPool1p32_pool32Part0173
    gPool1p32_pool32Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0176 : BasePool := (.leaf ⟨((-2555, -3656, -1892), (1720,
    1075, -4400), (3740, -2992, 731)), 1, 6, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0177 : BasePool := (.leaf ⟨((4165, -392, -2444), (-680,
    -4781,
    -392), (-2380, 680, -4165)), 1, 6, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0178 : BasePool := (.node gPool1p32_pool32Part0176
    gPool1p32_pool32Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0179 : BasePool := (.node gPool1p32_pool32Part0175
    gPool1p32_pool32Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0180 : BasePool := (.leaf ⟨((157, 3076, 3740), (2924,
    -3043, 2380), (3860, 2180, -1955)), 2, 1, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0181 : BasePool := (.leaf ⟨((3643, -3176, -340), (-2776,
    -2893,
    -2720), (1580, 2240, -3995)), 2, 1, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0182 : BasePool := (.node gPool1p32_pool32Part0180
    gPool1p32_pool32Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0183 : BasePool := (.leaf ⟨((3661, 2848, 1400), (-2240,
    805,
    4220), (2248, -3836, 1925)), 2, 1, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0184 : BasePool := (.leaf ⟨((-4435, 920, 1720), (-712,
    -4741, 700),
    (1816, 388, 4475)), 2, 1, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0185 : BasePool := (.node gPool1p32_pool32Part0183
    gPool1p32_pool32Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0186 : BasePool := (.node gPool1p32_pool32Part0182
    gPool1p32_pool32Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0187 : BasePool := (.node gPool1p32_pool32Part0179
    gPool1p32_pool32Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0188 : BasePool := (.node gPool1p32_pool32Part0172
    gPool1p32_pool32Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0189 : BasePool := (.node gPool1p32_pool32Part0157
    gPool1p32_pool32Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0190 : BasePool := (.leaf ⟨((-4379,
    -1472, 1460), (640, -4205, -2320), (1972, -1904, 3995)), 2, 1, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0191 : BasePool := (.leaf ⟨((1915, 4420,
    -520), (2236, -1445, -4048), (-3848, 1360, -2611)), 2, 3, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0192 : BasePool := (.node gPool1p32_pool32Part0190
    gPool1p32_pool32Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0193 : BasePool := (.leaf ⟨((3805,
    2980, -340), (-404, -35, -4828), (-2972, 3820, 221)), 2, 3, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0194 : BasePool := (.leaf ⟨((-2851, 2060,
    -3332), (-668, 3805, 2924), (3860, 2180, -1955)), 2, 3, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0195 : BasePool := (.node gPool1p32_pool32Part0193
    gPool1p32_pool32Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0196 : BasePool := (.node gPool1p32_pool32Part0192
    gPool1p32_pool32Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0197 : BasePool := (.leaf ⟨((1915, 3880, 2180), (3544,
    -2765, 1808), (2692, 880, -3931)), 2, 3, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0198 : BasePool := (.leaf ⟨((3155,
    1880, 3160), (2296, 2245, -3628), (-2872, 3860, 571)), 2, 3, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0199 : BasePool := (.node gPool1p32_pool32Part0197
    gPool1p32_pool32Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0200 : BasePool := (.leaf ⟨((3995,
    2720, 340), (-224, -275, 4832), (2732, -4000, -101)), 2, 3, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0201 : BasePool := (.leaf ⟨((4741, -920,
    -388), (712, 4435, -1816), (700, 1720, 4475)), 2, 3, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0202 : BasePool := (.node gPool1p32_pool32Part0200
    gPool1p32_pool32Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0203 : BasePool := (.node gPool1p32_pool32Part0199
    gPool1p32_pool32Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0204 : BasePool := (.node gPool1p32_pool32Part0196
    gPool1p32_pool32Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0205 : BasePool := (.leaf ⟨((-3451, 680, -3332), (-3032,
    -2765, 2576), (-1540, 3920, 2395)), 2, 3, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0206 : BasePool := (.leaf ⟨((-3451, -1660, 2968), (3332,
    -805, 3424), (-680, 4480, 1715)), 2, 3, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0207 : BasePool := (.node gPool1p32_pool32Part0205
    gPool1p32_pool32Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0208 : BasePool := (.leaf ⟨((3995, -2320, -1460), (1904,
    4205, -1472), (1972, 640, 4379)), 2, 3, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0209 : BasePool := (.leaf ⟨((3355, 1360, -3220), (-368,
    -4301, -2200), (-3476, 1768, -2875)), 2, 4, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0210 : BasePool := (.node gPool1p32_pool32Part0208
    gPool1p32_pool32Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0211 : BasePool := (.node gPool1p32_pool32Part0207
    gPool1p32_pool32Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0212 : BasePool := (.leaf ⟨((-901, 68, -4760), (4540,
    -1445,
    -880), (-1432, -4624, 205)), 2, 4, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0213 : BasePool := (.leaf ⟨((275, -4000, -2720), (-1568,
    -2651, 3740), (-4576, 668, -1445)), 2, 4, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0214 : BasePool := (.node gPool1p32_pool32Part0212
    gPool1p32_pool32Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0215 : BasePool := (.leaf ⟨((3995, -1360, 2380), (752,
    4589,
    1360), (-2636, -752, 3995)), 2, 4, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0216 : BasePool := (.leaf ⟨((-2483, 1144, -4000), (-56,
    -4667, -1300), (-4160, -620, 2405)), 2, 4, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0217 : BasePool := (.node gPool1p32_pool32Part0215
    gPool1p32_pool32Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0218 : BasePool := (.node gPool1p32_pool32Part0214
    gPool1p32_pool32Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0219 : BasePool := (.node gPool1p32_pool32Part0211
    gPool1p32_pool32Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0220 : BasePool := (.node gPool1p32_pool32Part0204
    gPool1p32_pool32Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0221 : BasePool := (.leaf ⟨((-1459, -4288, 1720), (-4000,
    2075, 1780), (-2312, -884,
    -4165)), 2, 4, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0222 : BasePool := (.leaf ⟨((-4475, -1400, 1220), (1592,
    -4531, 640), (956, 992, 4645)),
    2, 4, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0223 : BasePool := (.node gPool1p32_pool32Part0221
    gPool1p32_pool32Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0224 : BasePool := (.leaf ⟨((5, -4840, 220), (-2728, 179,
    4000), (-4004, -128, -2725)), 2,
    4, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0225 : BasePool := (.leaf ⟨((-2531, -3092, -2740),
    (-4100,
    2275, 1220), (508, 2956, -3805)), 2, 4, 12,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0226 : BasePool := (.node gPool1p32_pool32Part0224
    gPool1p32_pool32Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0227 : BasePool := (.node gPool1p32_pool32Part0223
    gPool1p32_pool32Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0228 : BasePool := (.leaf ⟨((-4627, 1136, 880), (-464,
    1627,
    -4540), (-1360, -4420, -1445)),
    2, 4, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0229 : BasePool := (.leaf ⟨((-3995, -1088, 2516), (2240,
    -3859, 1888), (1580, 2720, 3685)), 2, 5,
    3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0230 : BasePool := (.node gPool1p32_pool32Part0228
    gPool1p32_pool32Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0231 : BasePool := (.leaf ⟨((-1115, -3644, -2992),
    (-2620,
    3035, -2720), (3920, 992, -2669)), 2,
    5, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0232 : BasePool := (.leaf ⟨((-3365, 868, -3376), (1180,
    4699, 32), (3280, -800, -3475)), 2, 5, 12,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0233 : BasePool := (.node gPool1p32_pool32Part0231
    gPool1p32_pool32Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0234 : BasePool := (.node gPool1p32_pool32Part0230
    gPool1p32_pool32Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0235 : BasePool := (.node gPool1p32_pool32Part0227
    gPool1p32_pool32Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0236 : BasePool := (.leaf ⟨((-1075, 752, -4664), (-2000,
    4261, 1148), (4280, 2180,
    -635)), 2, 5, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0237 : BasePool := (.leaf ⟨((1925, 3836, 2248), (-4220,
    805,
    2240), (1400, -2848, 3661)),
    2, 5, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0238 : BasePool := (.node gPool1p32_pool32Part0236
    gPool1p32_pool32Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0239 : BasePool := (.leaf ⟨((-3365, -3332, -1024),
    (-2180,
    901, 4232), (-2720, 3400,
    -2125)), 2, 6, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0240 : BasePool := (.leaf ⟨((4315, -2144, -508), (320,
    1715,
    -4520), (2180, 3992, 1669)),
    2, 6, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0241 : BasePool := (.node gPool1p32_pool32Part0239
    gPool1p32_pool32Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0242 : BasePool := (.node gPool1p32_pool32Part0238
    gPool1p32_pool32Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0243 : BasePool := (.leaf ⟨((4835, 308, -44), (-220,
    3869,
    2908), (220, -2900,
    3875)), 2, 6, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0244 : BasePool := (.leaf ⟨((4795, 628, 296), (-460,
    4421,
    -1928), (-520, 1880, 4435)), 2,
    6, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0245 : BasePool := (.node gPool1p32_pool32Part0243
    gPool1p32_pool32Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0246 : BasePool := (.leaf ⟨((-3995, 2740, 80), (2380,
    3397,
    2504), (1360, 2104, -4147)), 2,
    6, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0247 : BasePool := (.leaf ⟨((3013, 2840, -2516), (-3400,
    595, -3400), (-1684, 3880, 2363)), 3, 2, 1,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0248 : BasePool := (.node gPool1p32_pool32Part0246
    gPool1p32_pool32Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0249 : BasePool := (.node gPool1p32_pool32Part0245
    gPool1p32_pool32Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0250 : BasePool := (.node gPool1p32_pool32Part0242
    gPool1p32_pool32Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0251 : BasePool := (.node gPool1p32_pool32Part0235
    gPool1p32_pool32Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0252 : BasePool := (.node gPool1p32_pool32Part0220
    gPool1p32_pool32Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0253 : BasePool := (.node gPool1p32_pool32Part0189
    gPool1p32_pool32Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0254 : BasePool := (.node gPool1p32_pool32Part0126
    gPool1p32_pool32Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0255 : BasePool := (.leaf ⟨((-3643, 340, 3176),
    (-1580, 3995, -2240), (-2776, -2720, -2893)), 3, 2, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0256 : BasePool := (.leaf ⟨((-157, -3740, -3076),
    (-3860, 1955, -2180), (2924, 2380, -3043)), 3, 2, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0257 : BasePool := (.node gPool1p32_pool32Part0255
    gPool1p32_pool32Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0258 : BasePool := (.leaf ⟨((3661, 1400, 2848),
    (2248, 1925, -3836), (-2240, 4220, 805)), 3, 2, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0259 : BasePool := (.leaf ⟨((4379, -1460, 1472), (1972,
    3995, -1904), (-640, 2320, 4205)), 3, 2, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0260 : BasePool := (.node gPool1p32_pool32Part0258
    gPool1p32_pool32Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0261 : BasePool := (.node gPool1p32_pool32Part0257
    gPool1p32_pool32Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0262 : BasePool := (.leaf ⟨((3805, 1220, 2740),
    (2956, -2275, -3092), (508, 4100, -2531)), 3, 2, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0263 : BasePool := (.leaf ⟨((-3355, 3220, -1360),
    (-3476, -2875, 1768), (368, 2200, 4301)), 3, 3, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0264 : BasePool := (.node gPool1p32_pool32Part0262
    gPool1p32_pool32Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0265 : BasePool := (.leaf ⟨((-3355, 2380, -2560),
    (844, 3995, 2608), (3392, 1360, -3181)), 3, 3, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0266 : BasePool := (.leaf ⟨((901, 4760, -68), (-1432,
    205,
    -4624), (-4540, 880, 1445)), 3, 3, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0267 : BasePool := (.node gPool1p32_pool32Part0265
    gPool1p32_pool32Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0268 : BasePool := (.node gPool1p32_pool32Part0264
    gPool1p32_pool32Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0269 : BasePool := (.node gPool1p32_pool32Part0261
    gPool1p32_pool32Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0270 : BasePool := (.leaf ⟨((845, 4480, 1640),
    (3616, 485, -3188), (-3112, 1780, -3259)), 3, 3, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0271 : BasePool := (.leaf ⟨((4475, -1220, 1400), (956,
    4645, 992), (-1592, -640, 4531)), 3, 3, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0272 : BasePool := (.node gPool1p32_pool32Part0270
    gPool1p32_pool32Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0273 : BasePool := (.leaf ⟨((-4429, -1760, 872), (128,
    -2405, -4204), (1960, -3820, 2245)), 3, 3, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0274 : BasePool := (.leaf ⟨((-2531, -2740, -3092), (508,
    -3805, 2956), (-4100, 1220, 2275)), 3, 3, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0275 : BasePool := (.node gPool1p32_pool32Part0273
    gPool1p32_pool32Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0276 : BasePool := (.node gPool1p32_pool32Part0272
    gPool1p32_pool32Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0277 : BasePool := (.leaf ⟨((-4627, 880, 1136),
    (-1360, -1445, -4420), (-464, -4540, 1627)), 3, 3, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0278 : BasePool := (.leaf ⟨((4573, -1540, 436),
    (-340, 355, 4820), (-1564, -4580, 227)), 3, 3, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0279 : BasePool := (.node gPool1p32_pool32Part0277
    gPool1p32_pool32Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0280 : BasePool := (.leaf ⟨((-1885, -620, -4420),
    (772, -4771, 340), (-4396, -572, 1955)), 3, 4, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0281 : BasePool := (.leaf ⟨((3805, -340, 2980), (2972,
    -221, -3820), (404, 4828, 35)), 3, 4, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0282 : BasePool := (.node gPool1p32_pool32Part0280
    gPool1p32_pool32Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0283 : BasePool := (.node gPool1p32_pool32Part0279
    gPool1p32_pool32Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0284 : BasePool := (.node gPool1p32_pool32Part0276
    gPool1p32_pool32Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0285 : BasePool := (.node gPool1p32_pool32Part0269
    gPool1p32_pool32Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0286 : BasePool := (.leaf ⟨((-2851,
    -3332, 2060), (-3860, 1955, -2180), (668, -2924, -3805)), 3, 4, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0287 : BasePool := (.leaf ⟨((1075, 4400,
    1720), (-2672, 2021, -3500), (-3896, -172, 2875)), 3, 4, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0288 : BasePool := (.node gPool1p32_pool32Part0286
    gPool1p32_pool32Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0289 : BasePool := (.leaf ⟨((-1915,
    -2180, -3880), (2692, -3931, 880), (-3544, -1808, 2765)), 3, 4, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0290 : BasePool := (.leaf ⟨((3995, 340,
    2720), (-2732, 101, 4000), (224, -4832, 275)), 3, 4, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0291 : BasePool := (.node gPool1p32_pool32Part0289
    gPool1p32_pool32Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0292 : BasePool := (.node gPool1p32_pool32Part0288
    gPool1p32_pool32Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0293 : BasePool := (.leaf ⟨((4067,
    2044, -1660), (-2444, 4067, -980), (980, 1660, 4445)), 3, 4, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0294 : BasePool := (.leaf ⟨((4741, -388,
    -920), (-700, -4475, -1720), (-712, 1816, -4435)), 3, 4, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0295 : BasePool := (.node gPool1p32_pool32Part0293
    gPool1p32_pool32Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0296 : BasePool := (.leaf ⟨((3451, 3332,
    -680), (1540, -2395, -3920), (-3032, 2576, -2765)), 3, 4, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0297 : BasePool := (.leaf ⟨((-2669, -3808,
    1360), (-2720, 485, -3980), (2992, -2956, -2405)), 3, 4, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0298 : BasePool := (.node gPool1p32_pool32Part0296
    gPool1p32_pool32Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0299 : BasePool := (.node gPool1p32_pool32Part0295
    gPool1p32_pool32Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0300 : BasePool := (.node gPool1p32_pool32Part0292
    gPool1p32_pool32Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0301 : BasePool := (.leaf ⟨((3995, -1460, -2320), (-1972,
    -4379, -640), (-1904, 1472, -4205)), 3, 4, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0302 : BasePool := (.leaf ⟨((3365, 1024, 3332), (2720,
    2125,
    -3400), (-2180, 4232, 901)), 3, 5, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0303 : BasePool := (.node gPool1p32_pool32Part0301
    gPool1p32_pool32Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0304 : BasePool := (.leaf ⟨((-4475, -388, 1816), (700,
    -4741, 712), (1720, 920, 4435)), 3, 5, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0305 : BasePool := (.leaf ⟨((-4315, 508, 2144), (2180,
    1669,
    3992), (-320, 4520, -1715)), 3, 5, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0306 : BasePool := (.node gPool1p32_pool32Part0304
    gPool1p32_pool32Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0307 : BasePool := (.node gPool1p32_pool32Part0303
    gPool1p32_pool32Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0308 : BasePool := (.leaf ⟨((845, 4480, 1640), (4000,
    -1573,
    2236), (2600, 964, -3973)), 3, 5, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0309 : BasePool := (.leaf ⟨((-4805, -40, -620), (520,
    2387,
    -4184), (340, -4216, -2363)), 3, 5, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0310 : BasePool := (.node gPool1p32_pool32Part0308
    gPool1p32_pool32Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0311 : BasePool := (.leaf ⟨((-3155, 1400, 3400), (920,
    -4037, 2516), (3560, 2284, 2363)), 3, 6, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0312 : BasePool := (.leaf ⟨((3245,
    -3272, 1496), (3560, 2629, -1972), (520, 2420, 4165)), 3, 6, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0313 : BasePool := (.node gPool1p32_pool32Part0311
    gPool1p32_pool32Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0314 : BasePool := (.node gPool1p32_pool32Part0310
    gPool1p32_pool32Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0315 : BasePool := (.node gPool1p32_pool32Part0307
    gPool1p32_pool32Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0316 : BasePool := (.node gPool1p32_pool32Part0300
    gPool1p32_pool32Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0317 : BasePool := (.node gPool1p32_pool32Part0285
    gPool1p32_pool32Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0318 : BasePool := (.leaf ⟨((3995, -2516, 1088), (-1580,
    -3685, -2720), (2240, 1888, -3859)), 3, 6,
    4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0319 : BasePool := (.leaf ⟨((2875, 3692, -1256), (-3500,
    3131, 1192), (1720, 200, 4525)), 3, 6, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0320 : BasePool := (.node gPool1p32_pool32Part0318
    gPool1p32_pool32Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0321 : BasePool := (.leaf ⟨((2995, 3584, 1288), (-1120,
    2395, -4060), (-3640, 2212, 2309)), 3, 6, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0322 : BasePool := (.leaf ⟨((-3365, -3376, 868), (3280,
    -3475, -800), (1180, 32, 4699)), 3, 6, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0323 : BasePool := (.node gPool1p32_pool32Part0321
    gPool1p32_pool32Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0324 : BasePool := (.node gPool1p32_pool32Part0320
    gPool1p32_pool32Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0325 : BasePool := (.leaf ⟨((-4091, 2312, -1180), (1640,
    595, -4520), (-2012, -4216, -1285)), 4, 1, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0326 : BasePool := (.leaf ⟨((-1075, -4400, 1720), (2992,
    731, 3740), (-3656, 1892, 2555)), 4, 1, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0327 : BasePool := (.node gPool1p32_pool32Part0325
    gPool1p32_pool32Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0328 : BasePool := (.leaf ⟨((35, 2980, 3820), (4748, 739,
    -620), (-964, 3748, -2915)), 4, 1, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0329 : BasePool := (.leaf ⟨((2501, 2968, -2900), (3560,
    205,
    3280), (2132, -3824, -2075)), 4, 1, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0330 : BasePool := (.node gPool1p32_pool32Part0328
    gPool1p32_pool32Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0331 : BasePool := (.node gPool1p32_pool32Part0327
    gPool1p32_pool32Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0332 : BasePool := (.node gPool1p32_pool32Part0324
    gPool1p32_pool32Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0333 : BasePool := (.leaf ⟨((-4421, -628, 1880), (460,
    -4795, -520), (1928, -296, 4435)), 4, 1, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0334 : BasePool := (.leaf ⟨((1955, 340, 4420), (3332,
    -3299,
    -1220), (2924, 3532, -1565)), 4, 1, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0335 : BasePool := (.node gPool1p32_pool32Part0333
    gPool1p32_pool32Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0336 : BasePool := (.leaf ⟨((-4091, -1180, 2312), (-2012,
    -1285, -4216), (1640, -4520, 595)), 4, 2, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0337 : BasePool := (.leaf ⟨((-35, -3820, -2980), (964,
    2915,
    -3748), (4748, -620, 739)), 4, 2, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0338 : BasePool := (.node gPool1p32_pool32Part0336
    gPool1p32_pool32Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0339 : BasePool := (.node gPool1p32_pool32Part0335
    gPool1p32_pool32Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0340 : BasePool := (.leaf ⟨((4421, -1880, 628), (-1928,
    -4435, 296), (460, -520, -4795)), 4, 2, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0341 : BasePool := (.leaf ⟨((1955, 4420, 340), (2924,
    -1565,
    3532), (3332, -1220, -3299)), 4, 2, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0342 : BasePool := (.node gPool1p32_pool32Part0340
    gPool1p32_pool32Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0343 : BasePool := (.leaf ⟨((1613, -1760, 4216), (-2560,
    3355, 2380), (-3784, -3020, 187)), 4, 3, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0344 : BasePool := (.leaf ⟨((2077,
    -340, 4364), (-4060, -1955, 1780), (1636, -4420, -1123)), 4, 3, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0345 : BasePool := (.node gPool1p32_pool32Part0343
    gPool1p32_pool32Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0346 : BasePool := (.node gPool1p32_pool32Part0342
    gPool1p32_pool32Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0347 : BasePool := (.node gPool1p32_pool32Part0339
    gPool1p32_pool32Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0348 : BasePool := (.node gPool1p32_pool32Part0332
    gPool1p32_pool32Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0349 : BasePool := (.leaf ⟨((-1915, -1220, -4280), (1796,
    -4475, 472), (-4072, -1400, 2221)), 4, 3,
    5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0350 : BasePool := (.leaf ⟨((-3923, -1720, 2264), (2840,
    -2555, 2980), (136, 3740, 3077)), 4, 3, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0351 : BasePool := (.node gPool1p32_pool32Part0349
    gPool1p32_pool32Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0352 : BasePool := (.leaf ⟨((595, 4520, 1640), (-4216,
    1285,
    -2012), (-2312, -1180, 4091)), 4, 3, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0353 : BasePool := (.leaf ⟨((-1613, -4216, 1760), (-3784,
    187, -3020), (2560, -2380, -3355)), 4, 4, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0354 : BasePool := (.node gPool1p32_pool32Part0352
    gPool1p32_pool32Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0355 : BasePool := (.node gPool1p32_pool32Part0351
    gPool1p32_pool32Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0356 : BasePool := (.leaf ⟨((-3923, 2264, -1720), (-136,
    -3077, -3740), (-2840, -2980, 2555)), 4,
    4, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0357 : BasePool := (.leaf ⟨((-2363, -4216, -340), (4184,
    -2387, 520), (-620, -40, 4805)), 4, 4, 8,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0358 : BasePool := (.node gPool1p32_pool32Part0356
    gPool1p32_pool32Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0359 : BasePool := (.leaf ⟨((1285, 920, 4580), (-1768,
    -4301, 1360), (4324, -2032, -805)), 4, 4, 16,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0360 : BasePool := (.leaf ⟨((4403, -1904, -680), (1904,
    4453, -140), (680, -140, 4795)), 4, 4, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0361 : BasePool := (.node gPool1p32_pool32Part0359
    gPool1p32_pool32Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0362 : BasePool := (.node gPool1p32_pool32Part0358
    gPool1p32_pool32Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0363 : BasePool := (.node gPool1p32_pool32Part0355
    gPool1p32_pool32Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0364 : BasePool := (.leaf ⟨((4645, -220, -1360), (220,
    -4603, 1496), (-1360, -1496, -4403)),
    4, 5, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0365 : BasePool := (.leaf ⟨((2725, 2576, 3068), (3280,
    -3565, 80), (2300, 2032, -3749)), 4, 5, 6,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0366 : BasePool := (.node gPool1p32_pool32Part0364
    gPool1p32_pool32Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0367 : BasePool := (.leaf ⟨((-1925, -3652, -2536), (4100,
    -389, -2552), (1720, -3160, 3245)), 4, 5,
    6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0368 : BasePool := (.leaf ⟨((5, -3740, -3080), (220,
    3077,
    -3736), (4840, -136, 173)), 4, 6, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0369 : BasePool := (.node gPool1p32_pool32Part0367
    gPool1p32_pool32Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0370 : BasePool := (.node gPool1p32_pool32Part0366
    gPool1p32_pool32Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0371 : BasePool := (.leaf ⟨((4805, 520, 340), (40, 2387,
    -4216), (-620, 4184, 2363)), 4, 6, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0372 : BasePool := (.leaf ⟨((-2725, -3068, -2576), (2300,
    -3749, 2032), (-3280, -80, 3565)), 4, 6, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0373 : BasePool := (.node gPool1p32_pool32Part0371
    gPool1p32_pool32Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0374 : BasePool := (.leaf ⟨((1925, 2536, 3652), (-1720,
    -3245, 3160), (4100, -2552, -389)), 4, 6, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0375 : BasePool := (.leaf ⟨((1615, 3230, 3230), (-4522,
    1615, 646), (-646, -3230, 3553)), 4, 3, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0376 : BasePool := (.node gPool1p32_pool32Part0374
    gPool1p32_pool32Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0377 : BasePool := (.node gPool1p32_pool32Part0373
    gPool1p32_pool32Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0378 : BasePool := (.node gPool1p32_pool32Part0370
    gPool1p32_pool32Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0379 : BasePool := (.node gPool1p32_pool32Part0363
    gPool1p32_pool32Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0380 : BasePool := (.node gPool1p32_pool32Part0348
    gPool1p32_pool32Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0381 : BasePool := (.node gPool1p32_pool32Part0317
    gPool1p32_pool32Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0382 : BasePool := (.leaf ⟨((2565, -228, 4104), (3420,
    -2565, -2280), (2280,
    4104, -1197)), 0, 6, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0383 : BasePool := (.leaf ⟨((1615, -4370, -1330), (-3230,
    -95, -3610), (3230, 2090,
    -2945)), 2, 0, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0384 : BasePool := (.node gPool1p32_pool32Part0382
    gPool1p32_pool32Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0385 : BasePool := (.leaf ⟨((-285, -684, -4788), (-3420,
    -3363, 684), (-3420,
    3420, -285)), 0, 6, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0386 : BasePool := (.leaf ⟨((-285, 684, 4788), (3420,
    -3363,
    684), (3420, 3420,
    -285)), 0, 6, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0387 : BasePool := (.node gPool1p32_pool32Part0385
    gPool1p32_pool32Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0388 : BasePool := (.node gPool1p32_pool32Part0384
    gPool1p32_pool32Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0389 : BasePool := (.leaf ⟨((-3995, -2720, -340), (-1360,
    1445, 4420),
    (-2380, 3740, -1955)), 2, 0, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0390 : BasePool := (.leaf ⟨((-1377, 4590, -714), (-1530,
    255, 4590), (4386,
    1530, 1377)), 0, 3, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0391 : BasePool := (.node gPool1p32_pool32Part0389
    gPool1p32_pool32Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0392 : BasePool := (.leaf ⟨((-3825, -2550, 1530), (2958,
    -3519, 1530), (306,
    2142, 4335)), 0, 4, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0393 : BasePool := (.leaf ⟨((1955, -4420, -340), (-340,
    221,
    -4828), (4420, 1972,
    -221)), 1, 6, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0394 : BasePool := (.node gPool1p32_pool32Part0392
    gPool1p32_pool32Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0395 : BasePool := (.node gPool1p32_pool32Part0391
    gPool1p32_pool32Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0396 : BasePool := (.node gPool1p32_pool32Part0388
    gPool1p32_pool32Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0397 : BasePool := (.leaf ⟨((-255, -4590, -1530), (-3330,
    -945,
    3390), (-3510, 1230, -3105)), 0, 0, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0398 : BasePool := (.leaf ⟨((-495, -2790, -3930), (-4230,
    2145, -990),
    (2310, 3330, -2655)), 0, 0, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0399 : BasePool := (.node gPool1p32_pool32Part0397
    gPool1p32_pool32Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0400 : BasePool := (.leaf ⟨((-595, -3400, -3400), (-4760,
    901, -68),
    (680, 3332, -3451)), 1, 6, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0401 : BasePool := (.leaf ⟨((-255, 4770, 810), (1530,
    849,
    -4518), (-4590, 18,
    -1551)), 0, 5, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0402 : BasePool := (.node gPool1p32_pool32Part0400
    gPool1p32_pool32Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0403 : BasePool := (.node gPool1p32_pool32Part0399
    gPool1p32_pool32Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0404 : BasePool := (.leaf ⟨((1935, -2070, -3930), (-1530,
    -4335, 1530),
    (-4170, 630, -2385)), 0, 0, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0405 : BasePool := (.leaf ⟨((-1925, -4220, 1400), (4100,
    -2275, -1220), (1720,
    700, 4475)), 2, 0, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0406 : BasePool := (.node gPool1p32_pool32Part0404
    gPool1p32_pool32Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0407 : BasePool := (.leaf ⟨((1925, -1400, 4220), (-1720,
    -4475, -700), (4100,
    -1220, -2275)), 3, 0, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0408 : BasePool := (.leaf ⟨((-1935, 3726, 2418), (3930,
    207,
    2826), (2070, 3090,
    -3105)), 0, 5, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0409 : BasePool := (.node gPool1p32_pool32Part0407
    gPool1p32_pool32Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0410 : BasePool := (.node gPool1p32_pool32Part0406
    gPool1p32_pool32Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0411 : BasePool := (.node gPool1p32_pool32Part0403
    gPool1p32_pool32Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0412 : BasePool := (.node gPool1p32_pool32Part0396
    gPool1p32_pool32Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0413 : BasePool := (.leaf ⟨((255, 4590, -1530), (-4770,
    495, 690), (810, 1470, 4545)), 0, 0, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0414 : BasePool := (.leaf ⟨((3995, 80, 2740), (2720, 485,
    -3980),
    (-340, 4820, 355)), 2, 0, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0415 : BasePool := (.node gPool1p32_pool32Part0413
    gPool1p32_pool32Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0416 : BasePool := (.leaf ⟨((1955, 3740, 2380), (3740, 5,
    -3080),
    (-2380, 3080, -2885)), 2, 0, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0417 : BasePool := (.leaf ⟨((3519, -1530, 2958), (3090,
    3105, -2070),
    (-1242, 3390, 3231)), 0, 3, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0418 : BasePool := (.node gPool1p32_pool32Part0416
    gPool1p32_pool32Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0419 : BasePool := (.node gPool1p32_pool32Part0415
    gPool1p32_pool32Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0420 : BasePool := (.leaf ⟨((-495, -4590, -1470), (-2310,
    -1071, 4122), (-4230, 1122, -2079)), 0, 5, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0421 : BasePool := (.leaf ⟨((495, -2310, -4230), (-4590,
    1071,
    -1122), (1470, 4122, -2079)), 0, 5, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0422 : BasePool := (.node gPool1p32_pool32Part0420
    gPool1p32_pool32Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0423 : BasePool := (.leaf ⟨((-495, 4554, -1578), (-690,
    1503, 4554), (4770, 690, 495)), 0, 5, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0424 : BasePool := (.leaf ⟨((-2145, -3978, -1746), (3330,
    -255,
    -3510), (2790, -2754, 2847)), 0, 6, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0425 : BasePool := (.node gPool1p32_pool32Part0423
    gPool1p32_pool32Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0426 : BasePool := (.node gPool1p32_pool32Part0422
    gPool1p32_pool32Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0427 : BasePool := (.node gPool1p32_pool32Part0419
    gPool1p32_pool32Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0428 : BasePool := (.leaf ⟨((495, 1470, 4590),
    (4230, 2079, -1122), (-2310, 4122, -1071)), 0, 6, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0429 : BasePool := (.leaf ⟨((-4305, 198, -2214), (1170,
    4305, -1890), (1890, -2214, -3873)), 0, 6, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0430 : BasePool := (.node gPool1p32_pool32Part0428
    gPool1p32_pool32Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0431 : BasePool := (.leaf ⟨((2245, -872, 4204), (1960,
    4429, -128), (-3820, 1760, 2405)), 1, 5, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0432 : BasePool := (.leaf ⟨((1715, 2144, 3992), (-320,
    4315,
    -2180), (-4520, 508, 1669)), 1, 5, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0433 : BasePool := (.node gPool1p32_pool32Part0431
    gPool1p32_pool32Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0434 : BasePool := (.node gPool1p32_pool32Part0430
    gPool1p32_pool32Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0435 : BasePool := (.leaf ⟨((-3995, -1580, -2240),
    (-340, -3643, 3176), (-2720, 2776, 2893)), 1, 5, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0436 : BasePool := (.leaf ⟨((3995, 2240, 1580), (-2720,
    2893, 2776), (340, -3176, 3643)), 1, 6, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0437 : BasePool := (.node gPool1p32_pool32Part0435
    gPool1p32_pool32Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0438 : BasePool := (.leaf ⟨((-3077, 3400, -1564),
    (-1880, -3155, -3160), (-3236, -1400, 3323)), 2, 3, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0439 : BasePool := (.leaf ⟨((-3475, -2608, -2144),
    (-2000, 4069, -1708), (2720, -340, -3995)), 2, 5, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0440 : BasePool := (.node gPool1p32_pool32Part0438
    gPool1p32_pool32Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0441 : BasePool := (.node gPool1p32_pool32Part0437
    gPool1p32_pool32Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0442 : BasePool := (.node gPool1p32_pool32Part0434
    gPool1p32_pool32Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0443 : BasePool := (.node gPool1p32_pool32Part0427
    gPool1p32_pool32Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0444 : BasePool := (.node gPool1p32_pool32Part0412
    gPool1p32_pool32Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0445 : BasePool := (.leaf ⟨((-4573, 1564, -340), (1036,
    3677, 2980), (1220, 2740, -3805)), 3, 4, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0446 : BasePool := (.leaf ⟨((-3077, -1564, 3400), (3236,
    -3323, 1400), (1880, 3160, 3155)), 3, 4, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0447 : BasePool := (.node gPool1p32_pool32Part0445
    gPool1p32_pool32Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0448 : BasePool := (.leaf ⟨((3475, 2144, 2608), (-2720,
    3995, 340), (-2000, -1708, 4069)), 3, 6, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0449 : BasePool := (.leaf ⟨((925, -868, 4676), (3500,
    -3101,
    -1268), (3220, 3620, 35)), 4, 5, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0450 : BasePool := (.node gPool1p32_pool32Part0448
    gPool1p32_pool32Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0451 : BasePool := (.node gPool1p32_pool32Part0447
    gPool1p32_pool32Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0452 : BasePool := (.leaf ⟨((-595, 4024, 2632), (680,
    -2555,
    4060), (4760, 868, -251)), 4, 5, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0453 : BasePool := (.leaf ⟨((2565, 228, -4104), (-3420,
    -2565, -2280), (-2280, 4104, -1197)), 0, 6, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0454 : BasePool := (.node gPool1p32_pool32Part0452
    gPool1p32_pool32Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0455 : BasePool := (.leaf ⟨((205, 4760, -880), (-2840,
    -595,
    -3880), (-3920, 680, 2765)), 4, 0, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0456 : BasePool := (.leaf ⟨((-3995, -1360, 2380), (2720,
    -1445, 3740), (-340, 4420, 1955)), 3, 0, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0457 : BasePool := (.node gPool1p32_pool32Part0455
    gPool1p32_pool32Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0458 : BasePool := (.node gPool1p32_pool32Part0454
    gPool1p32_pool32Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0459 : BasePool := (.node gPool1p32_pool32Part0451
    gPool1p32_pool32Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0460 : BasePool := (.leaf ⟨((1935, -2070, 3930), (-1530,
    -4335, -1530), (4170, -630, -2385)), 0, 0,
    10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0461 : BasePool := (.leaf ⟨((-3825, -2958, 306), (-1530,
    2385, 3930), (-2550, 3006, -2817)), 0, 5, 18,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0462 : BasePool := (.node gPool1p32_pool32Part0460
    gPool1p32_pool32Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0463 : BasePool := (.leaf ⟨((-4845, 0, 0), (0, 2907,
    -3876),
    (0, -3876, -2907)), 0, 6, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0464 : BasePool := (.leaf ⟨((-2565, -2280, 3420), (4104,
    -1197, 2280), (-228, 4104, 2565)), 0, 4, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0465 : BasePool := (.node gPool1p32_pool32Part0463
    gPool1p32_pool32Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0466 : BasePool := (.node gPool1p32_pool32Part0462
    gPool1p32_pool32Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0467 : BasePool := (.leaf ⟨((2145, 2790, -3330), (-4230,
    495, -2310), (-990, 3930, 2655)), 0, 0, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0468 : BasePool := (.leaf ⟨((901, 3640, -3068), (1768,
    -3155, -3224), (-4420, -520, -1915)), 1, 3, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0469 : BasePool := (.node gPool1p32_pool32Part0467
    gPool1p32_pool32Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0470 : BasePool := (.leaf ⟨((3995, 1580, 2240), (2516,
    -3685, -1888), (1088, 2720, -3859)), 1, 3, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0471 : BasePool := (.leaf ⟨((3995, 2240, 1580), (1088,
    -3859, 2720), (2516, -1888, -3685)), 1, 4, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0472 : BasePool := (.node gPool1p32_pool32Part0470
    gPool1p32_pool32Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0473 : BasePool := (.node gPool1p32_pool32Part0469
    gPool1p32_pool32Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0474 : BasePool := (.node gPool1p32_pool32Part0466
    gPool1p32_pool32Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0475 : BasePool := (.node gPool1p32_pool32Part0459
    gPool1p32_pool32Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0476 : BasePool := (.leaf ⟨((-4165, 520, 2420), (2312,
    2509,
    3440), (-884, 4112,
    -2405)), 3, 4, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0477 : BasePool := (.leaf ⟨((-157, 3860, -2924), (3740,
    1955, 2380), (3076, -2180,
    -3043)), 2, 3, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0478 : BasePool := (.node gPool1p32_pool32Part0476
    gPool1p32_pool32Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0479 : BasePool := (.leaf ⟨((255, -810, -4770), (-1530,
    -4545, 690), (-4590, 1470,
    -495)), 0, 0, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0480 : BasePool := (.leaf ⟨((63, -1134, 4710), (-4170,
    2385,
    630), (-2466, -4062, -945)),
    0, 4, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0481 : BasePool := (.node gPool1p32_pool32Part0479
    gPool1p32_pool32Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0482 : BasePool := (.node gPool1p32_pool32Part0478
    gPool1p32_pool32Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0483 : BasePool := (.leaf ⟨((157, 2924, -3860), (3076,
    -3043, -2180), (-3740,
    -2380, -1955)), 3, 4, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0484 : BasePool := (.leaf ⟨((-4335, -1530, -1530), (2142,
    -3519, -2550), (-306,
    -2958, 3825)), 0, 1, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0485 : BasePool := (.node gPool1p32_pool32Part0483
    gPool1p32_pool32Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0486 : BasePool := (.leaf ⟨((-3519, 2550, 2142), (-2958,
    -3825, -306),
    (1530, -1530, 4335)), 0, 3, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0487 : BasePool := (.leaf ⟨((-1377, 4386, -1530), (-714,
    1377, 4590), (4590,
    1530, 255)), 0, 4, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0488 : BasePool := (.node gPool1p32_pool32Part0486
    gPool1p32_pool32Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0489 : BasePool := (.node gPool1p32_pool32Part0485
    gPool1p32_pool32Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0490 : BasePool := (.node gPool1p32_pool32Part0482
    gPool1p32_pool32Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0491 : BasePool := (.leaf ⟨((2363, -4216, 340), (3400,
    2125,
    2720), (-2516, -1088, 3995)), 2, 1, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0492 : BasePool := (.leaf ⟨((2945, -3610, 1330), (3838,
    2641, -1330),
    (266, 1862, 4465)), 2, 4, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0493 : BasePool := (.node gPool1p32_pool32Part0491
    gPool1p32_pool32Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0494 : BasePool := (.leaf ⟨((1615, -4370, 1330), (4522,
    1729, 190),
    (-646, 1178, 4655)), 1, 4, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0495 : BasePool := (.leaf ⟨((-3969, 2742, -450), (-2142,
    -3519, -2550),
    (-1770, -1890, 4095)), 0, 4, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0496 : BasePool := (.node gPool1p32_pool32Part0494
    gPool1p32_pool32Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0497 : BasePool := (.node gPool1p32_pool32Part0493
    gPool1p32_pool32Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0498 : BasePool := (.leaf ⟨((2725, 220, 4000), (2300,
    3875,
    -1780), (-3280, 2900, 2075)), 1, 0, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0499 : BasePool := (.leaf ⟨((2915, -2420, 3020), (-3820,
    -2405, 1760),
    (620, -3440, -3355)), 3, 0, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0500 : BasePool := (.node gPool1p32_pool32Part0498
    gPool1p32_pool32Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0501 : BasePool := (.leaf ⟨((2385, 3930, 1530), (3006,
    -2817, 2550),
    (2958, -306, -3825)), 0, 1, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0502 : BasePool := (.leaf ⟨((-495, -4770, 690), (-1578,
    -495, -4554), (4554,
    -690, -1503)), 0, 2, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0503 : BasePool := (.node gPool1p32_pool32Part0501
    gPool1p32_pool32Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0504 : BasePool := (.node gPool1p32_pool32Part0500
    gPool1p32_pool32Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0505 : BasePool := (.node gPool1p32_pool32Part0497
    gPool1p32_pool32Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0506 : BasePool := (.node gPool1p32_pool32Part0490
    gPool1p32_pool32Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0507 : BasePool := (.node gPool1p32_pool32Part0475
    gPool1p32_pool32Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0508 : BasePool := (.node gPool1p32_pool32Part0444
    gPool1p32_pool32Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0509 : BasePool := (.node gPool1p32_pool32Part0381
    gPool1p32_pool32Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p32_pool32Part0510 : BasePool := (.node gPool1p32_pool32Part0254
    gPool1p32_pool32Part0509)

/-- Generated certificate root. -/
noncomputable def pool32 : BasePool := gPool1p32_pool32Part0510

theorem pool32_ok : poolValid 17 19 dirs17 dirs19 pool32 = true := by
  decide +kernel

end Sun273568.Quad.Geo1
