/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable1

/-! # Quad Geo Pool1p16 -/

@[expose] public section

namespace Sun273568.Quad.Geo1
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool16` for the quad geo pool1p16 case. -/
noncomputable abbrev gPool1p16_pool16Part0000 : BasePool := (.leaf ⟨((3397, 2504, -2380), (-2104,
    4147, 1360), (2740, 80, 3995)), 4, 4, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0001 : BasePool := (.leaf ⟨((3805, 1460, -2620), (2588,
    541,
    4060),
    (1516, -4588, -355)), 4, 4, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0002 : BasePool := (.node gPool1p16_pool16Part0000
    gPool1p16_pool16Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0003 : BasePool := (.leaf ⟨((-403, -4496, -1760), (-2704,
    -1253,
    3820), (-4000, 1300, -2405)), 4, 4, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0004 : BasePool := (.leaf ⟨((1925, -4100, 1720), (-3652,
    -389, 3160),
    (-2536, -2552, -3245)), 4, 4, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0005 : BasePool := (.node gPool1p16_pool16Part0003
    gPool1p16_pool16Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0006 : BasePool := (.node gPool1p16_pool16Part0002
    gPool1p16_pool16Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0007 : BasePool := (.leaf ⟨((205, -4840, 80), (488, -59,
    -4820), (4816, 212, 485)), 4, 4, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0008 : BasePool := (.leaf ⟨((1757, 3124, -3260), (4324,
    -157, 2180),
    (1300, -3700, -2845)), 4, 4, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0009 : BasePool := (.node gPool1p16_pool16Part0007
    gPool1p16_pool16Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0010 : BasePool := (.leaf ⟨((-35, 4580, 1580), (-628,
    -1571,
    4540),
    (4804, -172, 605)), 4, 4, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0011 : BasePool := (.leaf ⟨((4667, 1144, -620), (56,
    -2483,
    -4160), (-1300,
    4000, -2405)), 4, 4, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0012 : BasePool := (.node gPool1p16_pool16Part0010
    gPool1p16_pool16Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0013 : BasePool := (.node gPool1p16_pool16Part0009
    gPool1p16_pool16Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0014 : BasePool := (.node gPool1p16_pool16Part0006
    gPool1p16_pool16Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0015 : BasePool := (.leaf ⟨((493, -4624, -1360), (-3376,
    -1307, 3220), (-3440, 620, -3355)), 4, 4, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0016 : BasePool := (.leaf ⟨((1741, 4112, 1880), (-1360,
    -1445,
    4420), (4312, -2116, 635)), 4, 4, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0017 : BasePool := (.node gPool1p16_pool16Part0015
    gPool1p16_pool16Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0018 : BasePool := (.leaf ⟨((2363, -4184, -620), (-4216,
    -2387, 40), (-340, 520, -4805)), 4, 4, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0019 : BasePool := (.leaf ⟨((3451, 3032, -1540), (-680,
    2765,
    3920), (3332, -2576, 2395)), 4, 4, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0020 : BasePool := (.node gPool1p16_pool16Part0018
    gPool1p16_pool16Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0021 : BasePool := (.node gPool1p16_pool16Part0017
    gPool1p16_pool16Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0022 : BasePool := (.leaf ⟨((-4315, -2144, 508),
    (320, -1715, -4520), (2180, -3992, 1669)), 4, 5, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0023 : BasePool := (.leaf ⟨((4205, 1264, -2048), (-880,
    4645, 1060), (2240, -548, 4261)), 4, 5, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0024 : BasePool := (.node gPool1p16_pool16Part0022
    gPool1p16_pool16Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0025 : BasePool := (.leaf ⟨((-485, -4564, -1552),
    (-4820, 485, 80), (80, 1552, -4589)), 4, 5, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0026 : BasePool := (.leaf ⟨((1445, -4160, 2020), (2720,
    -947, -3896), (3740, 2296, 2053)), 4, 5, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0027 : BasePool := (.node gPool1p16_pool16Part0025
    gPool1p16_pool16Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0028 : BasePool := (.node gPool1p16_pool16Part0024
    gPool1p16_pool16Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0029 : BasePool := (.node gPool1p16_pool16Part0021
    gPool1p16_pool16Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0030 : BasePool := (.node gPool1p16_pool16Part0014
    gPool1p16_pool16Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0031 : BasePool := (.leaf ⟨((-3635, -2992, -1144), (880,
    731, -4708), (3080, -3740, -5)), 4, 6, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0032 : BasePool := (.leaf ⟨((2405,
    2956, 2992), (3980, -485, -2720), (-1360, 3808, -2669)), 4, 6, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0033 : BasePool := (.node gPool1p16_pool16Part0031
    gPool1p16_pool16Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0034 : BasePool := (.leaf ⟨((1285,
    2012, -4216), (1180, 4091, 2312), (4520, -1640, 595)), 4, 6, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0035 : BasePool := (.leaf ⟨((-275, -4576,
    1568), (-2720, 1445, 3740), (-4000, -668, -2651)), 4, 6, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0036 : BasePool := (.node gPool1p16_pool16Part0034
    gPool1p16_pool16Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0037 : BasePool := (.node gPool1p16_pool16Part0033
    gPool1p16_pool16Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0038 : BasePool := (.leaf ⟨((1445, -4112, 2116), (1360,
    -1741, -4312), (4420, 1880, 635)), 4, 6, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0039 : BasePool := (.leaf ⟨((-2907, -3876, 0), (3420,
    -2565,
    2280), (-1824, 1368, 4275)), 0, 1, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0040 : BasePool := (.node gPool1p16_pool16Part0038
    gPool1p16_pool16Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0041 : BasePool := (.leaf ⟨((-1071, -3978, -2550),
    (-4590,
    255, 1530), (-1122, 2754, -3825)), 0, 1, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0042 : BasePool := (.leaf ⟨((2831, -3230, 2242), (1558,
    -1615, -4294), (3610, 3230, 95)), 4, 3, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0043 : BasePool := (.node gPool1p16_pool16Part0041
    gPool1p16_pool16Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0044 : BasePool := (.node gPool1p16_pool16Part0040
    gPool1p16_pool16Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0045 : BasePool := (.node gPool1p16_pool16Part0037
    gPool1p16_pool16Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0046 : BasePool := (.leaf ⟨((3553, -646, 3230), (2546,
    3553,
    -2090), (-2090, 3230, 2945)), 4, 1, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0047 : BasePool := (.leaf ⟨((-1615, -4370, 1330), (-646,
    1615, 4522), (-4522, 1330, -1121)), 4, 2, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0048 : BasePool := (.node gPool1p16_pool16Part0046
    gPool1p16_pool16Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0049 : BasePool := (.leaf ⟨((1121, 4522, 1330), (-1330,
    1615, -4370), (-4522, 646, 1615)), 4, 4, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0050 : BasePool := (.leaf ⟨((3995, 2380, 1360), (-1972,
    4165, -1496), (-1904, 680, 4403)), 4, 2, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0051 : BasePool := (.node gPool1p16_pool16Part0049
    gPool1p16_pool16Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0052 : BasePool := (.node gPool1p16_pool16Part0048
    gPool1p16_pool16Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0053 : BasePool := (.leaf ⟨((1309, -4012, -2380), (-2788,
    1309, -3740), (3740, 2380, -1955)), 4, 4, 0,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0054 : BasePool := (.leaf ⟨((-2405, -1760, 3820), (3440,
    -3355, 620), (2420, 3020, 2915)), 1, 0, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0055 : BasePool := (.node gPool1p16_pool16Part0053
    gPool1p16_pool16Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0056 : BasePool := (.leaf ⟨((-3105, -1230, 3510), (-3390,
    -945, -3330), (1530, -4590, -255)), 0, 0, 14,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0057 : BasePool := (.leaf ⟨((-1445, -4420, -1360), (68,
    -1445, 4624), (-4624, 1360, 493)), 4, 2, 0,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0058 : BasePool := (.node gPool1p16_pool16Part0056
    gPool1p16_pool16Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0059 : BasePool := (.node gPool1p16_pool16Part0055
    gPool1p16_pool16Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0060 : BasePool := (.node gPool1p16_pool16Part0052
    gPool1p16_pool16Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0061 : BasePool := (.node gPool1p16_pool16Part0045
    gPool1p16_pool16Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0062 : BasePool := (.node gPool1p16_pool16Part0030
    gPool1p16_pool16Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0063 : BasePool := (.leaf ⟨((2555, 1960, -3620), (-2840,
    -2245,
    -3220), (-2980, 3820, -35)), 4, 0, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0064 : BasePool := (.leaf ⟨((3375, 3150, -1470), (-3150,
    1905, -3150),
    (-1470, 3150, 3375)), 0, 0, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0065 : BasePool := (.node gPool1p16_pool16Part0063
    gPool1p16_pool16Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0066 : BasePool := (.leaf ⟨((-945, 3330, -3390), (4590,
    -255, -1530),
    (-1230, -3510, -3105)), 0, 0, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0067 : BasePool := (.leaf ⟨((-805, -4720, 740), (4480,
    -485,
    1780), (-1660,
    980, 4445)), 1, 0, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0068 : BasePool := (.node gPool1p16_pool16Part0066
    gPool1p16_pool16Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0069 : BasePool := (.node gPool1p16_pool16Part0065
    gPool1p16_pool16Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0070 : BasePool := (.leaf ⟨((-3485, 3220, -980), (-2380,
    -3355,
    -2560), (-2380, -1360, 3995)), 1, 0, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0071 : BasePool := (.leaf ⟨((-3565, 3280, -80), (80, 205,
    4840),
    (3280, 3560, -205)), 4, 0, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0072 : BasePool := (.node gPool1p16_pool16Part0070
    gPool1p16_pool16Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0073 : BasePool := (.leaf ⟨((-2125, -800, -4280), (-2720,
    -3475, 2000),
    (-3400, 3280, 1075)), 4, 0, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0074 : BasePool := (.leaf ⟨((-2125, 800, 4280), (2720,
    -3475, 2000), (3400,
    3280, 1075)), 1, 0, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0075 : BasePool := (.node gPool1p16_pool16Part0073
    gPool1p16_pool16Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0076 : BasePool := (.node gPool1p16_pool16Part0072
    gPool1p16_pool16Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0077 : BasePool := (.node gPool1p16_pool16Part0069
    gPool1p16_pool16Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0078 : BasePool := (.leaf ⟨((-3485, -3220, 980), (2380,
    -3355, -2560), (2380, -1360, 3995)), 4, 0, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0079 : BasePool := (.leaf ⟨((-2097, 4254, 990), (2070,
    1935,
    -3930), (-3846, -1278, -2655)), 0, 1, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0080 : BasePool := (.node gPool1p16_pool16Part0078
    gPool1p16_pool16Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0081 : BasePool := (.leaf ⟨((4257, -630, 2226), (2226,
    2385, -3582), (-630, 4170, 2385)), 0, 2, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0082 : BasePool := (.leaf ⟨((945, 630, 4710), (4062,
    2385,
    -1134), (-2466, 4170, -63)), 0, 2, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0083 : BasePool := (.node gPool1p16_pool16Part0081
    gPool1p16_pool16Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0084 : BasePool := (.node gPool1p16_pool16Part0080
    gPool1p16_pool16Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0085 : BasePool := (.leaf ⟨((-2655, -3330, -2310),
    (-3738, 945, 2934), (-1566, 3390, -3087)), 0, 3, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0086 : BasePool := (.leaf ⟨((4805, 340, 520), (340, 1955,
    -4420), (-520, 4420, 1915)), 4, 0, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0087 : BasePool := (.node gPool1p16_pool16Part0085
    gPool1p16_pool16Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0088 : BasePool := (.leaf ⟨((-2405, 2000, -3700), (-4000,
    -2405, 1300), (-1300, 3700, 2845)), 4, 0, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0089 : BasePool := (.leaf ⟨((609, -4338, -2070), (4662,
    1041,
    -810), (1170, -1890, 4305)), 0, 1, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0090 : BasePool := (.node gPool1p16_pool16Part0088
    gPool1p16_pool16Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0091 : BasePool := (.node gPool1p16_pool16Part0087
    gPool1p16_pool16Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0092 : BasePool := (.node gPool1p16_pool16Part0084
    gPool1p16_pool16Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0093 : BasePool := (.node gPool1p16_pool16Part0077
    gPool1p16_pool16Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0094 : BasePool := (.leaf ⟨((-2655,
    3330, 2310), (3738, 945, 2934), (1566, 3390, -3087)), 0, 2, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0095 : BasePool := (.leaf ⟨((-2529, -3930,
    1278), (-4050, 2655, 150), (-822, -990, -4671)), 0, 2, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0096 : BasePool := (.node gPool1p16_pool16Part0094
    gPool1p16_pool16Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0097 : BasePool := (.leaf ⟨((3951, 2790,
    -282), (690, -495, 4770), (2718, -3930, -801)), 0, 2, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0098 : BasePool := (.leaf ⟨((-3087, 3390, -1566),
    (-2934, -945, 3738), (2310, 3330, 2655)), 0, 2, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0099 : BasePool := (.node gPool1p16_pool16Part0097
    gPool1p16_pool16Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0100 : BasePool := (.node gPool1p16_pool16Part0096
    gPool1p16_pool16Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0101 : BasePool := (.leaf ⟨((-4239,
    -1230, 1998), (-810, -3105, -3630), (2202, -3510, 2511)), 0, 2, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0102 : BasePool := (.leaf ⟨((-207,
    -3930, -2826), (-3726, 1935, -2418), (3090, 2070, -3105)), 0, 2, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0103 : BasePool := (.node gPool1p16_pool16Part0101
    gPool1p16_pool16Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0104 : BasePool := (.leaf ⟨((-1521, 450, -4578), (-2310,
    4095, 1170), (3978, 2550, -1071)), 0, 2, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0105 : BasePool := (.leaf ⟨((-495, -4770, -690), (-1578,
    -495, 4554), (-4554, 690, -1503)), 0, 3, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0106 : BasePool := (.node gPool1p16_pool16Part0104
    gPool1p16_pool16Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0107 : BasePool := (.node gPool1p16_pool16Part0103
    gPool1p16_pool16Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0108 : BasePool := (.node gPool1p16_pool16Part0100
    gPool1p16_pool16Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0109 : BasePool := (.leaf ⟨((3969, -810, 2658), (1470,
    4545,
    -810), (-2358, 1470, 3969)), 0, 3, 8,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0110 : BasePool := (.leaf ⟨((945, -630, -4710), (-4062,
    2385, -1134), (2466, 4170, -63)), 0, 3, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0111 : BasePool := (.node gPool1p16_pool16Part0109
    gPool1p16_pool16Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0112 : BasePool := (.leaf ⟨((4305, -2070, 810), (2142,
    4335,
    -306), (-594, 630, 4767)), 0, 3, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0113 : BasePool := (.leaf ⟨((3393, -2574, 2310), (-2310,
    -4095, -1170), (2574, -282, -4095)), 0, 4, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0114 : BasePool := (.node gPool1p16_pool16Part0112
    gPool1p16_pool16Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0115 : BasePool := (.node gPool1p16_pool16Part0111
    gPool1p16_pool16Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0116 : BasePool := (.leaf ⟨((-1647, -4554, 150), (3630,
    -1215, 2970), (-2754, 1122, 3825)), 0, 4,
    12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0117 : BasePool := (.leaf ⟨((945, 4710, 630), (-4590,
    1071,
    -1122), (-1230, -378, 4671)), 0, 5, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0118 : BasePool := (.node gPool1p16_pool16Part0116
    gPool1p16_pool16Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0119 : BasePool := (.leaf ⟨((3825, 2754, 1122), (2550,
    -2097, -3546), (-1530, 3390, -3105)), 0, 5, 17,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0120 : BasePool := (.leaf ⟨((3825, -2754, -1122), (-2550,
    -2097, -3546), (1530, 3390, -3105)), 0, 5, 17,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0121 : BasePool := (.node gPool1p16_pool16Part0119
    gPool1p16_pool16Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0122 : BasePool := (.node gPool1p16_pool16Part0118
    gPool1p16_pool16Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0123 : BasePool := (.node gPool1p16_pool16Part0115
    gPool1p16_pool16Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0124 : BasePool := (.node gPool1p16_pool16Part0108
    gPool1p16_pool16Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0125 : BasePool := (.node gPool1p16_pool16Part0093
    gPool1p16_pool16Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0126 : BasePool := (.node gPool1p16_pool16Part0062
    gPool1p16_pool16Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0127 : BasePool := (.leaf ⟨((-255, -4806, -558), (-4590,
    417, -1494), (1530, 450, -4575)), 0, 5, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0128 : BasePool := (.leaf ⟨((2385, 1998, -3714), (-3930,
    -495,
    -2790), (-1530, 4386, 1377)), 0, 6, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0129 : BasePool := (.node gPool1p16_pool16Part0127
    gPool1p16_pool16Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0130 : BasePool := (.leaf ⟨((2175, -486, -4302), (-4050,
    1473,
    -2214), (1530, 4590, 255)), 0, 6, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0131 : BasePool := (.leaf ⟨((3805, -1460, 2620), (-2588,
    541, 4060),
    (-1516, -4588, -355)), 1, 1, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0132 : BasePool := (.node gPool1p16_pool16Part0130
    gPool1p16_pool16Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0133 : BasePool := (.node gPool1p16_pool16Part0129
    gPool1p16_pool16Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0134 : BasePool := (.leaf ⟨((-3995, 2740, -80), (-1972,
    -2971, -3280), (-1904, -2672, 3565)), 1, 1, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0135 : BasePool := (.leaf ⟨((4195, 2020, -1340), (2156,
    -1885, 3908), (1108, -3980, -2531)), 1, 2, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0136 : BasePool := (.node gPool1p16_pool16Part0134
    gPool1p16_pool16Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0137 : BasePool := (.leaf ⟨((-667, -640, -4756),
    (2240, 4205, -880), (4244, -2320, -283)), 1, 2, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0138 : BasePool := (.leaf ⟨((2275, -4220, 700), (3436,
    2275, 2548), (-2548, -700, 4061)), 1, 2, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0139 : BasePool := (.node gPool1p16_pool16Part0137
    gPool1p16_pool16Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0140 : BasePool := (.node gPool1p16_pool16Part0136
    gPool1p16_pool16Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0141 : BasePool := (.node gPool1p16_pool16Part0133
    gPool1p16_pool16Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0142 : BasePool := (.leaf ⟨((4165,
    -680, 2380), (-1624, 2765, 3632), (-1868, -3920, 2149)), 1, 3, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0143 : BasePool := (.leaf ⟨((-955, -4660,
    920), (-4492, 581, -1720), (1544, -1192, -4435)), 1, 4, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0144 : BasePool := (.node gPool1p16_pool16Part0142
    gPool1p16_pool16Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0145 : BasePool := (.leaf ⟨((3589, -2552,
    2020), (-3080, -3635, 880), (1052, -1936, -4315)), 1, 4, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0146 : BasePool := (.leaf ⟨((1445, 4160,
    -2020), (-2720, -947, -3896), (-3740, 2296, 2053)), 1, 5, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0147 : BasePool := (.node gPool1p16_pool16Part0145
    gPool1p16_pool16Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0148 : BasePool := (.node gPool1p16_pool16Part0144
    gPool1p16_pool16Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0149 : BasePool := (.leaf ⟨((-955, 4660, -920), (4492,
    581,
    -1720), (-1544, -1192, -4435)), 4, 1, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0150 : BasePool := (.leaf ⟨((-1741, 112, -4520), (3280,
    3365, -1180), (3112, -3484, -1285)), 4, 1, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0151 : BasePool := (.node gPool1p16_pool16Part0149
    gPool1p16_pool16Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0152 : BasePool := (.leaf ⟨((-187, -116, 4840), (-884,
    4763,
    80), (-4760, -880, -205)), 4, 1, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0153 : BasePool := (.leaf ⟨((581, -4760, -692), (-4808,
    -595, 56), (-140, 680, -4795)), 4, 2, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0154 : BasePool := (.node gPool1p16_pool16Part0152
    gPool1p16_pool16Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0155 : BasePool := (.node gPool1p16_pool16Part0151
    gPool1p16_pool16Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0156 : BasePool := (.node gPool1p16_pool16Part0148
    gPool1p16_pool16Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0157 : BasePool := (.node gPool1p16_pool16Part0141
    gPool1p16_pool16Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0158 : BasePool := (.leaf ⟨((101, 4000, -2732), (-4832,
    275,
    224), (340, 2720, 3995)), 4, 2, 5,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0159 : BasePool := (.leaf ⟨((4165, 680, -2380), (1624,
    2765,
    3632), (1868, -3920, 2149)), 4, 2, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0160 : BasePool := (.node gPool1p16_pool16Part0158
    gPool1p16_pool16Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0161 : BasePool := (.leaf ⟨((4589, 1360, -752), (752,
    -3995,
    -2636), (-1360, 2380, -3995)), 4, 3, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0162 : BasePool := (.leaf ⟨((1309, -2380, -4012), (-1988,
    3485, -2716), (4220, 2380, -35)), 4, 3, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0163 : BasePool := (.node gPool1p16_pool16Part0161
    gPool1p16_pool16Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0164 : BasePool := (.node gPool1p16_pool16Part0160
    gPool1p16_pool16Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0165 : BasePool := (.leaf ⟨((-955, -4520, -1460), (3176,
    -1715, 3232), (-3532, -320, 3301)), 4, 3,
    8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0166 : BasePool := (.leaf ⟨((-667, 640, 4756), (-2240,
    4205,
    -880), (-4244, -2320, -283)), 4, 3, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0167 : BasePool := (.node gPool1p16_pool16Part0165
    gPool1p16_pool16Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0168 : BasePool := (.leaf ⟨((2275, 4220, -700), (-3436,
    2275, 2548), (2548, -700, 4061)), 4, 3, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0169 : BasePool := (.leaf ⟨((-1075, -4400, 1720), (2672,
    -2021, -3500), (3896, 172, 2875)), 4, 4, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0170 : BasePool := (.node gPool1p16_pool16Part0168
    gPool1p16_pool16Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0171 : BasePool := (.node gPool1p16_pool16Part0167
    gPool1p16_pool16Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0172 : BasePool := (.node gPool1p16_pool16Part0164
    gPool1p16_pool16Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0173 : BasePool := (.leaf ⟨((1915, 2180, -3880), (-2692,
    3931, 880), (3544, 1808, 2765)), 4,
    4, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0174 : BasePool := (.leaf ⟨((3805, 1460, -2620), (-2180,
    4253, -796), (2060, 1804, 3997)), 4, 5, 5,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0175 : BasePool := (.node gPool1p16_pool16Part0173
    gPool1p16_pool16Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0176 : BasePool := (.leaf ⟨((-355, 4828, 196), (340, 221,
    -4828), (-4820, -340, -355)), 4, 6, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0177 : BasePool := (.leaf ⟨((2655, -150, 4050), (-2550,
    -3825, 1530), (3150, -2970, -2175)), 0, 0, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0178 : BasePool := (.node gPool1p16_pool16Part0176
    gPool1p16_pool16Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0179 : BasePool := (.node gPool1p16_pool16Part0175
    gPool1p16_pool16Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0180 : BasePool := (.leaf ⟨((-4165, -680, 2380), (2312,
    595,
    4216), (-884, 4760, -187)), 4, 2, 0,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0181 : BasePool := (.leaf ⟨((3355, -1360, -3220), (2560,
    3995, 980), (2380, -2380, 3485)), 4, 0, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0182 : BasePool := (.node gPool1p16_pool16Part0180
    gPool1p16_pool16Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0183 : BasePool := (.leaf ⟨((-1445, 2720, 3740), (3280,
    3365, -1180), (-3260, 2180, -2845)), 4, 0, 12,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0184 : BasePool := (.leaf ⟨((-2175, 3150, -2970), (-1206,
    -3633, -2970), (-4158, -594, 2415)), 0, 1, 8,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0185 : BasePool := (.node gPool1p16_pool16Part0183
    gPool1p16_pool16Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0186 : BasePool := (.node gPool1p16_pool16Part0182
    gPool1p16_pool16Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0187 : BasePool := (.node gPool1p16_pool16Part0179
    gPool1p16_pool16Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0188 : BasePool := (.node gPool1p16_pool16Part0172
    gPool1p16_pool16Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0189 : BasePool := (.node gPool1p16_pool16Part0157
    gPool1p16_pool16Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0190 : BasePool := (.leaf ⟨((4737, -990, -234), (-234,
    -2145, 4338),
    (-990, -4230, -2145)), 0, 2, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0191 : BasePool := (.leaf ⟨((3633, 2970, -1206), (-594,
    2415, 4158), (3150,
    -2970, 2175)), 0, 2, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0192 : BasePool := (.node gPool1p16_pool16Part0190
    gPool1p16_pool16Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0193 : BasePool := (.leaf ⟨((3805, -1460, 2620), (2180,
    4253, -796),
    (-2060, 1804, 3997)), 1, 5, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0194 : BasePool := (.leaf ⟨((-5, 4708, 1144), (3740, 731,
    -2992), (-3080,
    880, -3635)), 1, 5, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0195 : BasePool := (.node gPool1p16_pool16Part0193
    gPool1p16_pool16Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0196 : BasePool := (.node gPool1p16_pool16Part0192
    gPool1p16_pool16Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0197 : BasePool := (.leaf ⟨((-4261, 1060, -2048), (-548,
    -4645,
    -1264), (-2240, -880, 4205)), 4, 2, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0198 : BasePool := (.leaf ⟨((731, -3740, 2992), (4708, 5,
    -1144),
    (880, 3080, 3635)), 4, 3, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0199 : BasePool := (.node gPool1p16_pool16Part0197
    gPool1p16_pool16Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0200 : BasePool := (.leaf ⟨((-2669, -3808, -1360),
    (-2720,
    485, 3980),
    (-2992, 2956, -2405)), 4, 4, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0201 : BasePool := (.leaf ⟨((-2405, -1300, -4000), (-620,
    4667, -1144),
    (4160, -56, -2483)), 4, 5, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0202 : BasePool := (.node gPool1p16_pool16Part0200
    gPool1p16_pool16Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0203 : BasePool := (.node gPool1p16_pool16Part0199
    gPool1p16_pool16Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0204 : BasePool := (.node gPool1p16_pool16Part0196
    gPool1p16_pool16Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0205 : BasePool := (.leaf ⟨((1955, -3860, -2180),
    (340, -2245, 4280), (-4420, -1880, -635)), 4, 0, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0206 : BasePool := (.leaf ⟨((1955, -4420, -340),
    (-4148, -1955, 1564), (-1564, -340, -4573)), 1, 3, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0207 : BasePool := (.node gPool1p16_pool16Part0205
    gPool1p16_pool16Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0208 : BasePool := (.leaf ⟨((1955, 2380,
    -3740), (-2380, -2885, -3080), (-3740, 3080, 5)), 4, 0, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0209 : BasePool := (.leaf ⟨((927, -2970, -3714),
    (-4686, -1215, -198), (-810, 3630, -3105)), 0, 2, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0210 : BasePool := (.node gPool1p16_pool16Part0208
    gPool1p16_pool16Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0211 : BasePool := (.node gPool1p16_pool16Part0207
    gPool1p16_pool16Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0212 : BasePool := (.leaf ⟨((1647,
    -1890, 4146), (1146, -4095, -2322), (4410, 1770, -945)), 0, 2, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0213 : BasePool := (.leaf ⟨((927, 2970,
    3714), (4686, -1215, -198), (810, 3630, -3105)), 0, 3, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0214 : BasePool := (.node gPool1p16_pool16Part0212
    gPool1p16_pool16Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0215 : BasePool := (.leaf ⟨((-4335, 1530,
    -1530), (-2034, -1713, 4050), (738, 4266, 2175)), 0, 4, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0216 : BasePool := (.leaf ⟨((-4671, 1278, 150),
    (822, 2529, 4050), (990, 3930, -2655)), 0, 4, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0217 : BasePool := (.node gPool1p16_pool16Part0215
    gPool1p16_pool16Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0218 : BasePool := (.node gPool1p16_pool16Part0214
    gPool1p16_pool16Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0219 : BasePool := (.node gPool1p16_pool16Part0211
    gPool1p16_pool16Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0220 : BasePool := (.node gPool1p16_pool16Part0204
    gPool1p16_pool16Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0221 : BasePool := (.leaf ⟨((-1935, 2418, -3726), (-2070,
    3105, 3090), (3930, 2826, -207)), 0, 5, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0222 : BasePool := (.leaf ⟨((-255, 810, -4770), (-4590,
    -1551, -18), (-1530, 4518, 849)), 0, 5, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0223 : BasePool := (.node gPool1p16_pool16Part0221
    gPool1p16_pool16Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0224 : BasePool := (.leaf ⟨((5, -1144, -4708), (3080,
    3635,
    -880), (3740, -2992, 731)), 1, 6, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0225 : BasePool := (.leaf ⟨((4195,
    -2020, 1340), (-2156, -1885, 3908), (-1108, -3980, -2531)), 4, 3, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0226 : BasePool := (.node gPool1p16_pool16Part0224
    gPool1p16_pool16Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0227 : BasePool := (.node gPool1p16_pool16Part0223
    gPool1p16_pool16Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0228 : BasePool := (.leaf ⟨((5, 1144, 4708), (-3080,
    3635,
    -880), (-3740, -2992, 731)), 4, 6, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0229 : BasePool := (.leaf ⟨((2641, -3838, -1330), (3610,
    2945, -1330), (1862, -266, 4465)), 4, 4, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0230 : BasePool := (.node gPool1p16_pool16Part0228
    gPool1p16_pool16Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0231 : BasePool := (.leaf ⟨((3995, -2380, -1360), (1972,
    4165, -1496), (1904, 680, 4403)), 1, 3, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0232 : BasePool := (.leaf ⟨((-635,
    -4420, 1880), (-2180, 1955, 3860), (-4280, -340, -2245)), 4, 0, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0233 : BasePool := (.node gPool1p16_pool16Part0231
    gPool1p16_pool16Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0234 : BasePool := (.node gPool1p16_pool16Part0230
    gPool1p16_pool16Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0235 : BasePool := (.node gPool1p16_pool16Part0227
    gPool1p16_pool16Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0236 : BasePool := (.leaf ⟨((-4239, 1998, 1230), (2202,
    2511, 3510), (810, 3630, -3105)), 0, 1, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0237 : BasePool := (.leaf ⟨((2655, -4050, -150), (-3930,
    -2529, -1278), (990, 822, -4671)), 0, 6, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0238 : BasePool := (.node gPool1p16_pool16Part0236
    gPool1p16_pool16Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0239 : BasePool := (.leaf ⟨((2845, -3260, -2180), (-3188,
    -3491, 1060), (-2284, 812, -4195)), 1, 4, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0240 : BasePool := (.leaf ⟨((595, 2632, 4024), (4760,
    251,
    -868), (-680, 4060, -2555)), 1, 6, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0241 : BasePool := (.node gPool1p16_pool16Part0239
    gPool1p16_pool16Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0242 : BasePool := (.node gPool1p16_pool16Part0238
    gPool1p16_pool16Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0243 : BasePool := (.leaf ⟨((4573, -436, -1540), (1564,
    227,
    4580), (-340, -4820, 355)), 4, 1, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0244 : BasePool := (.leaf ⟨((-1915, 4072, -1796), (4280,
    2221, 472), (1220, -1400, -4475)), 4, 6, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0245 : BasePool := (.node gPool1p16_pool16Part0243
    gPool1p16_pool16Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0246 : BasePool := (.leaf ⟨((595, -2632, -4024), (-4760,
    251, -868), (680, 4060, -2555)), 4, 6, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0247 : BasePool := (.leaf ⟨((2565,
    -3420, -2280), (3876, 2907, 0), (1368, -1824, 4275)), 0, 4, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0248 : BasePool := (.node gPool1p16_pool16Part0246
    gPool1p16_pool16Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0249 : BasePool := (.node gPool1p16_pool16Part0245
    gPool1p16_pool16Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0250 : BasePool := (.node gPool1p16_pool16Part0242
    gPool1p16_pool16Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0251 : BasePool := (.node gPool1p16_pool16Part0235
    gPool1p16_pool16Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0252 : BasePool := (.node gPool1p16_pool16Part0220
    gPool1p16_pool16Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0253 : BasePool := (.node gPool1p16_pool16Part0189
    gPool1p16_pool16Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0254 : BasePool := (.node gPool1p16_pool16Part0126
    gPool1p16_pool16Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0255 : BasePool := (.leaf ⟨((-945, 4410, 1770), (630,
    1905,
    -4410), (-4710, -630,
    -945)), 0, 0, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0256 : BasePool := (.leaf ⟨((3451, -3400, 68), (-680,
    -595,
    4760), (-3332, -3400, -901)),
    4, 2, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0257 : BasePool := (.node gPool1p16_pool16Part0255
    gPool1p16_pool16Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0258 : BasePool := (.leaf ⟨((-4165, -1496, 1972), (-680,
    4403, 1904), (-2380, 1360,
    -3995)), 4, 5, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0259 : BasePool := (.leaf ⟨((3375, -3150, 1470), (3150,
    1905, -3150), (1470, 3150, 3375)),
    0, 0, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0260 : BasePool := (.node gPool1p16_pool16Part0258
    gPool1p16_pool16Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0261 : BasePool := (.node gPool1p16_pool16Part0257
    gPool1p16_pool16Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0262 : BasePool := (.leaf ⟨((2915, -3020, -2420), (-620,
    -3355, 3440), (-3820,
    -1760, -2405)), 4, 0, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0263 : BasePool := (.leaf ⟨((4095, 1770, 1890), (-2310,
    4095, 1170), (-1170, -1890,
    4305)), 0, 0, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0264 : BasePool := (.node gPool1p16_pool16Part0262
    gPool1p16_pool16Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0265 : BasePool := (.leaf ⟨((1445, -4420, -1360), (4420,
    901, 1768), (-1360, -1768,
    4301)), 1, 5, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0266 : BasePool := (.leaf ⟨((-1955, 2380, -3740), (-1780,
    -4165, -1720), (-4060, 680,
    2555)), 1, 0, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0267 : BasePool := (.node gPool1p16_pool16Part0265
    gPool1p16_pool16Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0268 : BasePool := (.node gPool1p16_pool16Part0264
    gPool1p16_pool16Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0269 : BasePool := (.node gPool1p16_pool16Part0261
    gPool1p16_pool16Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0270 : BasePool := (.leaf ⟨((-1285, 920, 4580), (4520,
    -955,
    1460),
    (1180, 4660, -605)), 1, 0, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0271 : BasePool := (.leaf ⟨((595, -4520, -1640), (680,
    1715,
    -4480), (4760,
    320, 845)), 1, 0, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0272 : BasePool := (.node gPool1p16_pool16Part0270
    gPool1p16_pool16Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0273 : BasePool := (.leaf ⟨((-1445, 3280, -3260), (2720,
    3365, 2180), (3740,
    -1180, -2845)), 1, 0, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0274 : BasePool := (.leaf ⟨((4335, 2070, -630), (-1530,
    1935, -4170), (-1530,
    3930, 2385)), 0, 0, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0275 : BasePool := (.node gPool1p16_pool16Part0273
    gPool1p16_pool16Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0276 : BasePool := (.node gPool1p16_pool16Part0272
    gPool1p16_pool16Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0277 : BasePool := (.leaf ⟨((-3105, 1230, -3510), (3390,
    -945,
    -3330), (-1530, -4590, -255)), 0, 0, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0278 : BasePool := (.leaf ⟨((1445, 4420, 1360), (-4420,
    901,
    1768),
    (1360, -1768, 4301)), 4, 5, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0279 : BasePool := (.node gPool1p16_pool16Part0277
    gPool1p16_pool16Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0280 : BasePool := (.leaf ⟨((2875, 3220, 2200), (-3500,
    925,
    3220),
    (1720, -3500, 2875)), 1, 0, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0281 : BasePool := (.leaf ⟨((-2245, -3220, 2840), (3820,
    -35, 2980), (-1960,
    3620, 2555)), 1, 0, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0282 : BasePool := (.node gPool1p16_pool16Part0280
    gPool1p16_pool16Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0283 : BasePool := (.node gPool1p16_pool16Part0279
    gPool1p16_pool16Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0284 : BasePool := (.node gPool1p16_pool16Part0276
    gPool1p16_pool16Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0285 : BasePool := (.node gPool1p16_pool16Part0269
    gPool1p16_pool16Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0286 : BasePool := (.leaf ⟨((-595, 2840, -3880),
    (-4760, 205, 880), (680, 3920, 2765)), 1, 0, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0287 : BasePool := (.leaf ⟨((-1565, -4420, 1220), (4580,
    -1445, 640), (-220, 1360, 4645)), 4, 0, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0288 : BasePool := (.node gPool1p16_pool16Part0286
    gPool1p16_pool16Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0289 : BasePool := (.leaf ⟨((-1445, -3280, 3260), (-2720,
    3365, 2180), (-3740, -1180, -2845)), 4, 0, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0290 : BasePool := (.leaf ⟨((3825, -2466, 1662), (-2550,
    -4113, -234), (1530, -690, -4545)), 0, 5, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0291 : BasePool := (.node gPool1p16_pool16Part0289
    gPool1p16_pool16Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0292 : BasePool := (.node gPool1p16_pool16Part0288
    gPool1p16_pool16Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0293 : BasePool := (.leaf ⟨((495, 4590,
    -1470), (-4770, 255, -810), (-690, 1530, 4545)), 0, 0, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0294 : BasePool := (.leaf ⟨((2175, 3150, -2970),
    (-3654, -447, -3150), (-2322, 3654, 2175)), 0, 1, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0295 : BasePool := (.node gPool1p16_pool16Part0293
    gPool1p16_pool16Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0296 : BasePool := (.leaf ⟨((1713, 2034,
    -4050), (-1530, 4335, 1530), (4266, 738, 2175)), 0, 1, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0297 : BasePool := (.leaf ⟨((3201, 1818, 3150),
    (3582, -849, -3150), (-630, 4410, -1905)), 0, 1, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0298 : BasePool := (.node gPool1p16_pool16Part0296
    gPool1p16_pool16Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0299 : BasePool := (.node gPool1p16_pool16Part0295
    gPool1p16_pool16Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0300 : BasePool := (.node gPool1p16_pool16Part0292
    gPool1p16_pool16Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0301 : BasePool := (.leaf ⟨((-63, 2466, -4170), (4710,
    -945,
    -630), (-1134, -4062, -2385)), 0, 1, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0302 : BasePool := (.leaf ⟨((-2175, 2970, -3150), (-2322,
    2175, 3654), (3654, 3150, 447)), 0, 2, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0303 : BasePool := (.node gPool1p16_pool16Part0301
    gPool1p16_pool16Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0304 : BasePool := (.leaf ⟨((-1071, -2550, -3978),
    (-1170,
    4095, -2310), (4578, 450, -1521)), 0, 2, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0305 : BasePool := (.leaf ⟨((2097, 2070, 3846), (4254,
    -1935, -1278), (990, 3930, -2655)), 0, 2, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0306 : BasePool := (.node gPool1p16_pool16Part0304
    gPool1p16_pool16Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0307 : BasePool := (.node gPool1p16_pool16Part0303
    gPool1p16_pool16Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0308 : BasePool := (.leaf ⟨((-2097, 2550, 3546), (2754,
    3825, -1122), (-3390, 1530, -3105)), 0, 3, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0309 : BasePool := (.leaf ⟨((-1071, 2550, 3978), (1170,
    4095, -2310), (-4578, 450, -1521)), 0, 3, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0310 : BasePool := (.node gPool1p16_pool16Part0308
    gPool1p16_pool16Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0311 : BasePool := (.leaf ⟨((2817, 1794, 3510), (3510,
    -3105, -1230), (1794, 3258, -3105)), 0, 4, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0312 : BasePool := (.leaf ⟨((-3825, 2550, 1530), (2286,
    927,
    4170), (1902, 4014, -1935)), 0, 4, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0313 : BasePool := (.node gPool1p16_pool16Part0311
    gPool1p16_pool16Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0314 : BasePool := (.node gPool1p16_pool16Part0310
    gPool1p16_pool16Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0315 : BasePool := (.node gPool1p16_pool16Part0307
    gPool1p16_pool16Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0316 : BasePool := (.node gPool1p16_pool16Part0300
    gPool1p16_pool16Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0317 : BasePool := (.node gPool1p16_pool16Part0285
    gPool1p16_pool16Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0318 : BasePool := (.leaf ⟨((495, -4818, 126), (4230,
    495,
    2310), (-2310, -126,
    4257)), 0, 5, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0319 : BasePool := (.leaf ⟨((2385, 2958, 3006), (1530,
    -3825, 2550), (3930, -306, -2817)),
    0, 6, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0320 : BasePool := (.node gPool1p16_pool16Part0318
    gPool1p16_pool16Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0321 : BasePool := (.leaf ⟨((2385, -2958, -3006), (-1530,
    -3825, 2550), (-3930, -306,
    -2817)), 0, 6, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0322 : BasePool := (.leaf ⟨((-2655, 3846, -1278), (990,
    2097, 4254), (3930, 2070, -1935)),
    0, 6, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0323 : BasePool := (.node gPool1p16_pool16Part0321
    gPool1p16_pool16Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0324 : BasePool := (.node gPool1p16_pool16Part0320
    gPool1p16_pool16Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0325 : BasePool := (.leaf ⟨((2655, 4050, 150), (3930,
    -2529,
    -1278), (-990, 822,
    -4671)), 0, 6, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0326 : BasePool := (.leaf ⟨((-255, 3330, 3510), (1530,
    -3279, 3222), (4590, 1278, -879)),
    0, 6, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0327 : BasePool := (.node gPool1p16_pool16Part0325
    gPool1p16_pool16Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0328 : BasePool := (.leaf ⟨((-221, 4420, 1972), (-2572,
    1565, -3796), (-4100, -1220,
    2275)), 1, 2, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0329 : BasePool := (.leaf ⟨((-3155, -920, -3560), (3656,
    -1285, -2908), (-392, -4580,
    1531)), 1, 3, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0330 : BasePool := (.node gPool1p16_pool16Part0328
    gPool1p16_pool16Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0331 : BasePool := (.node gPool1p16_pool16Part0327
    gPool1p16_pool16Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0332 : BasePool := (.node gPool1p16_pool16Part0324
    gPool1p16_pool16Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0333 : BasePool := (.leaf ⟨((-1955, -4316, 1012), (-2380,
    1955,
    3740), (-3740, 1012, -2909)), 1, 5, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0334 : BasePool := (.leaf ⟨((-2125, 4352, -136), (4000,
    2011, 1852),
    (1720, 700, -4475)), 1, 6, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0335 : BasePool := (.node gPool1p16_pool16Part0333
    gPool1p16_pool16Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0336 : BasePool := (.leaf ⟨((-3323, 3236, 1400), (-1564,
    -3077, 3400),
    (3160, 1880, 3155)), 4, 1, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0337 : BasePool := (.leaf ⟨((-4589, -1552, 80), (80,
    -485,
    -4820), (1552,
    -4564, 485)), 4, 1, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0338 : BasePool := (.node gPool1p16_pool16Part0336
    gPool1p16_pool16Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0339 : BasePool := (.node gPool1p16_pool16Part0335
    gPool1p16_pool16Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0340 : BasePool := (.leaf ⟨((-2483, -1144, -4000), (56,
    -4667, 1300),
    (-4160, 620, 2405)), 4, 1, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0341 : BasePool := (.leaf ⟨((2989, -2248, 3080), (-680,
    -4165, -2380), (3752,
    1036, -2885)), 4, 1, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0342 : BasePool := (.node gPool1p16_pool16Part0340
    gPool1p16_pool16Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0343 : BasePool := (.leaf ⟨((3043, -3076, 2180), (2924,
    157,
    -3860), (2380,
    3740, 1955)), 4, 1, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0344 : BasePool := (.leaf ⟨((1741, -3280, -3112), (112,
    3365, -3484), (4520, 1180,
    1285)), 4, 2, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0345 : BasePool := (.node gPool1p16_pool16Part0343
    gPool1p16_pool16Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0346 : BasePool := (.node gPool1p16_pool16Part0342
    gPool1p16_pool16Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0347 : BasePool := (.node gPool1p16_pool16Part0339
    gPool1p16_pool16Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0348 : BasePool := (.node gPool1p16_pool16Part0332
    gPool1p16_pool16Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0349 : BasePool := (.leaf ⟨((1445, 4420, 1360), (-2116,
    -635, 4312), (4112, -1880, 1741)), 4, 2, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0350 : BasePool := (.leaf ⟨((-1445, 2720, 3740), (4576,
    275,
    1568), (668, 4000, -2651)), 4, 2, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0351 : BasePool := (.node gPool1p16_pool16Part0349
    gPool1p16_pool16Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0352 : BasePool := (.leaf ⟨((1573, -4000, -2236), (-4480,
    -845, -1640), (964, 2600, -3973)), 4, 2, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0353 : BasePool := (.leaf ⟨((-4027, -2060, -1736), (1460,
    955,
    -4520), (2264, -4280, -173)), 4, 2, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0354 : BasePool := (.node gPool1p16_pool16Part0352
    gPool1p16_pool16Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0355 : BasePool := (.node gPool1p16_pool16Part0351
    gPool1p16_pool16Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0356 : BasePool := (.leaf ⟨((-901, 3400, -3332),
    (4168, -1075, -2224), (-2300, -3280, -2725)), 4, 3, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0357 : BasePool := (.leaf ⟨((-2275, 700, -4220),
    (2548, 4061, -700), (3436, -2548, -2275)), 4, 4, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0358 : BasePool := (.node gPool1p16_pool16Part0356
    gPool1p16_pool16Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0359 : BasePool := (.leaf ⟨((-35, -964, 4748),
    (-3820, -2915, -620), (2980, -3748, -739)), 4, 5, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0360 : BasePool := (.leaf ⟨((-1715, 3176, -3232),
    (-4520, -955, 1460), (320, 3532, 3301)), 4, 5, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0361 : BasePool := (.node gPool1p16_pool16Part0359
    gPool1p16_pool16Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0362 : BasePool := (.node gPool1p16_pool16Part0358
    gPool1p16_pool16Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0363 : BasePool := (.node gPool1p16_pool16Part0355
    gPool1p16_pool16Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0364 : BasePool := (.leaf ⟨((-3995, -2320, 1460), (1360,
    563, 4616), (-2380, 4216, 187)), 4, 6, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0365 : BasePool := (.leaf ⟨((-3825, -2550, -1530),
    (-1122,
    -1071, 4590), (-2754, 3978, 255)), 0, 1, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0366 : BasePool := (.node gPool1p16_pool16Part0364
    gPool1p16_pool16Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0367 : BasePool := (.leaf ⟨((-3825, 2550, 1530), (1122,
    -1071, 4590), (2754, 3978, 255)), 0, 4, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0368 : BasePool := (.leaf ⟨((2875, -3220, -2200), (3500,
    925, 3220), (-1720, -3500, 2875)), 4, 0, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0369 : BasePool := (.node gPool1p16_pool16Part0367
    gPool1p16_pool16Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0370 : BasePool := (.node gPool1p16_pool16Part0366
    gPool1p16_pool16Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0371 : BasePool := (.leaf ⟨((3105, -2070, 3090), (2418,
    -1935, -3726), (2826, 3930, -207)), 0, 2, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0372 : BasePool := (.leaf ⟨((2097, -2070, -3846), (-4254,
    -1935, -1278), (-990, 3930, -2655)), 0, 3, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0373 : BasePool := (.node gPool1p16_pool16Part0371
    gPool1p16_pool16Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0374 : BasePool := (.leaf ⟨((-3375, 1638, -3066), (1470,
    4545, 810), (3150, -366, -3663)), 0, 5, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0375 : BasePool := (.leaf ⟨((-255, -3510, -3330), (-4590,
    -879, 1278), (-1530, 3222, -3279)), 0, 5, 18,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0376 : BasePool := (.node gPool1p16_pool16Part0374
    gPool1p16_pool16Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0377 : BasePool := (.node gPool1p16_pool16Part0373
    gPool1p16_pool16Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0378 : BasePool := (.node gPool1p16_pool16Part0370
    gPool1p16_pool16Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0379 : BasePool := (.node gPool1p16_pool16Part0363
    gPool1p16_pool16Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0380 : BasePool := (.node gPool1p16_pool16Part0348
    gPool1p16_pool16Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0381 : BasePool := (.node gPool1p16_pool16Part0317
    gPool1p16_pool16Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0382 : BasePool := (.leaf ⟨((-2831, -3610, -1558),
    (-2242,
    -95, 4294), (-3230, 3230, -1615)), 4, 2, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0383 : BasePool := (.leaf ⟨((3857, 190, 2926), (-950,
    4655,
    950),
    (-2774, -1330, 3743)), 4, 2, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0384 : BasePool := (.node gPool1p16_pool16Part0382
    gPool1p16_pool16Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0385 : BasePool := (.leaf ⟨((3743, -2774, 1330), (2926,
    3857, -190),
    (-950, 950, 4655)), 4, 4, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0386 : BasePool := (.leaf ⟨((3825, -2754, 1122), (1530,
    255,
    -4590), (2550,
    3978, 1071)), 0, 6, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0387 : BasePool := (.node gPool1p16_pool16Part0385
    gPool1p16_pool16Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0388 : BasePool := (.node gPool1p16_pool16Part0384
    gPool1p16_pool16Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0389 : BasePool := (.leaf ⟨((3485, -2380, -2380), (-3332,
    -1955,
    -2924), (476, 3740, -3043)), 1, 3, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0390 : BasePool := (.leaf ⟨((2655, -990, 3930), (-3330,
    2145, 2790),
    (-2310, -4230, 495)), 0, 0, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0391 : BasePool := (.node gPool1p16_pool16Part0389
    gPool1p16_pool16Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0392 : BasePool := (.leaf ⟨((-4205, 2320, 640), (2320,
    3565,
    2320),
    (640, 2320, -4205)), 1, 0, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0393 : BasePool := (.leaf ⟨((-485, -4820, -80), (-3980,
    355,
    2740), (-2720,
    340, -3995)), 1, 0, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0394 : BasePool := (.node gPool1p16_pool16Part0392
    gPool1p16_pool16Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0395 : BasePool := (.node gPool1p16_pool16Part0391
    gPool1p16_pool16Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0396 : BasePool := (.node gPool1p16_pool16Part0388
    gPool1p16_pool16Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0397 : BasePool := (.leaf ⟨((-2245, 2840, -3220), (-1960,
    2555, 3620), (3820, 2980, -35)), 1, 0, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0398 : BasePool := (.leaf ⟨((35, -4220, 2380), (4580,
    805,
    1360),
    (-1580, 2240, 3995)), 4, 0, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0399 : BasePool := (.node gPool1p16_pool16Part0397
    gPool1p16_pool16Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0400 : BasePool := (.leaf ⟨((4095, -2550, 450), (2550,
    3825,
    -1530),
    (450, 1530, 4575)), 0, 0, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0401 : BasePool := (.leaf ⟨((-4205, 880, -2240), (-880,
    3635, 3080), (2240,
    3080, -2995)), 1, 0, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0402 : BasePool := (.node gPool1p16_pool16Part0400
    gPool1p16_pool16Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0403 : BasePool := (.node gPool1p16_pool16Part0399
    gPool1p16_pool16Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0404 : BasePool := (.leaf ⟨((3155, -3560, -920), (-3160,
    -3245,
    1720), (-1880, -520, -4435)), 4, 0, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0405 : BasePool := (.leaf ⟨((355, 3980, -2740), (4820,
    -485,
    -80),
    (-340, -2720, -3995)), 4, 0, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0406 : BasePool := (.node gPool1p16_pool16Part0404
    gPool1p16_pool16Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0407 : BasePool := (.leaf ⟨((-5, -4840, -220), (-4840,
    -5,
    220),
    (-220, 220, -4835)), 4, 0, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0408 : BasePool := (.leaf ⟨((-2725, 4000, 220), (-3280,
    -2075, -2900), (-2300,
    -1780, 3875)), 4, 0, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0409 : BasePool := (.node gPool1p16_pool16Part0407
    gPool1p16_pool16Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0410 : BasePool := (.node gPool1p16_pool16Part0406
    gPool1p16_pool16Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0411 : BasePool := (.node gPool1p16_pool16Part0403
    gPool1p16_pool16Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0412 : BasePool := (.node gPool1p16_pool16Part0396
    gPool1p16_pool16Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0413 : BasePool := (.leaf ⟨((-1955, 4060, 1780),
    (-3740, -2555, 1720), (2380, -680, 4165)), 1, 0, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0414 : BasePool := (.leaf ⟨((1041, 4338, -1890), (4662,
    -609, 1170), (810, -2070, -4305)), 0, 1, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0415 : BasePool := (.node gPool1p16_pool16Part0413
    gPool1p16_pool16Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0416 : BasePool := (.leaf ⟨((-4671, -378, -1230),
    (-1122, -1071, 4590), (-630, 4710, 945)), 0, 1, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0417 : BasePool := (.leaf ⟨((2961, 3330, -1902), (1770,
    945, 4410), (3402, -3390, -639)), 0, 2, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0418 : BasePool := (.node gPool1p16_pool16Part0416
    gPool1p16_pool16Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0419 : BasePool := (.node gPool1p16_pool16Part0415
    gPool1p16_pool16Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0420 : BasePool := (.leaf ⟨((-447, -3150, 3654),
    (-3654, -2175, -2322), (3150, -2970, -2175)), 0, 2, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0421 : BasePool := (.leaf ⟨((1935, 3930, -2070),
    (-1278, 2655, 3846), (4254, -990, 2097)), 0, 2, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0422 : BasePool := (.node gPool1p16_pool16Part0420
    gPool1p16_pool16Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0423 : BasePool := (.leaf ⟨((-4767, 810, 306),
    (-594, -4305, 2142), (630, 2070, 4335)), 0, 3, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0424 : BasePool := (.leaf ⟨((-3633, -3150, 594), (1206,
    -2175, -4158), (2970, -2970, 2415)), 0, 3, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0425 : BasePool := (.node gPool1p16_pool16Part0423
    gPool1p16_pool16Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0426 : BasePool := (.node gPool1p16_pool16Part0422
    gPool1p16_pool16Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0427 : BasePool := (.node gPool1p16_pool16Part0419
    gPool1p16_pool16Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0428 : BasePool := (.leaf ⟨((1071,
    4710, -378), (4590, -945, 1230), (1122, -630, -4671)), 0, 3, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0429 : BasePool := (.leaf ⟨((1071, -3978,
    -2550), (-4578, -1521, 450), (-1170, 2310, -4095)), 0, 4, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0430 : BasePool := (.node gPool1p16_pool16Part0428
    gPool1p16_pool16Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0431 : BasePool := (.leaf ⟨((-4335, 630,
    -2070), (-306, -4767, -810), (-2142, -594, 4305)), 0, 4, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0432 : BasePool := (.leaf ⟨((3519, -2742,
    -1890), (-2142, -3969, 1770), (-2550, -450, -4095)), 0, 4, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0433 : BasePool := (.node gPool1p16_pool16Part0431
    gPool1p16_pool16Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0434 : BasePool := (.node gPool1p16_pool16Part0430
    gPool1p16_pool16Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0435 : BasePool := (.leaf ⟨((2385, 4062, -1134), (630,
    945,
    4710), (4170, -2466, -63)), 0, 5, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0436 : BasePool := (.leaf ⟨((945,
    -4710, 630), (4590, 1071, 1122), (-1230, 378, 4671)), 0, 6, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0437 : BasePool := (.node gPool1p16_pool16Part0435
    gPool1p16_pool16Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0438 : BasePool := (.leaf ⟨((255,
    4590, 1530), (-3510, -879, 3222), (3330, -1278, 3279)), 0, 6, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0439 : BasePool := (.leaf ⟨((-2175, -4050,
    1530), (486, 1473, 4590), (-4302, 2214, -255)), 0, 1, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0440 : BasePool := (.node gPool1p16_pool16Part0438
    gPool1p16_pool16Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0441 : BasePool := (.node gPool1p16_pool16Part0437
    gPool1p16_pool16Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0442 : BasePool := (.node gPool1p16_pool16Part0434
    gPool1p16_pool16Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0443 : BasePool := (.node gPool1p16_pool16Part0427
    gPool1p16_pool16Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0444 : BasePool := (.node gPool1p16_pool16Part0412
    gPool1p16_pool16Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0445 : BasePool := (.leaf ⟨((-2961, 3402, -1770), (1902,
    -639, -4410), (-3330, -3390, -945)), 0, 1, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0446 : BasePool := (.leaf ⟨((4833, 150, -306), (-306,
    3825,
    -2958), (150, 2970, 3825)), 0, 2, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0447 : BasePool := (.node gPool1p16_pool16Part0445
    gPool1p16_pool16Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0448 : BasePool := (.leaf ⟨((927, 2550, -4014), (-2286,
    3825, 1902), (4170, 1530, 1935)), 0, 2, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0449 : BasePool := (.leaf ⟨((801, 4770, -282), (3930,
    -495,
    2790), (2718, -690, -3951)), 0, 2, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0450 : BasePool := (.node gPool1p16_pool16Part0448
    gPool1p16_pool16Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0451 : BasePool := (.node gPool1p16_pool16Part0447
    gPool1p16_pool16Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0452 : BasePool := (.leaf ⟨((-3951, 690, -2718), (2790,
    495,
    -3930), (-282, -4770, -801)), 0, 2, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0453 : BasePool := (.leaf ⟨((-2529, -4050, -822), (-3930,
    2655, -990), (1278, 150, -4671)), 0, 2, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0454 : BasePool := (.node gPool1p16_pool16Part0452
    gPool1p16_pool16Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0455 : BasePool := (.leaf ⟨((3105, 3630, -810), (198,
    -1215,
    -4686), (-3714, 2970, -927)), 0, 2, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0456 : BasePool := (.leaf ⟨((945, 4590, -1230), (-714,
    1377,
    4590), (4698, -714, 945)), 0, 4, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0457 : BasePool := (.node gPool1p16_pool16Part0455
    gPool1p16_pool16Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0458 : BasePool := (.node gPool1p16_pool16Part0454
    gPool1p16_pool16Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0459 : BasePool := (.node gPool1p16_pool16Part0451
    gPool1p16_pool16Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0460 : BasePool := (.leaf ⟨((2097, 2754, -3390), (-2550,
    3825, 1530), (3546, 1122, 3105)), 0, 4, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0461 : BasePool := (.leaf ⟨((-639, 3402, 3390), (1902,
    -2961, 3330), (4410, 1770, -945)), 0, 4, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0462 : BasePool := (.node gPool1p16_pool16Part0460
    gPool1p16_pool16Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0463 : BasePool := (.leaf ⟨((4545, -810, 1470), (366,
    -3663,
    -3150), (1638, 3066, -3375)), 0, 4, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0464 : BasePool := (.leaf ⟨((4095, -2310, -1170), (-2574,
    -3393, -2310), (282, 2574, -4095)), 0, 4, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0465 : BasePool := (.node gPool1p16_pool16Part0463
    gPool1p16_pool16Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0466 : BasePool := (.node gPool1p16_pool16Part0462
    gPool1p16_pool16Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0467 : BasePool := (.leaf ⟨((-1905, 3150, 3150), (-630,
    3201, -3582), (-4410, -1818, -849)), 0, 5, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0468 : BasePool := (.leaf ⟨((4305, -1170, 1890), (2070,
    609,
    -4338), (810, 4662, 1041)), 0, 5, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0469 : BasePool := (.node gPool1p16_pool16Part0467
    gPool1p16_pool16Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0470 : BasePool := (.leaf ⟨((-4305, 2070, 810), (1170,
    609,
    4662), (1890, 4338, -1041)), 0, 5, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0471 : BasePool := (.leaf ⟨((2175, 4302, 486), (1530,
    -255,
    -4590), (-4050, 2214, -1473)), 0, 5, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0472 : BasePool := (.node gPool1p16_pool16Part0470
    gPool1p16_pool16Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0473 : BasePool := (.node gPool1p16_pool16Part0469
    gPool1p16_pool16Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0474 : BasePool := (.node gPool1p16_pool16Part0466
    gPool1p16_pool16Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0475 : BasePool := (.node gPool1p16_pool16Part0459
    gPool1p16_pool16Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0476 : BasePool := (.leaf ⟨((945, -4590, -1230), (-4710,
    -1071, 378), (-630, 1122, -4671)),
    0, 6, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0477 : BasePool := (.leaf ⟨((3397, -2504, 2380), (2104,
    4147, 1360), (-2740, 80, 3995)), 1, 1, 1,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0478 : BasePool := (.node gPool1p16_pool16Part0476
    gPool1p16_pool16Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0479 : BasePool := (.leaf ⟨((205, 4840, -80), (-488, -59,
    -4820), (-4816, 212, 485)), 1, 1, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0480 : BasePool := (.leaf ⟨((1757, -3124, 3260), (-4324,
    -157, 2180), (-1300, -3700, -2845)), 1, 1, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0481 : BasePool := (.node gPool1p16_pool16Part0479
    gPool1p16_pool16Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0482 : BasePool := (.node gPool1p16_pool16Part0478
    gPool1p16_pool16Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0483 : BasePool := (.leaf ⟨((-403, 4496, 1760), (2704,
    -1253, 3820), (4000, 1300, -2405)), 1, 1, 7,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0484 : BasePool := (.leaf ⟨((1925, 4100, -1720), (3652,
    -389, 3160), (2536, -2552, -3245)), 1, 1, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0485 : BasePool := (.node gPool1p16_pool16Part0483
    gPool1p16_pool16Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0486 : BasePool := (.leaf ⟨((1741, -4112, -1880), (1360,
    -1445, 4420), (-4312, -2116, 635)), 1, 1, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0487 : BasePool := (.leaf ⟨((4667, -1144, 620), (-56,
    -2483,
    -4160), (1300, 4000, -2405)), 1, 1, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0488 : BasePool := (.node gPool1p16_pool16Part0486
    gPool1p16_pool16Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0489 : BasePool := (.node gPool1p16_pool16Part0485
    gPool1p16_pool16Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0490 : BasePool := (.node gPool1p16_pool16Part0482
    gPool1p16_pool16Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0491 : BasePool := (.leaf ⟨((-35, -4580, -1580), (628,
    -1571, 4540), (-4804, -172, 605)), 1,
    1, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0492 : BasePool := (.leaf ⟨((493, 4624, 1360), (3376,
    -1307,
    3220), (3440, 620, -3355)), 1, 1, 16,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0493 : BasePool := (.node gPool1p16_pool16Part0491
    gPool1p16_pool16Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0494 : BasePool := (.leaf ⟨((2363, 4184, 620), (4216,
    -2387,
    40), (340, 520, -4805)), 1, 1, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0495 : BasePool := (.leaf ⟨((3451, -3032, 1540), (680,
    2765,
    3920), (-3332, -2576, 2395)), 1, 1, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0496 : BasePool := (.node gPool1p16_pool16Part0494
    gPool1p16_pool16Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0497 : BasePool := (.node gPool1p16_pool16Part0493
    gPool1p16_pool16Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0498 : BasePool := (.leaf ⟨((2885, -2380, 3080), (1036,
    4165, 2248), (-3752, -680, 2989)), 1, 2, 2,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0499 : BasePool := (.leaf ⟨((2779, -3740, -1328), (3428,
    1445, 3104), (-2000, -2720, 3475)), 1, 2, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0500 : BasePool := (.node gPool1p16_pool16Part0498
    gPool1p16_pool16Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0501 : BasePool := (.leaf ⟨((749, 4160, -2368), (-2368,
    2405, 3476), (4160, 620, 2405)), 1, 2, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0502 : BasePool := (.leaf ⟨((2765, -3880, -880), (3544,
    1915, 2692), (-1808, -2180, 3931)), 1, 2, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0503 : BasePool := (.node gPool1p16_pool16Part0501
    gPool1p16_pool16Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0504 : BasePool := (.node gPool1p16_pool16Part0500
    gPool1p16_pool16Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0505 : BasePool := (.node gPool1p16_pool16Part0497
    gPool1p16_pool16Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0506 : BasePool := (.node gPool1p16_pool16Part0490
    gPool1p16_pool16Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0507 : BasePool := (.node gPool1p16_pool16Part0475
    gPool1p16_pool16Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0508 : BasePool := (.node gPool1p16_pool16Part0444
    gPool1p16_pool16Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0509 : BasePool := (.node gPool1p16_pool16Part0381
    gPool1p16_pool16Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p16_pool16Part0510 : BasePool := (.node gPool1p16_pool16Part0254
    gPool1p16_pool16Part0509)

/-- Generated certificate root. -/
noncomputable def pool16 : BasePool := gPool1p16_pool16Part0510

theorem pool16_ok : poolValid 17 19 dirs17 dirs19 pool16 = true := by
  decide +kernel

end Sun273568.Quad.Geo1
