/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable1

/-! # Quad Geo Pool1p36 -/

@[expose] public section

namespace Sun273568.Quad.Geo1
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool36` for the quad geo pool1p36 case. -/
noncomputable abbrev gPool1p36_pool36_part_0000 : BasePool := (.leaf ⟨((-3877, 2464, 1540), (-2464,
    -1427, -3920), (-1540, -3920, 2395)), 4, 1, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0001 : BasePool := (.leaf ⟨((3259, -2188, 2840), (-2740,
    955,
    3880), (-2312, -4216, -595)), 4, 1, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0002 : BasePool := (.node gPool1p36_pool36_part_0000
    gPool1p36_pool36_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0003 : BasePool := (.leaf ⟨((3589, 1052, 3080), (-2020,
    4315,
    880), (-2552, -1936, 3635)), 4, 1, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0004 : BasePool := (.leaf ⟨((-157, 4324, -2180), (3124,
    1757, 3260),
    (3700, -1300, -2845)), 4, 1, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0005 : BasePool := (.node gPool1p36_pool36_part_0003
    gPool1p36_pool36_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0006 : BasePool := (.node gPool1p36_pool36_part_0002
    gPool1p36_pool36_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0007 : BasePool := (.leaf ⟨((-2075, 2900, -3280), (4268,
    2149, -800), (976, -3232, -3475)), 4, 1, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0008 : BasePool := (.leaf ⟨((605, -1580, 4540), (4804,
    35,
    -628), (172, 4580, 1571)), 4, 2, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0009 : BasePool := (.node gPool1p36_pool36_part_0007
    gPool1p36_pool36_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0010 : BasePool := (.leaf ⟨((2363, -3560, 2284), (-3400,
    -3155,
    -1400), (2516, -920, -4037)), 4, 2, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0011 : BasePool := (.leaf ⟨((3661, 2240, -2248), (2848,
    -805, 3836),
    (1400, -4220, -1925)), 4, 3, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0012 : BasePool := (.node gPool1p36_pool36_part_0010
    gPool1p36_pool36_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0013 : BasePool := (.node gPool1p36_pool36_part_0009
    gPool1p36_pool36_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0014 : BasePool := (.node gPool1p36_pool36_part_0006
    gPool1p36_pool36_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0015 : BasePool := (.leaf ⟨((355, 4580, -1540),
    (-1676, 1565, 4268), (4532, 220, 1699)), 4, 3, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0016 : BasePool := (.leaf ⟨((4645, -880, -1060), (1264,
    4205, 2048), (548, -2240, 4261)), 4, 3, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0017 : BasePool := (.node gPool1p36_pool36_part_0015
    gPool1p36_pool36_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0018 : BasePool := (.leaf ⟨((4741, 920, -388), (-712,
    4435, 1816), (700, -1720, 4475)), 4, 3, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0019 : BasePool := (.leaf ⟨((-2021, 4400, -172), (-2672,
    -1075,
    3896), (3500, 1720, 2875)), 4, 3, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0020 : BasePool := (.node gPool1p36_pool36_part_0018
    gPool1p36_pool36_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0021 : BasePool := (.node gPool1p36_pool36_part_0017
    gPool1p36_pool36_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0022 : BasePool := (.leaf ⟨((3365, 1180, 3280), (868,
    -4699, 800), (3376, 32, -3475)), 4, 4, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0023 : BasePool := (.leaf ⟨((-2555, 2840, -2980), (-4072,
    -1229,
    2320), (604, 3728, 3035)), 4, 4, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0024 : BasePool := (.node gPool1p36_pool36_part_0022
    gPool1p36_pool36_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0025 : BasePool := (.leaf ⟨((-2467, -1244, -3980),
    (-3244,
    -2333,
    2740), (-2620, 4060, 355)), 4, 4, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0026 : BasePool := (.leaf ⟨((4525, 200, -1720), (872,
    -4421,
    1780),
    (-1496, -1972, -4165)), 4, 4, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0027 : BasePool := (.node gPool1p36_pool36_part_0025
    gPool1p36_pool36_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0028 : BasePool := (.node gPool1p36_pool36_part_0024
    gPool1p36_pool36_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0029 : BasePool := (.node gPool1p36_pool36_part_0021
    gPool1p36_pool36_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0030 : BasePool := (.node gPool1p36_pool36_part_0014
    gPool1p36_pool36_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0031 : BasePool := (.leaf ⟨((-4259, 212,
    2300), (-740, 4445, -1780), (-2188, -1916, -3875)), 4, 4, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0032 : BasePool := (.leaf ⟨((3475, 1328, 3104),
    (2000, 2779, -3428), (-2720, 3740, 1445)), 4, 5, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0033 : BasePool := (.node gPool1p36_pool36_part_0031
    gPool1p36_pool36_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0034 : BasePool := (.leaf ⟨((-4165, -884,
    -2312), (-2420, 2405, 3440), (520, 4112, -2509)), 4, 5, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0035 : BasePool := (.leaf ⟨((1925, 1084, 4312),
    (4220, -1925, -1400), (1400, 4312, -1709)), 4, 5, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0036 : BasePool := (.node gPool1p36_pool36_part_0034
    gPool1p36_pool36_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0037 : BasePool := (.node gPool1p36_pool36_part_0033
    gPool1p36_pool36_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0038 : BasePool := (.leaf ⟨((-3105,
    3510, 1230), (1530, -255, 4590), (3390, 3330, -945)), 0, 0, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0039 : BasePool := (.leaf ⟨((-901, -1768,
    -4420), (-1768, 4301, -1360), (4420, 1360, -1445)), 1, 1, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0040 : BasePool := (.node gPool1p36_pool36_part_0038
    gPool1p36_pool36_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0041 : BasePool := (.leaf ⟨((-495,
    2790, 3930), (4230, 2145, -990), (-2310, 3330, -2655)), 0, 0, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0042 : BasePool := (.leaf ⟨((1075, 3400,
    -3280), (4280, -2125, -800), (-2000, -2720, -3475)), 2, 0, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0043 : BasePool := (.node gPool1p36_pool36_part_0041
    gPool1p36_pool36_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0044 : BasePool := (.node gPool1p36_pool36_part_0040
    gPool1p36_pool36_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0045 : BasePool := (.node gPool1p36_pool36_part_0037
    gPool1p36_pool36_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0046 : BasePool := (.leaf ⟨((801, -282, 4770), (-2718,
    3951,
    690), (-3930, -2790, 495)), 0, 1, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0047 : BasePool := (.leaf ⟨((2363, -2516, 3400), (340,
    3995,
    2720), (-4216, -1088, 2125)), 4, 1, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0048 : BasePool := (.node gPool1p36_pool36_part_0046
    gPool1p36_pool36_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0049 : BasePool := (.leaf ⟨((4435, 520, 1880), (1720,
    -3245,
    -3160), (920, 3560, -3155)), 2, 0, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0050 : BasePool := (.leaf ⟨((1955,
    2180, -3860), (4420, -635, 1880), (340, -4280, -2245)), 2, 0, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0051 : BasePool := (.node gPool1p36_pool36_part_0049
    gPool1p36_pool36_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0052 : BasePool := (.node gPool1p36_pool36_part_0048
    gPool1p36_pool36_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0053 : BasePool := (.leaf ⟨((3155, -920, 3560), (-1880,
    -4435, 520), (3160, -1720, -3245)), 3, 0, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0054 : BasePool := (.leaf ⟨((63,
    1134, -4710), (4170, 2385, 630), (2466, -4062, -945)), 0, 1, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0055 : BasePool := (.node gPool1p36_pool36_part_0053
    gPool1p36_pool36_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0056 : BasePool := (.leaf ⟨((4257,
    126, 2310), (-2310, 495, 4230), (-126, -4818, 495)), 0, 1, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0057 : BasePool := (.leaf ⟨((-2385, 4170,
    630), (-1134, 63, -4710), (-4062, -2466, 945)), 0, 1, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0058 : BasePool := (.node gPool1p36_pool36_part_0056
    gPool1p36_pool36_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0059 : BasePool := (.node gPool1p36_pool36_part_0055
    gPool1p36_pool36_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0060 : BasePool := (.node gPool1p36_pool36_part_0052
    gPool1p36_pool36_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0061 : BasePool := (.node gPool1p36_pool36_part_0045
    gPool1p36_pool36_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0062 : BasePool := (.node gPool1p36_pool36_part_0030
    gPool1p36_pool36_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0063 : BasePool := (.leaf ⟨((-1551, -4230, 1782), (990,
    -2145, -4230), (4482, -990, 1551)), 0, 2, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0064 : BasePool := (.leaf ⟨((-1285, -1180, -4520), (4580,
    605, -1460), (920, -4660, 955)), 2, 0, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0065 : BasePool := (.node gPool1p36_pool36_part_0063
    gPool1p36_pool36_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0066 : BasePool := (.leaf ⟨((955, -4660, 920), (-1460,
    605,
    4580), (-4520, -1180, -1285)), 4, 0, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0067 : BasePool := (.leaf ⟨((-879, 1278, 4590), (3222,
    -3279, 1530), (3510, 3330, -255)), 0, 1, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0068 : BasePool := (.node gPool1p36_pool36_part_0066
    gPool1p36_pool36_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0069 : BasePool := (.node gPool1p36_pool36_part_0065
    gPool1p36_pool36_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0070 : BasePool := (.leaf ⟨((417, -1494, 4590), (450,
    -4575,
    -1530), (4806, 558, -255)), 0, 1, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0071 : BasePool := (.leaf ⟨((-2175, 1530, -4050), (-4302,
    -255, 2214), (486, 4590, 1473)), 0, 2, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0072 : BasePool := (.node gPool1p36_pool36_part_0070
    gPool1p36_pool36_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0073 : BasePool := (.leaf ⟨((-849, -1818, -4410), (-3582,
    3201, -630), (3150, 3150, -1905)), 0, 4, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0074 : BasePool := (.leaf ⟨((1243, 976, -4580), (4624,
    493,
    1360), (740, -4720, -805)), 1, 4, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0075 : BasePool := (.node gPool1p36_pool36_part_0073
    gPool1p36_pool36_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0076 : BasePool := (.node gPool1p36_pool36_part_0072
    gPool1p36_pool36_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0077 : BasePool := (.node gPool1p36_pool36_part_0069
    gPool1p36_pool36_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0078 : BasePool := (.leaf ⟨((-955, -2740, 3880), (-2188,
    -3259, -2840), (4216, -2312, -595)), 2, 1, 11,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0079 : BasePool := (.leaf ⟨((-1811, -2048, -4000),
    (-4480,
    485, 1780), (-352, 4364, -2075)), 2, 1, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0080 : BasePool := (.node gPool1p36_pool36_part_0078
    gPool1p36_pool36_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0081 : BasePool := (.leaf ⟨((4315, -2180, 320), (-508,
    -1669, -4520), (2144, 3992, -1715)), 2, 1, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0082 : BasePool := (.leaf ⟨((3355, -620, 3440), (-404,
    -4805, -472), (3472, 40, -3379)), 2, 2, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0083 : BasePool := (.node gPool1p36_pool36_part_0081
    gPool1p36_pool36_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0084 : BasePool := (.node gPool1p36_pool36_part_0080
    gPool1p36_pool36_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0085 : BasePool := (.leaf ⟨((2669, -4000, 592), (-3808,
    -2725, -1244), (1360, 220, -4645)), 2, 2, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0086 : BasePool := (.leaf ⟨((-389, 3652, -3160), (4100,
    1925, 1720), (2552, -2536, -3245)), 2, 4, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0087 : BasePool := (.node gPool1p36_pool36_part_0085
    gPool1p36_pool36_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0088 : BasePool := (.leaf ⟨((-3635, -2552, -1936), (3080,
    -3589, -1052), (-880, -2020, 4315)), 2, 5, 7,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0089 : BasePool := (.leaf ⟨((485, -1264, -4652), (4720,
    1075, 200), (980, -4552, 1339)), 2, 5, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0090 : BasePool := (.node gPool1p36_pool36_part_0088
    gPool1p36_pool36_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0091 : BasePool := (.node gPool1p36_pool36_part_0087
    gPool1p36_pool36_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0092 : BasePool := (.node gPool1p36_pool36_part_0084
    gPool1p36_pool36_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0093 : BasePool := (.node gPool1p36_pool36_part_0077
    gPool1p36_pool36_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0094 : BasePool := (.leaf ⟨((595, -680, 4760), (-1400,
    -4613, -484), (4600, -1316,
    -763)), 2, 5, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0095 : BasePool := (.leaf ⟨((3365, -2180, 2720), (1916,
    4315, 1088), (-2912, 320, 3859)),
    3, 2, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0096 : BasePool := (.node gPool1p36_pool36_part_0094
    gPool1p36_pool36_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0097 : BasePool := (.leaf ⟨((-3917, 1256, 2560), (-856,
    -4667, 980), (2720, 340, 3995)), 3,
    4, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0098 : BasePool := (.leaf ⟨((595, 680, -4760), (1400,
    -4613,
    -484), (-4600, -1316, -763)), 3, 5, 13,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0099 : BasePool := (.node gPool1p36_pool36_part_0097
    gPool1p36_pool36_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0100 : BasePool := (.node gPool1p36_pool36_part_0096
    gPool1p36_pool36_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0101 : BasePool := (.leaf ⟨((3485, -3164, 1148), (-2380,
    -3485, -2380), (2380, 1148,
    -4061)), 3, 5, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0102 : BasePool := (.leaf ⟨((-571, 3628, 3160), (3860,
    2245,
    -1880), (-2872, 2296,
    -3155)), 4, 4, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0103 : BasePool := (.node gPool1p36_pool36_part_0101
    gPool1p36_pool36_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0104 : BasePool := (.leaf ⟨((-3995, 1460, -2320), (-2380,
    187, 4216), (1360, 4616,
    563)), 4, 5, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0105 : BasePool := (.leaf ⟨((-1615, 3230, 3230), (-2698,
    -3439, 2090), (3686, -1102,
    2945)), 1, 1, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0106 : BasePool := (.node gPool1p36_pool36_part_0104
    gPool1p36_pool36_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0107 : BasePool := (.node gPool1p36_pool36_part_0103
    gPool1p36_pool36_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0108 : BasePool := (.node gPool1p36_pool36_part_0100
    gPool1p36_pool36_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0109 : BasePool := (.leaf ⟨((2555, 3620, -1960), (-2980,
    35,
    -3820), (-2840, 3220, 2245)), 1, 0, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0110 : BasePool := (.leaf ⟨((-2405, -1300, 4000), (3700,
    -2845,
    1300), (2000, 3700, 2405)), 3, 0, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0111 : BasePool := (.node gPool1p36_pool36_part_0109
    gPool1p36_pool36_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0112 : BasePool := (.leaf ⟨((1445, 68, 4624), (3260,
    -3451,
    -968), (3280, 3400, -1075)), 2, 5, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0113 : BasePool := (.leaf ⟨((-1445, -2720, 3740), (4160,
    947, 2296),
    (-2020, 3896, 2053)), 2, 5, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0114 : BasePool := (.node gPool1p36_pool36_part_0112
    gPool1p36_pool36_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0115 : BasePool := (.node gPool1p36_pool36_part_0111
    gPool1p36_pool36_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0116 : BasePool := (.leaf ⟨((1565, -2924, -3532), (-4420,
    -1955, -340), (-1220, 3332, -3299)), 3, 5, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0117 : BasePool := (.leaf ⟨((255, 810, 4770), (1530,
    -4545,
    690), (4590, 1470, -495)), 0, 0, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0118 : BasePool := (.node gPool1p36_pool36_part_0116
    gPool1p36_pool36_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0119 : BasePool := (.leaf ⟨((-4351, 2090, -418), (-418,
    95,
    4826), (2090, 4370, 95)), 1, 2, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0120 : BasePool := (.leaf ⟨((2641, -3838, 1330), (3610,
    2945, 1330),
    (-1862, 266, 4465)), 3, 4, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0121 : BasePool := (.node gPool1p36_pool36_part_0119
    gPool1p36_pool36_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0122 : BasePool := (.node gPool1p36_pool36_part_0118
    gPool1p36_pool36_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0123 : BasePool := (.node gPool1p36_pool36_part_0115
    gPool1p36_pool36_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0124 : BasePool := (.node gPool1p36_pool36_part_0108
    gPool1p36_pool36_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0125 : BasePool := (.node gPool1p36_pool36_part_0093
    gPool1p36_pool36_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0126 : BasePool := (.node gPool1p36_pool36_part_0062
    gPool1p36_pool36_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0127 : BasePool := (.leaf ⟨((2125, -3400, -2720), (1720,
    -2125, 4000), (-4000, -2720, 275)), 3, 0, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0128 : BasePool := (.leaf ⟨((4257, -630, -2226), (2226,
    2385, 3582), (630, -4170, 2385)), 0, 3, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0129 : BasePool := (.node gPool1p36_pool36_part_0127
    gPool1p36_pool36_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0130 : BasePool := (.leaf ⟨((4709, -340, -1088), (212,
    4805,
    -584), (1120, 520, 4685)), 2, 2, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0131 : BasePool := (.leaf ⟨((805,
    4720, 740), (4016, -1075, 2488), (2588, 200, -4091)), 2, 2, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0132 : BasePool := (.node gPool1p36_pool36_part_0130
    gPool1p36_pool36_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0133 : BasePool := (.node gPool1p36_pool36_part_0129
    gPool1p36_pool36_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0134 : BasePool := (.leaf ⟨((733, 4156, -2380), (-1844,
    2467, 3740), (4420, 340, 1955)), 2, 4, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0135 : BasePool := (.leaf ⟨((-3485,
    -476, 3332), (-3220, -925, -3500), (980, -4732, 349)), 2, 5, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0136 : BasePool := (.node gPool1p36_pool36_part_0134
    gPool1p36_pool36_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0137 : BasePool := (.leaf ⟨((3181,
    -2560, -2608), (-3392, -3355, -844), (-1360, 2380, -3995)), 4, 3, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0138 : BasePool := (.leaf ⟨((-2531,
    3908, 1340), (-3980, -1885, -2020), (-1108, -2156, 4195)), 4, 4, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0139 : BasePool := (.node gPool1p36_pool36_part_0137
    gPool1p36_pool36_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0140 : BasePool := (.node gPool1p36_pool36_part_0136
    gPool1p36_pool36_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0141 : BasePool := (.node gPool1p36_pool36_part_0133
    gPool1p36_pool36_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0142 : BasePool := (.leaf ⟨((-2971, -2672, -2740),
    (-3280,
    3565, 80), (1972, 1904, -3995)), 3, 4, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0143 : BasePool := (.leaf ⟨((-2203, -1804, -3920), (2804,
    2747, -2840), (3280, -3560, -205)), 2, 1, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0144 : BasePool := (.node gPool1p36_pool36_part_0142
    gPool1p36_pool36_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0145 : BasePool := (.leaf ⟨((-1915, -2180, 3880), (-4156,
    -635, -2408), (1592, -4280, -1619)), 4, 2, 7,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0146 : BasePool := (.leaf ⟨((2915, -620, 3820), (-3020,
    -3355, 1760), (2420, -3440, -2405)), 4, 0, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0147 : BasePool := (.node gPool1p36_pool36_part_0145
    gPool1p36_pool36_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0148 : BasePool := (.node gPool1p36_pool36_part_0144
    gPool1p36_pool36_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0149 : BasePool := (.leaf ⟨((-2875, 3220, -2200), (3500,
    925, -3220), (-1720, -3500, -2875)), 3, 0,
    7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0150 : BasePool := (.leaf ⟨((-3441, 1962, -2790), (-738,
    3441, 3330), (3330, 2790, -2145)), 0, 1, 13,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0151 : BasePool := (.node gPool1p36_pool36_part_0149
    gPool1p36_pool36_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0152 : BasePool := (.leaf ⟨((-495, 4230, -2310), (4818,
    495,
    -126), (126, -2310, -4257)), 0, 2, 10,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0153 : BasePool := (.leaf ⟨((81, -4050, -2658), (150,
    -2655,
    4050), (-4842, -150, 81)), 0, 3, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0154 : BasePool := (.node gPool1p36_pool36_part_0152
    gPool1p36_pool36_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0155 : BasePool := (.node gPool1p36_pool36_part_0151
    gPool1p36_pool36_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0156 : BasePool := (.node gPool1p36_pool36_part_0148
    gPool1p36_pool36_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0157 : BasePool := (.node gPool1p36_pool36_part_0141
    gPool1p36_pool36_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0158 : BasePool := (.leaf ⟨((-63, 4170, -2466), (1134,
    -2385, -4062), (-4710, -630,
    -945)), 0, 3, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0159 : BasePool := (.leaf ⟨((-3375, -1470, 3150), (3402,
    -495, 3414), (-714, 4590, 1377)),
    0, 3, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0160 : BasePool := (.node gPool1p36_pool36_part_0158
    gPool1p36_pool36_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0161 : BasePool := (.leaf ⟨((4421, 1928, 460), (1880,
    -4435,
    520), (628, -296, -4795)), 2,
    1, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0162 : BasePool := (.leaf ⟨((-4435, -520, -1880), (296,
    -4795, 628), (-1928, 460, 4421)), 2, 2, 5,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0163 : BasePool := (.node gPool1p36_pool36_part_0161
    gPool1p36_pool36_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0164 : BasePool := (.node gPool1p36_pool36_part_0160
    gPool1p36_pool36_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0165 : BasePool := (.leaf ⟨((4333, -320, 2144), (320,
    -4645,
    -1340), (2144, 1340, -4133)),
    2, 2, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0166 : BasePool := (.leaf ⟨((-1427, 3920, 2464), (-3920,
    -2395, 1540), (2464, -1540, 3877)), 3, 2,
    10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0167 : BasePool := (.node gPool1p36_pool36_part_0165
    gPool1p36_pool36_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0168 : BasePool := (.leaf ⟨((3763, -1384, -2720), (-2984,
    -763, -3740), (640, 4580, -1445)), 3,
    4, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0169 : BasePool := (.leaf ⟨((-4627, -464, -1360), (-1136,
    -1627, 4420), (-880, 4540, 1445)), 3, 4, 1,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0170 : BasePool := (.node gPool1p36_pool36_part_0168
    gPool1p36_pool36_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0171 : BasePool := (.node gPool1p36_pool36_part_0167
    gPool1p36_pool36_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0172 : BasePool := (.node gPool1p36_pool36_part_0164
    gPool1p36_pool36_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0173 : BasePool := (.leaf ⟨((1309, -4012, 2380), (-700,
    2275, 4220), (-4612, -1484,
    35)), 3, 4, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0174 : BasePool := (.leaf ⟨((-2693, 1724, 3640), (3076,
    3707, 520), (-2600, 2600, -3155)),
    3, 4, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0175 : BasePool := (.node gPool1p36_pool36_part_0173
    gPool1p36_pool36_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0176 : BasePool := (.leaf ⟨((-2083, -4244, 1060), (-3644,
    2333, 2180), (-2420, 140,
    -4195)), 4, 1, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0177 : BasePool := (.leaf ⟨((-3259, 2740, -2312), (-2188,
    955, 4216), (2840, 3880, 595)),
    4, 2, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0178 : BasePool := (.node gPool1p36_pool36_part_0176
    gPool1p36_pool36_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0179 : BasePool := (.node gPool1p36_pool36_part_0175
    gPool1p36_pool36_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0180 : BasePool := (.leaf ⟨((2149, 4268, 800), (2900,
    -2075,
    3280), (3232, -976,
    -3475)), 4, 4, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0181 : BasePool := (.leaf ⟨((3553, 3230, -646), (2090,
    -2945, -3230), (-2546, 2090,
    -3553)), 4, 2, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0182 : BasePool := (.node gPool1p36_pool36_part_0180
    gPool1p36_pool36_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0183 : BasePool := (.leaf ⟨((-95, -4750, 950), (-3610,
    703,
    3154), (-3230, -646,
    -3553)), 4, 5, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0184 : BasePool := (.leaf ⟨((801, 282, 4770), (2718,
    3951,
    -690), (-3930, 2790, 495)), 0,
    4, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0185 : BasePool := (.node gPool1p36_pool36_part_0183
    gPool1p36_pool36_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0186 : BasePool := (.node gPool1p36_pool36_part_0182
    gPool1p36_pool36_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0187 : BasePool := (.node gPool1p36_pool36_part_0179
    gPool1p36_pool36_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0188 : BasePool := (.node gPool1p36_pool36_part_0172
    gPool1p36_pool36_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0189 : BasePool := (.node gPool1p36_pool36_part_0157
    gPool1p36_pool36_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0190 : BasePool := (.leaf ⟨((1935, 2070, 3930), (1530,
    -4335,
    1530), (4170, 630, -2385)), 0, 0, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0191 : BasePool := (.leaf ⟨((-955, -1460, 4520), (-4660,
    -605, -1180),
    (920, -4580, -1285)), 3, 0, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0192 : BasePool := (.node gPool1p36_pool36_part_0190
    gPool1p36_pool36_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0193 : BasePool := (.leaf ⟨((-539, 2060, -4352), (-4748,
    -955, 136),
    (-800, 4280, 2125)), 3, 2, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0194 : BasePool := (.leaf ⟨((-4667, -1300, -56), (620,
    -2405, 4160), (-1144,
    4000, 2483)), 3, 2, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0195 : BasePool := (.node gPool1p36_pool36_part_0193
    gPool1p36_pool36_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0196 : BasePool := (.node gPool1p36_pool36_part_0192
    gPool1p36_pool36_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0197 : BasePool := (.leaf ⟨((2333, 2740, -3244), (-4060,
    355,
    -2620), (-1244, 3980, 2467)), 3, 3, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0198 : BasePool := (.leaf ⟨((4189, -1852, -1580), (1460,
    -605, 4580),
    (-1948, -4436, 35)), 3, 4, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0199 : BasePool := (.node gPool1p36_pool36_part_0197
    gPool1p36_pool36_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0200 : BasePool := (.leaf ⟨((1157, 3076, -3560), (4676,
    -1157, 520),
    (-520, -3560, -3245)), 4, 1, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0201 : BasePool := (.leaf ⟨((3035, -2320, 2980), (-2720,
    -3995, -340),
    (2620, -1460, -3805)), 2, 0, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0202 : BasePool := (.node gPool1p36_pool36_part_0200
    gPool1p36_pool36_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0203 : BasePool := (.node gPool1p36_pool36_part_0199
    gPool1p36_pool36_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0204 : BasePool := (.node gPool1p36_pool36_part_0196
    gPool1p36_pool36_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0205 : BasePool := (.leaf ⟨((1285, -4520, -1180),
    (3112, 1741, -3280), (3484, 112, 3365)), 2, 1, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0206 : BasePool := (.leaf ⟨((-4387, -1580, 1316), (1180,
    605, 4660), (-1684, 4540, -163)), 3, 3, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0207 : BasePool := (.node gPool1p36_pool36_part_0205
    gPool1p36_pool36_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0208 : BasePool := (.leaf ⟨((-95, 3610, 3230), (-2242,
    2831, -3230), (-4294, -1558, 1615)), 2, 4, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0209 : BasePool := (.leaf ⟨((1229, 2840, -3728), (-4072,
    2555,
    604), (2320, 2980, 3035)), 2, 2, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0210 : BasePool := (.node gPool1p36_pool36_part_0208
    gPool1p36_pool36_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0211 : BasePool := (.node gPool1p36_pool36_part_0207
    gPool1p36_pool36_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0212 : BasePool := (.leaf ⟨((2075, -352, 4364), (-4000,
    1811, 2048), (-1780, -4480, 485)), 1, 5, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0213 : BasePool := (.leaf ⟨((-4315, 880, -2020), (-1936,
    -3635,
    2552), (-1052, 3080, 3589)), 3, 2, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0214 : BasePool := (.node gPool1p36_pool36_part_0212
    gPool1p36_pool36_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0215 : BasePool := (.leaf ⟨((-4301, -2200, 368), (-1768,
    2875,
    -3476), (1360, -3220, -3355)), 4, 3, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0216 : BasePool := (.leaf ⟨((-3451, 2968, 1660), (680,
    -1715, 4480),
    (3332, 3424, 805)), 4, 4, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0217 : BasePool := (.node gPool1p36_pool36_part_0215
    gPool1p36_pool36_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0218 : BasePool := (.node gPool1p36_pool36_part_0214
    gPool1p36_pool36_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0219 : BasePool := (.node gPool1p36_pool36_part_0211
    gPool1p36_pool36_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0220 : BasePool := (.node gPool1p36_pool36_part_0204
    gPool1p36_pool36_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0221 : BasePool := (.leaf ⟨((-3035, 3644, 992),
    (-2620, -1115, -3920), (-2720, -2992, 2669)), 4, 5, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0222 : BasePool := (.leaf ⟨((2363, 4216, -340),
    (-3400, 2125, 2720), (2516, -1088, 3995)), 3, 4, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0223 : BasePool := (.node gPool1p36_pool36_part_0221
    gPool1p36_pool36_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0224 : BasePool := (.leaf ⟨((-2125, -2720,
    -3400), (-1088, 3995, -2516), (4216, -340, -2363)), 3, 3, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0225 : BasePool := (.leaf ⟨((-763, -1384, 4580),
    (2984, -3763, -640), (3740, 2720, 1445)), 1, 1, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0226 : BasePool := (.node gPool1p36_pool36_part_0224
    gPool1p36_pool36_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0227 : BasePool := (.node gPool1p36_pool36_part_0223
    gPool1p36_pool36_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0228 : BasePool := (.leaf ⟨((-1309, 212,
    4660), (3740, -2845, 1180), (2788, 3916, 605)), 2, 4, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0229 : BasePool := (.leaf ⟨((2893, 3776, -920),
    (224, -1307, -4660), (-3880, 2740, -955)), 3, 4, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0230 : BasePool := (.node gPool1p36_pool36_part_0228
    gPool1p36_pool36_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0231 : BasePool := (.leaf ⟨((-2405, -1300, 4000),
    (3820, 1253, 2704), (-1760, 4496, 403)), 3, 5, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0232 : BasePool := (.leaf ⟨((-4435, 712, 1816), (-920,
    -4741, -388), (1720, -700, 4475)), 4, 5, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0233 : BasePool := (.node gPool1p36_pool36_part_0231
    gPool1p36_pool36_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0234 : BasePool := (.node gPool1p36_pool36_part_0230
    gPool1p36_pool36_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0235 : BasePool := (.node gPool1p36_pool36_part_0227
    gPool1p36_pool36_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0236 : BasePool := (.leaf ⟨((-205,
    -4336, 2152), (-3920, -1115, -2620), (2840, -1852, -3461)), 2, 5, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0237 : BasePool := (.leaf ⟨((4475,
    -1400, -1220), (1592, 4531, 640), (956, -992, 4645)), 4, 1, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0238 : BasePool := (.node gPool1p36_pool36_part_0236
    gPool1p36_pool36_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0239 : BasePool := (.leaf ⟨((2245,
    4232, -724), (-2840, 851, -3832), (-3220, 2200, 2875)), 4, 5, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0240 : BasePool := (.leaf ⟨((-95, -2090,
    4370), (-418, -4351, -2090), (4826, -418, -95)), 2, 4, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0241 : BasePool := (.node gPool1p36_pool36_part_0239
    gPool1p36_pool36_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0242 : BasePool := (.node gPool1p36_pool36_part_0238
    gPool1p36_pool36_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0243 : BasePool := (.leaf ⟨((1075,
    4720, -200), (-4016, 805, -2588), (-2488, 740, 4091)), 1, 2, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0244 : BasePool := (.leaf ⟨((2765, -3880,
    880), (-2728, -2629, -3020), (2896, 1228, -3685)), 2, 1, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0245 : BasePool := (.node gPool1p36_pool36_part_0243
    gPool1p36_pool36_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0246 : BasePool := (.leaf ⟨((-763, 1316,
    4600), (-484, 4613, -1400), (-4760, -680, -595)), 2, 1, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0247 : BasePool := (.leaf ⟨((-4435, -920, -1720),
    (712, -4741, 700), (-1816, 388, 4475)), 3, 4, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0248 : BasePool := (.node gPool1p36_pool36_part_0246
    gPool1p36_pool36_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0249 : BasePool := (.node gPool1p36_pool36_part_0245
    gPool1p36_pool36_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0250 : BasePool := (.node gPool1p36_pool36_part_0242
    gPool1p36_pool36_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0251 : BasePool := (.node gPool1p36_pool36_part_0235
    gPool1p36_pool36_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0252 : BasePool := (.node gPool1p36_pool36_part_0220
    gPool1p36_pool36_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0253 : BasePool := (.node gPool1p36_pool36_part_0189
    gPool1p36_pool36_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0254 : BasePool := (.node gPool1p36_pool36_part_0126
    gPool1p36_pool36_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0255 : BasePool := (.leaf ⟨((1715, 680, -4480), (-4520,
    595,
    -1640), (320, 4760, 845)), 1,
    0, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0256 : BasePool := (.leaf ⟨((3245, -520, 3560), (-1720,
    -4435, 920), (3160, -1880, -3155)), 1, 0, 8,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0257 : BasePool := (.node gPool1p36_pool36_part_0255
    gPool1p36_pool36_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0258 : BasePool := (.leaf ⟨((3633, -2970, -1206), (594,
    2415, -4158), (3150, 2970, 2175)), 0, 2, 13,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0259 : BasePool := (.leaf ⟨((-207, 3930, -2826), (3726,
    1935, 2418), (3090, -2070, -3105)), 0, 2, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0260 : BasePool := (.node gPool1p36_pool36_part_0258
    gPool1p36_pool36_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0261 : BasePool := (.node gPool1p36_pool36_part_0257
    gPool1p36_pool36_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0262 : BasePool := (.leaf ⟨((945, 1770, 4410), (2322,
    -4095,
    1146), (4146, 1890, -1647)), 0, 2, 16,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0263 : BasePool := (.leaf ⟨((2385, -2958, 3006), (-1530,
    -3825, -2550), (3930, 306, -2817)), 0, 5, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0264 : BasePool := (.node gPool1p36_pool36_part_0262
    gPool1p36_pool36_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0265 : BasePool := (.leaf ⟨((-495, 3930, 2790), (4770,
    801,
    -282), (-690, 2718, -3951)), 0, 5, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0266 : BasePool := (.leaf ⟨((1565, 1220, -4420), (-3532,
    3299, -340), (2924, 3332, 1955)), 1, 1, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0267 : BasePool := (.node gPool1p36_pool36_part_0265
    gPool1p36_pool36_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0268 : BasePool := (.node gPool1p36_pool36_part_0264
    gPool1p36_pool36_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0269 : BasePool := (.node gPool1p36_pool36_part_0261
    gPool1p36_pool36_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0270 : BasePool := (.leaf ⟨((173, -136, -4840), (3736,
    -3077, 220), (-3080, -3740, -5)), 1, 1, 2,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0271 : BasePool := (.leaf ⟨((-2747, 1804, -3560), (2804,
    -2203, -3280), (-2840, -3920, 205)), 1, 1, 10,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0272 : BasePool := (.node gPool1p36_pool36_part_0270
    gPool1p36_pool36_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0273 : BasePool := (.leaf ⟨((3995, -340, 2720), (2732,
    101,
    -4000), (224, 4832, 275)), 1, 1, 15,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0274 : BasePool := (.leaf ⟨((-485, -80, -4820), (1552,
    -4589, -80), (-4564, -1552, 485)), 1, 1, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0275 : BasePool := (.node gPool1p36_pool36_part_0273
    gPool1p36_pool36_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0276 : BasePool := (.node gPool1p36_pool36_part_0272
    gPool1p36_pool36_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0277 : BasePool := (.leaf ⟨((-2555, -2840, 2980), (4072,
    -1229, 2320), (-604, 3728, 3035)), 1, 1,
    16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0278 : BasePool := (.leaf ⟨((-59, 4840, -212), (-488,
    205,
    4816), (4820, 80, 485)), 1, 2, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0279 : BasePool := (.node gPool1p36_pool36_part_0277
    gPool1p36_pool36_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0280 : BasePool := (.leaf ⟨((493, 4624, -1360), (3376,
    -1307, -3220), (-3440, -620, -3355)), 2, 1, 15,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0281 : BasePool := (.leaf ⟨((2363, -3400, -2516), (3880,
    595, 2840), (-1684, -3400, 3013)), 2, 2, 2,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0282 : BasePool := (.node gPool1p36_pool36_part_0280
    gPool1p36_pool36_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0283 : BasePool := (.node gPool1p36_pool36_part_0279
    gPool1p36_pool36_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0284 : BasePool := (.node gPool1p36_pool36_part_0276
    gPool1p36_pool36_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0285 : BasePool := (.node gPool1p36_pool36_part_0269
    gPool1p36_pool36_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0286 : BasePool := (.leaf ⟨((3269, 3400, -1108), (-3208,
    2125, -2944),
    (-1580, 2720, 3685)), 3, 2, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0287 : BasePool := (.leaf ⟨((-3077, 3740, 136), (-220,
    -5,
    -4840), (-3736,
    -3080, 173)), 3, 3, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0288 : BasePool := (.node gPool1p36_pool36_part_0286
    gPool1p36_pool36_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0289 : BasePool := (.leaf ⟨((-4403, 2000, -296), (-1360,
    -2405, 3980), (1496,
    3700, 2747)), 3, 3, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0290 : BasePool := (.leaf ⟨((-901, 3640, 3068), (-1768,
    -3155, 3224), (4420, -520,
    1915)), 3, 3, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0291 : BasePool := (.node gPool1p36_pool36_part_0289
    gPool1p36_pool36_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0292 : BasePool := (.node gPool1p36_pool36_part_0288
    gPool1p36_pool36_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0293 : BasePool := (.leaf ⟨((-355, -4820, 340), (196,
    -355,
    -4828), (4828,
    -340, 221)), 4, 3, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0294 : BasePool := (.leaf ⟨((-1615, -646, 4522), (-1330,
    4655, 190), (-4370, -1178,
    -1729)), 2, 5, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0295 : BasePool := (.node gPool1p36_pool36_part_0293
    gPool1p36_pool36_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0296 : BasePool := (.leaf ⟨((3805, -1460, -2620), (340,
    -3995, 2720), (-2980,
    -2320, -3035)), 2, 0, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0297 : BasePool := (.leaf ⟨((2275, -4100, 1220), (4220,
    1925, -1400), (700, 1720,
    4475)), 2, 0, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0298 : BasePool := (.node gPool1p36_pool36_part_0296
    gPool1p36_pool36_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0299 : BasePool := (.node gPool1p36_pool36_part_0295
    gPool1p36_pool36_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0300 : BasePool := (.node gPool1p36_pool36_part_0292
    gPool1p36_pool36_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0301 : BasePool := (.leaf ⟨((-605, -4660, 1180), (-1460,
    -955,
    -4520), (4580, -920, -1285)), 3, 0, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0302 : BasePool := (.leaf ⟨((495, -4230, -2310), (-4818,
    -495,
    -126), (-126, 2310, -4257)), 0, 3, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0303 : BasePool := (.node gPool1p36_pool36_part_0301
    gPool1p36_pool36_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0304 : BasePool := (.leaf ⟨((-3035, -2620, 2720), (-3644,
    1115, -2992), (992, -3920, -2669)), 4, 2, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0305 : BasePool := (.leaf ⟨((-2669, 3808, 1360), (3808,
    1819,
    2380), (1360, 2380, -3995)), 1, 1, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0306 : BasePool := (.node gPool1p36_pool36_part_0304
    gPool1p36_pool36_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0307 : BasePool := (.node gPool1p36_pool36_part_0303
    gPool1p36_pool36_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0308 : BasePool := (.leaf ⟨((1075, -4280, -2000),
    (3400, 2125, -2720), (3280, -800, 3475)), 1, 0, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0309 : BasePool := (.leaf ⟨((-2125, 1720, -4000), (-3400,
    2125, 2720), (2720, 4000, 275)), 3, 0, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0310 : BasePool := (.node gPool1p36_pool36_part_0308
    gPool1p36_pool36_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0311 : BasePool := (.leaf ⟨((-1507, -4580, 476), (3020,
    -605, 3740), (-3476, 1460, 3043)), 3, 3, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0312 : BasePool := (.leaf ⟨((1615, -3230, -3230), (4370,
    95,
    2090), (-1330, -3610, 2945)), 1, 0, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0313 : BasePool := (.node gPool1p36_pool36_part_0311
    gPool1p36_pool36_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0314 : BasePool := (.node gPool1p36_pool36_part_0310
    gPool1p36_pool36_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0315 : BasePool := (.node gPool1p36_pool36_part_0307
    gPool1p36_pool36_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0316 : BasePool := (.node gPool1p36_pool36_part_0300
    gPool1p36_pool36_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0317 : BasePool := (.node gPool1p36_pool36_part_0285
    gPool1p36_pool36_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0318 : BasePool := (.leaf ⟨((3825, -306, -2958), (1530,
    4335, 1530), (2550, -2142, 3519)), 0, 5, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0319 : BasePool := (.leaf ⟨((-4095,
    2550, 450), (-2550, -3825, -1530), (-450, -1530, 4575)), 0, 0, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0320 : BasePool := (.node gPool1p36_pool36_part_0318
    gPool1p36_pool36_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0321 : BasePool := (.leaf ⟨((945,
    -4710, -630), (1770, 945, -4410), (4410, 630, 1905)), 0, 0, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0322 : BasePool := (.leaf ⟨((3825, -2550,
    1530), (-2550, -4095, -450), (1530, -450, -4575)), 0, 0, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0323 : BasePool := (.node gPool1p36_pool36_part_0321
    gPool1p36_pool36_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0324 : BasePool := (.node gPool1p36_pool36_part_0320
    gPool1p36_pool36_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0325 : BasePool := (.leaf ⟨((-3105, -1530, 3390), (3510,
    255, 3330), (-1230, 4590, 945)), 0, 0, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0326 : BasePool := (.leaf ⟨((731,
    -2992, -3740), (2992, -2669, 2720), (-3740, -2720, 1445)), 2, 1, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0327 : BasePool := (.node gPool1p36_pool36_part_0325
    gPool1p36_pool36_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0328 : BasePool := (.leaf ⟨((4709, -1088, -340), (1088,
    3859, 2720), (-340, -2720, 3995)), 3, 1, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0329 : BasePool := (.leaf ⟨((-1445, 4352, 1564), (-2720,
    -2125, 3400), (3740, 136, 3077)), 3, 6, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0330 : BasePool := (.node gPool1p36_pool36_part_0328
    gPool1p36_pool36_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0331 : BasePool := (.node gPool1p36_pool36_part_0327
    gPool1p36_pool36_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0332 : BasePool := (.node gPool1p36_pool36_part_0324
    gPool1p36_pool36_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0333 : BasePool := (.leaf ⟨((1729, -4370, -1178), (-4522,
    -1615, -646), (190, 1330, -4655)), 1, 2, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0334 : BasePool := (.leaf ⟨((-3485, -2380, -2380), (-476,
    -3043, 3740), (-3332, 2924, 1955)), 4, 1, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0335 : BasePool := (.node gPool1p36_pool36_part_0333
    gPool1p36_pool36_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0336 : BasePool := (.leaf ⟨((-4545, -690, -1530), (-1470,
    -495, 4590), (-810, 4770, 255)), 0, 0, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0337 : BasePool := (.leaf ⟨((-3995, 340, 2720), (-340,
    4709,
    -1088), (-2720, -1088, -3859)), 2, 5, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0338 : BasePool := (.node gPool1p36_pool36_part_0336
    gPool1p36_pool36_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0339 : BasePool := (.node gPool1p36_pool36_part_0335
    gPool1p36_pool36_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0340 : BasePool := (.leaf ⟨((3451, -3332, -680), (-68,
    901,
    -4760), (3400, 3400, 595)), 1, 1, 0,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0341 : BasePool := (.leaf ⟨((-3451, 680, 3332), (3400,
    595,
    3400), (68, 4760, -901)), 1, 2, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0342 : BasePool := (.node gPool1p36_pool36_part_0340
    gPool1p36_pool36_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0343 : BasePool := (.leaf ⟨((-4165, 884, -2312), (2380,
    187,
    -4216), (-680, -4760, -595)), 2, 6, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0344 : BasePool := (.leaf ⟨((-2125, 4216, -1088), (-3400,
    -2363, -2516), (-2720, -340, 3995)), 4, 6, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0345 : BasePool := (.node gPool1p36_pool36_part_0343
    gPool1p36_pool36_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0346 : BasePool := (.node gPool1p36_pool36_part_0342
    gPool1p36_pool36_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0347 : BasePool := (.node gPool1p36_pool36_part_0339
    gPool1p36_pool36_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0348 : BasePool := (.node gPool1p36_pool36_part_0332
    gPool1p36_pool36_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0349 : BasePool := (.leaf ⟨((2033, -4370, -494), (-950,
    95,
    -4750), (4294, 2090, -817)), 4,
    3, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0350 : BasePool := (.leaf ⟨((3995, 340, 2720), (-2516,
    2363,
    3400), (-1088, -4216, 2125)), 3, 4, 0,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0351 : BasePool := (.node gPool1p36_pool36_part_0349
    gPool1p36_pool36_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0352 : BasePool := (.leaf ⟨((-3077, 1564, 3400), (-3740,
    -1445, -2720), (136, -4352, 2125)), 1, 1,
    0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0353 : BasePool := (.leaf ⟨((-3077, 3400, 1564), (-136,
    -2125, 4352), (3740, 2720, 1445)), 1, 2, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0354 : BasePool := (.node gPool1p36_pool36_part_0352
    gPool1p36_pool36_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0355 : BasePool := (.node gPool1p36_pool36_part_0351
    gPool1p36_pool36_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0356 : BasePool := (.leaf ⟨((3155, -920, -3560), (-1880,
    -4435, -520), (-3160, 1720, -3245)), 4, 0,
    9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0357 : BasePool := (.leaf ⟨((3995, 2380, -1360), (980,
    -3485, -3220), (-2560, 2380, -3355)), 3, 0, 3,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0358 : BasePool := (.node gPool1p36_pool36_part_0356
    gPool1p36_pool36_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0359 : BasePool := (.leaf ⟨((4195, -1060, 2180), (-1340,
    -4645, 320), (2020, -880, -4315)), 4, 0, 10,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0360 : BasePool := (.leaf ⟨((-3279, 1278, -3330), (-3222,
    879, 3510), (1530, 4590, 255)), 0, 1, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0361 : BasePool := (.node gPool1p36_pool36_part_0359
    gPool1p36_pool36_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0362 : BasePool := (.node gPool1p36_pool36_part_0358
    gPool1p36_pool36_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0363 : BasePool := (.node gPool1p36_pool36_part_0355
    gPool1p36_pool36_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0364 : BasePool := (.leaf ⟨((-3825, -1530, -2550),
    (-2958,
    2385, 3006), (306, 3930, -2817)),
    0, 2, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0365 : BasePool := (.leaf ⟨((4475, -700, 1720), (-1220,
    2275, 4100), (-1400, -4220, 1925)), 2, 0,
    6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0366 : BasePool := (.node gPool1p36_pool36_part_0364
    gPool1p36_pool36_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0367 : BasePool := (.leaf ⟨((955, -920, -4660), (4520,
    -1285, 1180), (-1460, -4580, 605)), 2, 0,
    8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0368 : BasePool := (.leaf ⟨((2125, -2720, -3400), (-800,
    3475, -3280), (4280, 2000, 1075)), 2, 0, 10,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0369 : BasePool := (.node gPool1p36_pool36_part_0367
    gPool1p36_pool36_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0370 : BasePool := (.node gPool1p36_pool36_part_0366
    gPool1p36_pool36_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0371 : BasePool := (.leaf ⟨((-955, 4660, 920), (-1460,
    605,
    -4580), (-4520, -1180, 1285)), 3,
    0, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0372 : BasePool := (.leaf ⟨((3365, 1180, -3280), (-2180,
    -2845, -3260), (-2720, 3740, -1445)), 3, 0,
    10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0373 : BasePool := (.node gPool1p36_pool36_part_0371
    gPool1p36_pool36_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0374 : BasePool := (.leaf ⟨((-2125, 3400, 2720), (-4280,
    -1075, -2000), (-800, -3280, 3475)), 3,
    0, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0375 : BasePool := (.leaf ⟨((595, -4600, -1400), (3400,
    -595, 3400), (-3400, -1400, 3155)), 3, 0, 18,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0376 : BasePool := (.node gPool1p36_pool36_part_0374
    gPool1p36_pool36_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0377 : BasePool := (.node gPool1p36_pool36_part_0373
    gPool1p36_pool36_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0378 : BasePool := (.node gPool1p36_pool36_part_0370
    gPool1p36_pool36_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0379 : BasePool := (.node gPool1p36_pool36_part_0363
    gPool1p36_pool36_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0380 : BasePool := (.node gPool1p36_pool36_part_0348
    gPool1p36_pool36_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0381 : BasePool := (.node gPool1p36_pool36_part_0317
    gPool1p36_pool36_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0382 : BasePool := (.leaf ⟨((4305, 1890, 1170), (2214,
    -3873,
    -1890), (198, 2214, -4305)), 0, 1, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0383 : BasePool := (.leaf ⟨((-1647, -1146, 4410), (-1890,
    -4095,
    -1770), (4146, -2322, 945)), 0, 1, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0384 : BasePool := (.node gPool1p36_pool36_part_0382
    gPool1p36_pool36_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0385 : BasePool := (.leaf ⟨((2097, -4254, 990), (-2070,
    -1935,
    -3930), (3846, 1278, -2655)), 0, 1, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0386 : BasePool := (.leaf ⟨((-3825, -150, -2970), (2754,
    1647, -3630),
    (1122, -4554, -1215)), 0, 1, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0387 : BasePool := (.node gPool1p36_pool36_part_0385
    gPool1p36_pool36_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0388 : BasePool := (.node gPool1p36_pool36_part_0384
    gPool1p36_pool36_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0389 : BasePool := (.leaf ⟨((-1377, 3714, 2790), (1530,
    -2385, 3930), (4386, 1998, -495)), 0, 1, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0390 : BasePool := (.leaf ⟨((-4767, -630, 594), (-306,
    4335,
    2142), (-810, 2070, -4305)), 0, 2, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0391 : BasePool := (.node gPool1p36_pool36_part_0389
    gPool1p36_pool36_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0392 : BasePool := (.leaf ⟨((-4671, -1230, 378), (-630,
    945,
    -4710), (1122, -4590, -1071)), 0, 3, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0393 : BasePool := (.leaf ⟨((495, -126, -4818), (-2310,
    -4257,
    -126), (-4230, 2310, -495)), 0, 5, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0394 : BasePool := (.node gPool1p36_pool36_part_0392
    gPool1p36_pool36_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0395 : BasePool := (.node gPool1p36_pool36_part_0391
    gPool1p36_pool36_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0396 : BasePool := (.node gPool1p36_pool36_part_0388
    gPool1p36_pool36_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0397 : BasePool := (.leaf ⟨((4575, 1278, 954),
    (-1530, 4335, 1530), (-450, -1746, 4497)), 0, 5, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0398 : BasePool := (.leaf ⟨((-255, 2214, 4302), (4590,
    1473, -486), (-1530, 4050, -2175)), 0, 5, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0399 : BasePool := (.node gPool1p36_pool36_part_0397
    gPool1p36_pool36_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0400 : BasePool := (.leaf ⟨((-4335, 1278, -1746),
    (-1530, -4575, 450), (-1530, 954, 4497)), 0, 5, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0401 : BasePool := (.leaf ⟨((-1215, 198, 4686), (3630,
    3105, 810), (-2970, 3714, -927)), 0, 6, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0402 : BasePool := (.node gPool1p36_pool36_part_0400
    gPool1p36_pool36_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0403 : BasePool := (.node gPool1p36_pool36_part_0399
    gPool1p36_pool36_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0404 : BasePool := (.leaf ⟨((4737, -234, 990),
    (-990, -2145, 4230), (234, -4338, -2145)), 0, 1, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0405 : BasePool := (.leaf ⟨((4737, 990, -234), (234,
    -2145, -4338), (-990, 4230, -2145)), 0, 2, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0406 : BasePool := (.node gPool1p36_pool36_part_0404
    gPool1p36_pool36_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0407 : BasePool := (.leaf ⟨((-2385, -630, 4170), (4062,
    945, 2466), (-1134, 4710, 63)), 0, 2, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0408 : BasePool := (.leaf ⟨((4335, -2070, 630), (-2142,
    -4305,
    594), (306, -810, -4767)), 0, 2, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0409 : BasePool := (.node gPool1p36_pool36_part_0407
    gPool1p36_pool36_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0410 : BasePool := (.node gPool1p36_pool36_part_0406
    gPool1p36_pool36_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0411 : BasePool := (.node gPool1p36_pool36_part_0403
    gPool1p36_pool36_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0412 : BasePool := (.node gPool1p36_pool36_part_0396
    gPool1p36_pool36_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0413 : BasePool := (.leaf ⟨((-1071,
    4590, -1122), (2310, -495, -4230), (-4122, -1470, -2079)), 0, 3, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0414 : BasePool := (.leaf ⟨((3519,
    -3330, -42), (-2550, -2655, -3150), (2142, 2310, -3681)), 0, 3, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0415 : BasePool := (.node gPool1p36_pool36_part_0413
    gPool1p36_pool36_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0416 : BasePool := (.leaf ⟨((-879, 3222, 3510), (-1278,
    3279, -3330), (-4590, -1530, 255)), 0, 4, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0417 : BasePool := (.leaf ⟨((3105,
    -3090, -2070), (2826, 207, 3930), (-2418, -3726, 1935)), 0, 4, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0418 : BasePool := (.node gPool1p36_pool36_part_0416
    gPool1p36_pool36_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0419 : BasePool := (.node gPool1p36_pool36_part_0415
    gPool1p36_pool36_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0420 : BasePool := (.leaf ⟨((-3519, 2142, 2550), (-42,
    3681,
    -3150), (-3330, -2310, -2655)), 0, 4, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0421 : BasePool := (.leaf ⟨((-3825, 2550, -1530), (2286,
    927, -4170), (-1902, -4014, -1935)), 0, 4, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0422 : BasePool := (.node gPool1p36_pool36_part_0420
    gPool1p36_pool36_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0423 : BasePool := (.leaf ⟨((-1935, 4014, 1902), (-4170,
    -927, -2286), (-1530, -2550, 3825)), 0, 5, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0424 : BasePool := (.leaf ⟨((4095, -1890, 1770), (1146,
    -1647, -4410), (2322, 4146, -945)), 0, 1, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0425 : BasePool := (.node gPool1p36_pool36_part_0423
    gPool1p36_pool36_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0426 : BasePool := (.node gPool1p36_pool36_part_0422
    gPool1p36_pool36_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0427 : BasePool := (.node gPool1p36_pool36_part_0419
    gPool1p36_pool36_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0428 : BasePool := (.leaf ⟨((1215, -2970, -3630), (-4686,
    -927, -810), (-198, 3714, -3105)),
    0, 4, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0429 : BasePool := (.leaf ⟨((-1613, 4216, -1760), (3784,
    187, -3020), (-2560, -2380, -3355)), 1, 1,
    3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0430 : BasePool := (.node gPool1p36_pool36_part_0428
    gPool1p36_pool36_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0431 : BasePool := (.leaf ⟨((-2363, 4216, 340), (-4184,
    -2387, 520), (620, -40, 4805)), 1, 1, 5,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0432 : BasePool := (.leaf ⟨((-3923, -2264, 1720), (136,
    -3077, -3740), (2840, -2980, 2555)), 1, 1, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0433 : BasePool := (.node gPool1p36_pool36_part_0431
    gPool1p36_pool36_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0434 : BasePool := (.node gPool1p36_pool36_part_0430
    gPool1p36_pool36_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0435 : BasePool := (.leaf ⟨((1285, -920, -4580), (1768,
    -4301, 1360), (-4324, -2032, -805)), 1, 1,
    9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0436 : BasePool := (.leaf ⟨((4403, 1904, 680), (-1904,
    4453,
    -140), (-680, -140, 4795)), 1, 1, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0437 : BasePool := (.node gPool1p36_pool36_part_0435
    gPool1p36_pool36_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0438 : BasePool := (.leaf ⟨((2077, 340, -4364), (4060,
    -1955, 1780), (-1636, -4420, -1123)), 1, 2, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0439 : BasePool := (.leaf ⟨((1613, 1760, -4216), (2560,
    3355, 2380), (3784, -3020, 187)), 1, 2, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0440 : BasePool := (.node gPool1p36_pool36_part_0438
    gPool1p36_pool36_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0441 : BasePool := (.node gPool1p36_pool36_part_0437
    gPool1p36_pool36_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0442 : BasePool := (.node gPool1p36_pool36_part_0434
    gPool1p36_pool36_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0443 : BasePool := (.node gPool1p36_pool36_part_0427
    gPool1p36_pool36_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0444 : BasePool := (.node gPool1p36_pool36_part_0412
    gPool1p36_pool36_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0445 : BasePool := (.leaf ⟨((-3923, 1720, -2264), (-2840,
    -2555, 2980), (-136,
    3740, 3077)), 1, 2, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0446 : BasePool := (.leaf ⟨((-1915, 1220, 4280), (-1796,
    -4475, 472), (4072, -1400,
    2221)), 1, 2, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0447 : BasePool := (.node gPool1p36_pool36_part_0445
    gPool1p36_pool36_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0448 : BasePool := (.leaf ⟨((595, -4520, -1640), (4216,
    1285, -2012), (2312, -1180,
    4091)), 1, 2, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0449 : BasePool := (.leaf ⟨((-4091, 1180, -2312), (2012,
    -1285, -4216), (-1640, -4520,
    595)), 1, 3, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0450 : BasePool := (.node gPool1p36_pool36_part_0448
    gPool1p36_pool36_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0451 : BasePool := (.node gPool1p36_pool36_part_0447
    gPool1p36_pool36_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0452 : BasePool := (.leaf ⟨((-35, 3820, 2980), (-964,
    2915,
    -3748), (-4748,
    -620, 739)), 1, 3, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0453 : BasePool := (.leaf ⟨((4421, 1880, -628), (1928,
    -4435, 296), (-460, -520,
    -4795)), 1, 3, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0454 : BasePool := (.node gPool1p36_pool36_part_0452
    gPool1p36_pool36_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0455 : BasePool := (.leaf ⟨((1955, -4420, -340), (-2924,
    -1565, 3532), (-3332,
    -1220, -3299)), 1, 3, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0456 : BasePool := (.leaf ⟨((-4091, -2312, 1180), (-1640,
    595, -4520), (2012,
    -4216, -1285)), 1, 4, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0457 : BasePool := (.node gPool1p36_pool36_part_0455
    gPool1p36_pool36_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0458 : BasePool := (.node gPool1p36_pool36_part_0454
    gPool1p36_pool36_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0459 : BasePool := (.node gPool1p36_pool36_part_0451
    gPool1p36_pool36_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0460 : BasePool := (.leaf ⟨((2501, -2968, 2900), (-3560,
    205, 3280), (-2132, -3824, -2075)), 1, 4, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0461 : BasePool := (.leaf ⟨((35, -2980, -3820), (-4748,
    739,
    -620), (964, 3748, -2915)), 1, 4, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0462 : BasePool := (.node gPool1p36_pool36_part_0460
    gPool1p36_pool36_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0463 : BasePool := (.leaf ⟨((-1075, 4400, -1720), (-2992,
    731,
    3740), (3656, 1892, 2555)), 1, 4, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0464 : BasePool := (.leaf ⟨((-4421, 628, -1880), (-460,
    -4795, -520),
    (-1928, -296, 4435)), 1, 4, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0465 : BasePool := (.node gPool1p36_pool36_part_0463
    gPool1p36_pool36_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0466 : BasePool := (.node gPool1p36_pool36_part_0462
    gPool1p36_pool36_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0467 : BasePool := (.leaf ⟨((1955, -340, -4420), (-3332,
    -3299, -1220), (-2924, 3532, -1565)), 1, 4, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0468 : BasePool := (.leaf ⟨((2725, -2576, -3068), (-3280,
    -3565, 80), (-2300, 2032, -3749)), 1, 5, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0469 : BasePool := (.node gPool1p36_pool36_part_0467
    gPool1p36_pool36_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0470 : BasePool := (.leaf ⟨((-1925, 3652, 2536), (-4100,
    -389, -2552), (-1720, -3160, 3245)), 1, 5, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0471 : BasePool := (.leaf ⟨((4805, -520, -340), (-40,
    2387,
    -4216), (620, 4184, 2363)), 1, 6, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0472 : BasePool := (.node gPool1p36_pool36_part_0470
    gPool1p36_pool36_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0473 : BasePool := (.node gPool1p36_pool36_part_0469
    gPool1p36_pool36_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0474 : BasePool := (.node gPool1p36_pool36_part_0466
    gPool1p36_pool36_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0475 : BasePool := (.node gPool1p36_pool36_part_0459
    gPool1p36_pool36_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0476 : BasePool := (.leaf ⟨((5, 3740,
    3080), (-220, 3077, -3736), (-4840, -136, 173)), 1, 6, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0477 : BasePool := (.leaf ⟨((-2725, 3068, 2576),
    (-2300, -3749, 2032), (3280, -80, 3565)), 1, 6, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0478 : BasePool := (.node gPool1p36_pool36_part_0476
    gPool1p36_pool36_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0479 : BasePool := (.leaf ⟨((1925, -2536, -3652),
    (1720, -3245, 3160), (-4100, -2552, -389)), 1, 6, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0480 : BasePool := (.leaf ⟨((-2851, 3332, -2060),
    (3860, 1955, -2180), (-668, -2924, -3805)), 2, 1, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0481 : BasePool := (.node gPool1p36_pool36_part_0479
    gPool1p36_pool36_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0482 : BasePool := (.node gPool1p36_pool36_part_0478
    gPool1p36_pool36_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0483 : BasePool := (.leaf ⟨((3805, 340,
    -2980), (-2972, -221, -3820), (-404, 4828, 35)), 2, 1, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0484 : BasePool := (.leaf ⟨((-1885, 620, 4420),
    (-772, -4771, 340), (4396, -572, 1955)), 2, 1, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0485 : BasePool := (.node gPool1p36_pool36_part_0483
    gPool1p36_pool36_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0486 : BasePool := (.leaf ⟨((-1915, 2180, 3880),
    (-2692, -3931, 880), (3544, -1808, 2765)), 2, 1, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0487 : BasePool := (.leaf ⟨((3451, -3332, 680), (-1540,
    -2395, -3920), (3032, 2576, -2765)), 2, 1, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0488 : BasePool := (.node gPool1p36_pool36_part_0486
    gPool1p36_pool36_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0489 : BasePool := (.node gPool1p36_pool36_part_0485
    gPool1p36_pool36_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0490 : BasePool := (.node gPool1p36_pool36_part_0482
    gPool1p36_pool36_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0491 : BasePool := (.leaf ⟨((4741, 388,
    920), (700, -4475, -1720), (712, 1816, -4435)), 2, 1, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0492 : BasePool := (.leaf ⟨((4067, -2044, 1660),
    (2444, 4067, -980), (-980, 1660, 4445)), 2, 1, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0493 : BasePool := (.node gPool1p36_pool36_part_0491
    gPool1p36_pool36_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0494 : BasePool := (.leaf ⟨((3995, -340, -2720),
    (2732, 101, 4000), (-224, -4832, 275)), 2, 1, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0495 : BasePool := (.leaf ⟨((-2669, 3808, -1360), (2720,
    485, -3980), (-2992, -2956, -2405)), 2, 1, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0496 : BasePool := (.node gPool1p36_pool36_part_0494
    gPool1p36_pool36_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0497 : BasePool := (.node gPool1p36_pool36_part_0493
    gPool1p36_pool36_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0498 : BasePool := (.leaf ⟨((3995, 1460,
    2320), (1972, -4379, -640), (1904, 1472, -4205)), 2, 1, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0499 : BasePool := (.leaf ⟨((901, -4760, 68),
    (1432, 205, -4624), (4540, 880, 1445)), 2, 2, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0500 : BasePool := (.node gPool1p36_pool36_part_0498
    gPool1p36_pool36_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0501 : BasePool := (.leaf ⟨((-3355, -2380, 2560),
    (-844, 3995, 2608), (-3392, 1360, -3181)), 2, 2, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0502 : BasePool := (.leaf ⟨((-3355, -3220, 1360), (3476,
    -2875, 1768), (-368, 2200, 4301)), 2, 2, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0503 : BasePool := (.node gPool1p36_pool36_part_0501
    gPool1p36_pool36_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0504 : BasePool := (.node gPool1p36_pool36_part_0500
    gPool1p36_pool36_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0505 : BasePool := (.node gPool1p36_pool36_part_0497
    gPool1p36_pool36_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0506 : BasePool := (.node gPool1p36_pool36_part_0490
    gPool1p36_pool36_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0507 : BasePool := (.node gPool1p36_pool36_part_0475
    gPool1p36_pool36_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0508 : BasePool := (.node gPool1p36_pool36_part_0444
    gPool1p36_pool36_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0509 : BasePool := (.node gPool1p36_pool36_part_0381
    gPool1p36_pool36_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p36_pool36_part_0510 : BasePool := (.node gPool1p36_pool36_part_0254
    gPool1p36_pool36_part_0509)

/-- Generated certificate root. -/
noncomputable def pool36 : BasePool := gPool1p36_pool36_part_0510

theorem pool36_ok : poolValid 17 19 dirs17 dirs19 pool36 = true := by
  decide +kernel

end Sun273568.Quad.Geo1
