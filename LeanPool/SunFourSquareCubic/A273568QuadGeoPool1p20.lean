/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable1

/-! # Quad Geo Pool1p20 -/

@[expose] public section

namespace Sun273568.Quad.Geo1
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool20` for the quad geo pool1p20 case. -/
noncomputable abbrev gPool1p20_pool20_part_0000 : BasePool := (.leaf ⟨((-4445, 740, 1780), (-1660,
    805, -4480), (-980, -4720, -485)), 3, 0, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0001 : BasePool := (.leaf ⟨((5, -3740, -3080), (3740,
    -1955,
    2380), (-3080, -2380, 2885)), 4, 0, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0002 : BasePool := (.node gPool1p20_pool20_part_0000
    gPool1p20_pool20_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0003 : BasePool := (.leaf ⟨((2405, -3440, -2420), (-1760,
    -3355, 3020), (-3820, -620, -2915)), 4, 0, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0004 : BasePool := (.leaf ⟨((845, 4480, -1640), (-320,
    1715,
    4520), (4760, -680, 595)), 4, 0, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0005 : BasePool := (.node gPool1p20_pool20_part_0003
    gPool1p20_pool20_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0006 : BasePool := (.node gPool1p20_pool20_part_0002
    gPool1p20_pool20_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0007 : BasePool := (.leaf ⟨((595, 4760, 680), (-1640,
    845, -4480), (-4520, 320, 1715)), 4, 0, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0008 : BasePool := (.leaf ⟨((-2245, -2840, -3220), (1960,
    2555,
    -3620), (3820, -2980, -35)), 3, 0, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0009 : BasePool := (.node gPool1p20_pool20_part_0007
    gPool1p20_pool20_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0010 : BasePool := (.leaf ⟨((2405, 3440, 2420), (1760,
    -3355,
    3020), (3820, -620, -2915)), 1, 0, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0011 : BasePool := (.leaf ⟨((-845, 4760, 320), (-1640,
    -595,
    4520),
    (4480, 680, 1715)), 4, 0, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0012 : BasePool := (.node gPool1p20_pool20_part_0010
    gPool1p20_pool20_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0013 : BasePool := (.node gPool1p20_pool20_part_0009
    gPool1p20_pool20_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0014 : BasePool := (.node gPool1p20_pool20_part_0006
    gPool1p20_pool20_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0015 : BasePool := (.leaf ⟨((-1935, -1530, -4170),
    (-4386, 1377, 1530), (702, 4386, -1935)), 0, 1, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0016 : BasePool := (.leaf ⟨((2385, -4170, 630), (-1134,
    63, 4710), (-4062, -2466, -945)), 0, 1, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0017 : BasePool := (.node gPool1p20_pool20_part_0015
    gPool1p20_pool20_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0018 : BasePool := (.leaf ⟨((-3825, 2550, 1530), (-2466,
    -4113, 690), (1662, -234, 4545)), 0, 1, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0019 : BasePool := (.leaf ⟨((-495, 4770, 690), (3930,
    801,
    -2718), (-2790, 282, -3951)), 0, 6, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0020 : BasePool := (.node gPool1p20_pool20_part_0018
    gPool1p20_pool20_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0021 : BasePool := (.node gPool1p20_pool20_part_0017
    gPool1p20_pool20_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0022 : BasePool := (.leaf ⟨((-3825, 2466, 1662),
    (-2550, -4113, 234), (1530, -690, 4545)), 0, 6, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0023 : BasePool := (.leaf ⟨((2995, -2240, -3080), (2240,
    4205, -880), (3080, -880, 3635)), 1, 0, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0024 : BasePool := (.node gPool1p20_pool20_part_0022
    gPool1p20_pool20_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0025 : BasePool := (.leaf ⟨((4497, -954, 1530), (-450,
    -4575, -1530), (1746, 1278, -4335)), 0, 1, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0026 : BasePool := (.leaf ⟨((1041, 4338, 1890), (4662,
    -609,
    -1170), (-810, 2070, -4305)), 0, 1, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0027 : BasePool := (.node gPool1p20_pool20_part_0025
    gPool1p20_pool20_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0028 : BasePool := (.node gPool1p20_pool20_part_0024
    gPool1p20_pool20_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0029 : BasePool := (.node gPool1p20_pool20_part_0021
    gPool1p20_pool20_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0030 : BasePool := (.node gPool1p20_pool20_part_0014
    gPool1p20_pool20_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0031 : BasePool := (.leaf ⟨((-4767,
    594, -630), (-810, -4305, 2070), (-306, 2142, 4335)), 0, 1, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0032 : BasePool := (.leaf ⟨((-3231, 1242,
    3390), (-2958, -3519, -1530), (2070, -3090, 3105)), 0, 1, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0033 : BasePool := (.node gPool1p20_pool20_part_0031
    gPool1p20_pool20_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0034 : BasePool := (.leaf ⟨((-1521,
    -4578, -450), (3978, -1071, -2550), (2310, -1170, 4095)), 0, 1, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0035 : BasePool := (.leaf ⟨((1071, -3522,
    -3150), (-3978, 1071, -2550), (2550, 3150, -2655)), 0, 1, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0036 : BasePool := (.node gPool1p20_pool20_part_0034
    gPool1p20_pool20_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0037 : BasePool := (.node gPool1p20_pool20_part_0033
    gPool1p20_pool20_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0038 : BasePool := (.leaf ⟨((-1377, 3414, -3150), (4590,
    495, -1470), (-714, -3402, -3375)), 0, 1, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0039 : BasePool := (.leaf ⟨((2097, -3390, -2754), (3546,
    3105, -1122), (2550, -1530, 3825)), 0, 2, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0040 : BasePool := (.node gPool1p20_pool20_part_0038
    gPool1p20_pool20_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0041 : BasePool := (.leaf ⟨((639, 4410, 1902), (3390,
    945,
    -3330), (-3402, 1770, -2961)), 0, 2, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0042 : BasePool := (.leaf ⟨((417, 1494, 4590), (-450,
    -4575,
    1530), (4806, -558, -255)), 0, 4, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0043 : BasePool := (.node gPool1p20_pool20_part_0041
    gPool1p20_pool20_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0044 : BasePool := (.node gPool1p20_pool20_part_0040
    gPool1p20_pool20_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0045 : BasePool := (.node gPool1p20_pool20_part_0037
    gPool1p20_pool20_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0046 : BasePool := (.leaf ⟨((-1935, 1530, 4170), (4386,
    1377, 1530), (-702, 4386, -1935)), 0, 4, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0047 : BasePool := (.leaf ⟨((-3903, 2754, -810), (-810,
    255,
    4770), (2754, 3978, 255)), 0, 4, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0048 : BasePool := (.node gPool1p20_pool20_part_0046
    gPool1p20_pool20_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0049 : BasePool := (.leaf ⟨((-3825, 2550, -1530), (-306,
    -2817, -3930), (-2958, -3006, 2385)), 0, 4, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0050 : BasePool := (.leaf ⟨((3105, 3630, 810), (3510,
    -2511,
    -2202), (-1230, 1998, -4239)), 0, 6, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0051 : BasePool := (.node gPool1p20_pool20_part_0049
    gPool1p20_pool20_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0052 : BasePool := (.node gPool1p20_pool20_part_0048
    gPool1p20_pool20_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0053 : BasePool := (.leaf ⟨((-3663, 3066, -810), (3150,
    3375, -1470), (-366, -1638, -4545)), 0, 1,
    5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0054 : BasePool := (.leaf ⟨((3105, -810, -3630), (-3714,
    -927, -2970), (-198, 4686, -1215)), 0, 1, 13,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0055 : BasePool := (.node gPool1p20_pool20_part_0053
    gPool1p20_pool20_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0056 : BasePool := (.leaf ⟨((-3681, 3150, -42), (-2310,
    -2655, 3330), (2142, 2550, 3519)), 0, 3, 16,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0057 : BasePool := (.leaf ⟨((849, 18, -4770), (-4518,
    -1551,
    -810), (-1530, 4590, -255)), 0, 4, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0058 : BasePool := (.node gPool1p20_pool20_part_0056
    gPool1p20_pool20_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0059 : BasePool := (.node gPool1p20_pool20_part_0055
    gPool1p20_pool20_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0060 : BasePool := (.node gPool1p20_pool20_part_0052
    gPool1p20_pool20_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0061 : BasePool := (.node gPool1p20_pool20_part_0045
    gPool1p20_pool20_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0062 : BasePool := (.node gPool1p20_pool20_part_0030
    gPool1p20_pool20_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0063 : BasePool := (.leaf ⟨((-2655, 2550, 3150), (-3150,
    1071, -3522), (-2550,
    -3978, 1071)), 0, 5, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0064 : BasePool := (.leaf ⟨((945, 4698, 714), (-1230,
    945,
    -4590), (-4590, 714,
    1377)), 0, 5, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0065 : BasePool := (.node gPool1p20_pool20_part_0063
    gPool1p20_pool20_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0066 : BasePool := (.leaf ⟨((4335, 306, -2142), (2070,
    -1983, 3906), (-630, -4410,
    -1905)), 0, 5, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0067 : BasePool := (.leaf ⟨((-495, -1998, -4386), (3930,
    2385, -1530), (2790, -3714,
    1377)), 0, 6, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0068 : BasePool := (.node gPool1p20_pool20_part_0066
    gPool1p20_pool20_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0069 : BasePool := (.node gPool1p20_pool20_part_0065
    gPool1p20_pool20_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0070 : BasePool := (.leaf ⟨((-1935, -3726, 2418), (-3930,
    207, -2826),
    (2070, -3090, -3105)), 0, 6, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0071 : BasePool := (.leaf ⟨((-2175, -4158, -1206),
    (-2970,
    2415, -2970),
    (3150, -594, -3633)), 0, 6, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0072 : BasePool := (.node gPool1p20_pool20_part_0070
    gPool1p20_pool20_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0073 : BasePool := (.leaf ⟨((-3375, 1470, 3150), (-1638,
    -4545, 366),
    (3066, -810, 3663)), 0, 2, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0074 : BasePool := (.leaf ⟨((-2175, 2970, -3150), (4158,
    2415, -594), (1206,
    -2970, -3633)), 0, 3, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0075 : BasePool := (.node gPool1p20_pool20_part_0073
    gPool1p20_pool20_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0076 : BasePool := (.node gPool1p20_pool20_part_0072
    gPool1p20_pool20_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0077 : BasePool := (.node gPool1p20_pool20_part_0069
    gPool1p20_pool20_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0078 : BasePool := (.leaf ⟨((-495, 690, 4770), (2790,
    3951,
    -282), (-3930, 2718, -801)), 0, 5, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0079 : BasePool := (.leaf ⟨((945, -4146, 2322), (-4410,
    -1647, -1146),
    (1770, -1890, -4095)), 0, 5, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0080 : BasePool := (.node gPool1p20_pool20_part_0078
    gPool1p20_pool20_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0081 : BasePool := (.leaf ⟨((-1715, 4480, -680), (3808,
    1819,
    2380), (2456, 308, -4165)), 1, 1, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0082 : BasePool := (.leaf ⟨((1309, 4012, 2380), (4220,
    35,
    -2380),
    (-1988, 2716, -3485)), 1, 1, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0083 : BasePool := (.node gPool1p20_pool20_part_0081
    gPool1p20_pool20_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0084 : BasePool := (.node gPool1p20_pool20_part_0080
    gPool1p20_pool20_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0085 : BasePool := (.leaf ⟨((1915, 4420, 520), (-3068,
    901,
    3640), (3224, -1768, 3155)), 1, 1, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0086 : BasePool := (.leaf ⟨((-157, 2924, 3860), (3076,
    3043,
    -2180),
    (-3740, 2380, -1955)), 1, 1, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0087 : BasePool := (.node gPool1p20_pool20_part_0085
    gPool1p20_pool20_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0088 : BasePool := (.leaf ⟨((-163, -1684, -4540), (1316,
    -4387,
    1580), (-4660, -1180, 605)), 1, 1, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0089 : BasePool := (.leaf ⟨((-1477, -2836, -3640),
    (-3436,
    3227,
    -1120), (3080, 2240, -2995)), 1, 1, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0090 : BasePool := (.node gPool1p20_pool20_part_0088
    gPool1p20_pool20_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0091 : BasePool := (.node gPool1p20_pool20_part_0087
    gPool1p20_pool20_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0092 : BasePool := (.node gPool1p20_pool20_part_0084
    gPool1p20_pool20_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0093 : BasePool := (.node gPool1p20_pool20_part_0077
    gPool1p20_pool20_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0094 : BasePool := (.leaf ⟨((4027,
    -2264, -1460), (-1736, -173, -4520), (2060, 4280, -955)), 1, 1, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0095 : BasePool := (.leaf ⟨((-403,
    -2704, -4000), (4496, 1253, -1300), (1760, -3820, 2405)), 1, 1, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0096 : BasePool := (.node gPool1p20_pool20_part_0094
    gPool1p20_pool20_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0097 : BasePool := (.leaf ⟨((3805, -2060, -2180), (668,
    -2851, 3860), (-2924, -3332, -1955)), 1, 1, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0098 : BasePool := (.leaf ⟨((1517, -4144, 2000), (-3056,
    667, 3700), (-3440, -2420, -2405)), 1, 1, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0099 : BasePool := (.node gPool1p20_pool20_part_0097
    gPool1p20_pool20_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0100 : BasePool := (.node gPool1p20_pool20_part_0096
    gPool1p20_pool20_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0101 : BasePool := (.leaf ⟨((-3379, -3472, -40), (-3440,
    3355, -620), (472, -404, -4805)), 1, 1, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0102 : BasePool := (.leaf ⟨((595, -1640, -4520), (-2312,
    -4091, 1180), (-4216, 2012, -1285)), 1, 1, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0103 : BasePool := (.node gPool1p20_pool20_part_0101
    gPool1p20_pool20_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0104 : BasePool := (.leaf ⟨((-3077, 3400, 1564), (1640,
    -595, 4520), (3364, 3400, -773)), 1, 2, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0105 : BasePool := (.leaf ⟨((4261, -2180, -752), (1148,
    635,
    4664), (-2000, -4280, 1075)), 1, 2, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0106 : BasePool := (.node gPool1p20_pool20_part_0104
    gPool1p20_pool20_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0107 : BasePool := (.node gPool1p20_pool20_part_0103
    gPool1p20_pool20_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0108 : BasePool := (.node gPool1p20_pool20_part_0100
    gPool1p20_pool20_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0109 : BasePool := (.leaf ⟨((1309, 2380, 4012), (-4612,
    35,
    1484), (700, -4220, 2275)), 1, 2, 10,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0110 : BasePool := (.leaf ⟨((187, 2380, 4216), (3020,
    -3355,
    1760), (3784, 2560, -1613)), 1, 2, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0111 : BasePool := (.node gPool1p20_pool20_part_0109
    gPool1p20_pool20_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0112 : BasePool := (.leaf ⟨((581, -1720, -4492), (-1192,
    -4435, 1544), (-4660, 920, -955)), 1, 2, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0113 : BasePool := (.leaf ⟨((2893, -2240, -3176), (2720,
    3995, -340), (2776, -1580, 3643)), 1, 2, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0114 : BasePool := (.node gPool1p20_pool20_part_0112
    gPool1p20_pool20_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0115 : BasePool := (.node gPool1p20_pool20_part_0111
    gPool1p20_pool20_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0116 : BasePool := (.leaf ⟨((3043, -1460, -3476), (3740,
    605, 3020), (-476, -4580, 1507)), 1, 2,
    17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0117 : BasePool := (.leaf ⟨((-1445, 3280, -3260), (4624,
    1075, -968), (68, -3400, -3451)), 1, 2, 17,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0118 : BasePool := (.node gPool1p20_pool20_part_0116
    gPool1p20_pool20_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0119 : BasePool := (.leaf ⟨((3485, -2380, -2380), (-1148,
    -4061, 2380), (-3164, -1148, -3485)), 1,
    4, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0120 : BasePool := (.leaf ⟨((1565, -4420, 1220), (-2572,
    221, 4100), (-3796, -1972, -2275)), 1, 4, 2,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0121 : BasePool := (.node gPool1p20_pool20_part_0119
    gPool1p20_pool20_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0122 : BasePool := (.node gPool1p20_pool20_part_0118
    gPool1p20_pool20_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0123 : BasePool := (.node gPool1p20_pool20_part_0115
    gPool1p20_pool20_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0124 : BasePool := (.node gPool1p20_pool20_part_0108
    gPool1p20_pool20_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0125 : BasePool := (.node gPool1p20_pool20_part_0093
    gPool1p20_pool20_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0126 : BasePool := (.node gPool1p20_pool20_part_0062
    gPool1p20_pool20_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0127 : BasePool := (.leaf ⟨((4453, -1904, -140), (1904,
    4403,
    680), (-140, -680, 4795)), 1, 4, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0128 : BasePool := (.leaf ⟨((-1507, 476, 4580), (-3476,
    3043, -1460),
    (-3020, -3740, -605)), 1, 4, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0129 : BasePool := (.node gPool1p20_pool20_part_0127
    gPool1p20_pool20_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0130 : BasePool := (.leaf ⟨((37, 1984, 4420), (3584,
    2963,
    -1360),
    (-3260, 3280, -1445)), 1, 4, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0131 : BasePool := (.leaf ⟨((-739, -3748, -2980), (620,
    2915, -3820), (4748,
    -964, 35)), 1, 4, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0132 : BasePool := (.node gPool1p20_pool20_part_0130
    gPool1p20_pool20_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0133 : BasePool := (.node gPool1p20_pool20_part_0129
    gPool1p20_pool20_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0134 : BasePool := (.leaf ⟨((-3077, 3736, 220), (-136,
    173,
    -4840),
    (-3740, -3080, -5)), 1, 4, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0135 : BasePool := (.leaf ⟨((605, -2788, -3916), (4660,
    1309, -212), (1180,
    -3740, 2845)), 1, 6, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0136 : BasePool := (.node gPool1p20_pool20_part_0134
    gPool1p20_pool20_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0137 : BasePool := (.leaf ⟨((205, -4760, 880), (4840,
    187,
    -116), (80, 884,
    4763)), 1, 6, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0138 : BasePool := (.leaf ⟨((-35, 2716, 4012), (-2380,
    3485,
    -2380), (-4220, -1988, 1309)),
    1, 6, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0139 : BasePool := (.node gPool1p20_pool20_part_0137
    gPool1p20_pool20_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0140 : BasePool := (.node gPool1p20_pool20_part_0136
    gPool1p20_pool20_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0141 : BasePool := (.node gPool1p20_pool20_part_0133
    gPool1p20_pool20_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0142 : BasePool := (.leaf ⟨((-4435, 1928, 296), (1880,
    4421,
    -628), (-520,
    -460, -4795)), 1, 6, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0143 : BasePool := (.leaf ⟨((-2275, 3092, -2956), (-4100,
    -2531, 508), (-1220, 2740,
    3805)), 1, 6, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0144 : BasePool := (.node gPool1p20_pool20_part_0142
    gPool1p20_pool20_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0145 : BasePool := (.leaf ⟨((1285, -3656, 2908), (920,
    3155,
    3560), (-4580, -392,
    1531)), 1, 6, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0146 : BasePool := (.leaf ⟨((635, -4156, 2408), (-2180,
    1915, 3880), (-4280, -1592,
    -1619)), 1, 6, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0147 : BasePool := (.node gPool1p20_pool20_part_0145
    gPool1p20_pool20_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0148 : BasePool := (.node gPool1p20_pool20_part_0144
    gPool1p20_pool20_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0149 : BasePool := (.leaf ⟨((2845, 3700, 1300), (-2180,
    157,
    4324),
    (3260, -3124, 1757)), 1, 6, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0150 : BasePool := (.leaf ⟨((-3355, 1760, 3020), (2560,
    -1613, 3784), (2380,
    4216, 187)), 1, 6, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0151 : BasePool := (.node gPool1p20_pool20_part_0149
    gPool1p20_pool20_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0152 : BasePool := (.leaf ⟨((-3013, 2516, -2840), (-1684,
    2363, 3880), (3400,
    3400, -595)), 2, 1, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0153 : BasePool := (.leaf ⟨((-2363, 4216, -340), (1816,
    1363, 4280), (3820, 1960,
    -2245)), 2, 1, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0154 : BasePool := (.node gPool1p20_pool20_part_0152
    gPool1p20_pool20_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0155 : BasePool := (.node gPool1p20_pool20_part_0151
    gPool1p20_pool20_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0156 : BasePool := (.node gPool1p20_pool20_part_0148
    gPool1p20_pool20_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0157 : BasePool := (.node gPool1p20_pool20_part_0141
    gPool1p20_pool20_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0158 : BasePool := (.leaf ⟨((2611, 4048, -520), (-1360,
    1445, 4420), (3848, -2236, 1915)), 2, 1, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0159 : BasePool := (.leaf ⟨((1445, 4160, 2020), (4352,
    -1939,
    880), (1564, 1552, -4315)), 2, 1, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0160 : BasePool := (.node gPool1p20_pool20_part_0158
    gPool1p20_pool20_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0161 : BasePool := (.leaf ⟨((901, -4232, 2180), (-3400,
    -2125,
    -2720), (3332, -1024, -3365)), 2, 1, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0162 : BasePool := (.leaf ⟨((4709, -340, -1088), (-812,
    2245,
    -4216), (800, 4280, 2125)), 2, 2, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0163 : BasePool := (.node gPool1p20_pool20_part_0161
    gPool1p20_pool20_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0164 : BasePool := (.node gPool1p20_pool20_part_0160
    gPool1p20_pool20_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0165 : BasePool := (.leaf ⟨((35, 4220, 2380), (1484,
    -2275, 4012), (4612, 700, -1309)), 2, 2, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0166 : BasePool := (.leaf ⟨((4421, -1780, -872), (1972,
    4165,
    1496), (200, -1720, 4525)), 2, 2, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0167 : BasePool := (.node gPool1p20_pool20_part_0165
    gPool1p20_pool20_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0168 : BasePool := (.leaf ⟨((-1507, 3020, -3476), (4580,
    605,
    -1460), (-476, -3740, -3043)), 2, 2, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0169 : BasePool := (.leaf ⟨((-109, -2560, -4112), (1088,
    3995,
    -2516), (4720, -980, 485)), 2, 2, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0170 : BasePool := (.node gPool1p20_pool20_part_0168
    gPool1p20_pool20_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0171 : BasePool := (.node gPool1p20_pool20_part_0167
    gPool1p20_pool20_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0172 : BasePool := (.node gPool1p20_pool20_part_0164
    gPool1p20_pool20_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0173 : BasePool := (.leaf ⟨((-3077, -3740,
    -136), (-2980, 2555, -2840), (2264, -1720, -3923)), 2, 2, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0174 : BasePool := (.leaf ⟨((1307, 620, 4624),
    (3220, 3355, -1360), (-3376, 3440, 493)), 2, 3, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0175 : BasePool := (.node gPool1p20_pool20_part_0173
    gPool1p20_pool20_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0176 : BasePool := (.leaf ⟨((173, -4840, 136),
    (3080, 5, -3740), (3736, 220, 3077)), 2, 3, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0177 : BasePool := (.leaf ⟨((-763, 4580, 1384), (-3740,
    -1445, 2720), (2984, -640, 3763)), 2, 3, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0178 : BasePool := (.node gPool1p20_pool20_part_0176
    gPool1p20_pool20_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0179 : BasePool := (.node gPool1p20_pool20_part_0175
    gPool1p20_pool20_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0180 : BasePool := (.leaf ⟨((581, -4660, 1192),
    (4492, 955, 1544), (-1720, 920, 4435)), 2, 3, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0181 : BasePool := (.leaf ⟨((2341, 4000, 1412), (1088,
    -2125, 4216), (4100, -1720, -1925)), 2, 3, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0182 : BasePool := (.node gPool1p20_pool20_part_0180
    gPool1p20_pool20_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0183 : BasePool := (.leaf ⟨((4421, -460, -1928),
    (628, 4795, 296), (1880, -520, 4435)), 2, 3, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0184 : BasePool := (.leaf ⟨((-3035, -2720, -2620), (992,
    2669, -3920), (3644, -2992, -1115)), 2, 4, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0185 : BasePool := (.node gPool1p20_pool20_part_0183
    gPool1p20_pool20_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0186 : BasePool := (.node gPool1p20_pool20_part_0182
    gPool1p20_pool20_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0187 : BasePool := (.node gPool1p20_pool20_part_0179
    gPool1p20_pool20_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0188 : BasePool := (.node gPool1p20_pool20_part_0172
    gPool1p20_pool20_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0189 : BasePool := (.node gPool1p20_pool20_part_0157
    gPool1p20_pool20_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0190 : BasePool := (.leaf ⟨((2483, 56, -4160), (-1144,
    4667,
    -620), (4000, 1300, 2405)), 2, 4, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0191 : BasePool := (.leaf ⟨((-4435, 1880, 520), (1928,
    4421,
    460), (-296, 628, -4795)), 2, 4, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0192 : BasePool := (.node gPool1p20_pool20_part_0190
    gPool1p20_pool20_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0193 : BasePool := (.leaf ⟨((2509, -4112, -520), (3440,
    2405, -2420), (2312, 884, 4165)), 2, 4, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0194 : BasePool := (.leaf ⟨((1285,
    -2012, -4216), (-1180, 4091, -2312), (4520, 1640, 595)), 2, 5, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0195 : BasePool := (.node gPool1p20_pool20_part_0193
    gPool1p20_pool20_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0196 : BasePool := (.node gPool1p20_pool20_part_0192
    gPool1p20_pool20_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0197 : BasePool := (.leaf ⟨((3155, -1768, -3224), (-3640,
    -901, -3068), (520, 4420, -1915)), 2, 5, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0198 : BasePool := (.leaf ⟨((205,
    -4760, -880), (4840, 187, 116), (-80, -884, 4763)), 2, 5, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0199 : BasePool := (.node gPool1p20_pool20_part_0197
    gPool1p20_pool20_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0200 : BasePool := (.leaf ⟨((2245,
    4204, 872), (-3820, 2405, -1760), (-1960, 128, 4429)), 2, 5, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0201 : BasePool := (.leaf ⟨((1885, 3148,
    3164), (2020, 2461, -3652), (-3980, 2740, -355)), 2, 5, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0202 : BasePool := (.node gPool1p20_pool20_part_0200
    gPool1p20_pool20_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0203 : BasePool := (.node gPool1p20_pool20_part_0199
    gPool1p20_pool20_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0204 : BasePool := (.node gPool1p20_pool20_part_0196
    gPool1p20_pool20_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0205 : BasePool := (.leaf ⟨((-1445, 4048, -2236), (1360,
    2611, 3848), (4420, 520, -1915)), 2, 5, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0206 : BasePool := (.leaf ⟨((-1955, 2380, 3740), (-4420,
    -733, -1844), (-340, -4156, 2467)), 2, 5, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0207 : BasePool := (.node gPool1p20_pool20_part_0205
    gPool1p20_pool20_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0208 : BasePool := (.leaf ⟨((605, -3916, 2788), (-1180,
    -2845, -3740), (4660, -212, -1309)), 2, 6, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0209 : BasePool := (.leaf ⟨((-1445, 4624, 68), (3280,
    1075,
    -3400), (-3260, -968, -3451)), 2, 6, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0210 : BasePool := (.node gPool1p20_pool20_part_0208
    gPool1p20_pool20_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0211 : BasePool := (.node gPool1p20_pool20_part_0207
    gPool1p20_pool20_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0212 : BasePool := (.leaf ⟨((3565, -1904, 2672), (80,
    3995,
    2740), (-3280, -1972, 2971)), 2, 6, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0213 : BasePool := (.leaf ⟨((2245, 4216, 812), (-4280,
    2125,
    800), (340, -1088, 4709)), 2, 6, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0214 : BasePool := (.node gPool1p20_pool20_part_0212
    gPool1p20_pool20_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0215 : BasePool := (.leaf ⟨((-2555, 484, 4088), (-3620,
    -2555, -1960), (1960, -4088, 1709)), 2, 6, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0216 : BasePool := (.leaf ⟨((-605, 4540, 1580), (-4660,
    -163, -1316), (-1180, -1684, 4387)), 2, 6, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0217 : BasePool := (.node gPool1p20_pool20_part_0215
    gPool1p20_pool20_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0218 : BasePool := (.node gPool1p20_pool20_part_0214
    gPool1p20_pool20_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0219 : BasePool := (.node gPool1p20_pool20_part_0211
    gPool1p20_pool20_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0220 : BasePool := (.node gPool1p20_pool20_part_0204
    gPool1p20_pool20_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0221 : BasePool := (.leaf ⟨((-35, 964, 4748), (3820,
    -2915,
    620), (2980, 3748, -739)), 2, 6,
    7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0222 : BasePool := (.leaf ⟨((-595, 1400, 4600), (-4760,
    -827, -364), (680, -4564, 1477)), 2, 6, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0223 : BasePool := (.node gPool1p20_pool20_part_0221
    gPool1p20_pool20_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0224 : BasePool := (.leaf ⟨((-1939, -4352, -880), (-4160,
    1445, 2020), (-1552, 1564, -4315)), 3, 1, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0225 : BasePool := (.leaf ⟨((-845, 1640, 4480), (3112,
    -3259, 1780), (3616, 3188, -485)), 3, 1, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0226 : BasePool := (.node gPool1p20_pool20_part_0224
    gPool1p20_pool20_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0227 : BasePool := (.node gPool1p20_pool20_part_0223
    gPool1p20_pool20_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0228 : BasePool := (.leaf ⟨((-1285, -4580, 920), (-2908,
    1531, 3560), (-3656, 392, -3155)), 3, 1, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0229 : BasePool := (.leaf ⟨((613, 4784, 460), (4784,
    -563,
    -520), (-460, 520, -4795)), 3, 1, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0230 : BasePool := (.node gPool1p20_pool20_part_0228
    gPool1p20_pool20_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0231 : BasePool := (.leaf ⟨((-2629, 2728, 3020), (3880,
    2765, 880), (-1228, 2896, -3685)), 3, 1, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0232 : BasePool := (.leaf ⟨((-4165, 1780, -1720), (1972,
    4421, -200), (1496, -872, -4525)), 3, 1, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0233 : BasePool := (.node gPool1p20_pool20_part_0231
    gPool1p20_pool20_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0234 : BasePool := (.node gPool1p20_pool20_part_0230
    gPool1p20_pool20_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0235 : BasePool := (.node gPool1p20_pool20_part_0227
    gPool1p20_pool20_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0236 : BasePool := (.leaf ⟨((-1715, 680, 4480), (2456,
    4165,
    308), (-3808, 2380, -1819)), 3, 2, 2,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0237 : BasePool := (.leaf ⟨((1307, -620, -4624), (-3220,
    3355, -1360), (3376, 3440, 493)), 3, 2, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0238 : BasePool := (.node gPool1p20_pool20_part_0236
    gPool1p20_pool20_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0239 : BasePool := (.leaf ⟨((205, -880, -4760), (4624,
    1445,
    -68), (1432, -4540, 901)), 3, 2, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0240 : BasePool := (.leaf ⟨((-2461, 2740, -3148), (-3652,
    355, 3164), (2020, 3980, 1885)), 3, 2, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0241 : BasePool := (.node gPool1p20_pool20_part_0239
    gPool1p20_pool20_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0242 : BasePool := (.node gPool1p20_pool20_part_0238
    gPool1p20_pool20_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0243 : BasePool := (.leaf ⟨((3101, 3220, 1868), (3332,
    -3485, 476), (1660, 980, -4445)), 3, 2, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0244 : BasePool := (.leaf ⟨((-2555, 3620, 1960), (-484,
    -2555, 4088), (4088, 1960, 1709)), 3, 2, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0245 : BasePool := (.node gPool1p20_pool20_part_0243
    gPool1p20_pool20_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0246 : BasePool := (.leaf ⟨((2363, 340, -4216), (-3820,
    2245, -1960), (1816, 4280, 1363)), 3, 2, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0247 : BasePool := (.leaf ⟨((1445, 3280, 3260), (-4624,
    1075, 968), (-68, -3400, 3451)), 3, 2, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0248 : BasePool := (.node gPool1p20_pool20_part_0246
    gPool1p20_pool20_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0249 : BasePool := (.node gPool1p20_pool20_part_0245
    gPool1p20_pool20_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0250 : BasePool := (.node gPool1p20_pool20_part_0242
    gPool1p20_pool20_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0251 : BasePool := (.node gPool1p20_pool20_part_0235
    gPool1p20_pool20_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0252 : BasePool := (.node gPool1p20_pool20_part_0220
    gPool1p20_pool20_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0253 : BasePool := (.node gPool1p20_pool20_part_0189
    gPool1p20_pool20_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0254 : BasePool := (.node gPool1p20_pool20_part_0126
    gPool1p20_pool20_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0255 : BasePool := (.leaf ⟨((2885, -3080, -2380), (56,
    2995,
    -3808),
    (3892, 2240, 1819)), 3, 3, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0256 : BasePool := (.leaf ⟨((-1123, 1780, 4364), (-4420,
    -1955, -340), (1636,
    -4060, 2077)), 3, 3, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0257 : BasePool := (.node gPool1p20_pool20_part_0255
    gPool1p20_pool20_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0258 : BasePool := (.leaf ⟨((1133, -2240, -4144), (-4480,
    805, -1660), (1456,
    4220, -1883)), 3, 3, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0259 : BasePool := (.leaf ⟨((4445, -980, -1660), (-476,
    3485, -3332), (1868, 3220,
    3101)), 3, 3, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0260 : BasePool := (.node gPool1p20_pool20_part_0258
    gPool1p20_pool20_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0261 : BasePool := (.node gPool1p20_pool20_part_0257
    gPool1p20_pool20_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0262 : BasePool := (.leaf ⟨((3589, -2020, -2552), (-1052,
    -4315, 1936),
    (-3080, -880, -3635)), 3, 3, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0263 : BasePool := (.leaf ⟨((205, 3920, -2840), (-4336,
    -1115, -1852),
    (-2152, 2620, 3461)), 3, 3, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0264 : BasePool := (.node gPool1p20_pool20_part_0262
    gPool1p20_pool20_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0265 : BasePool := (.leaf ⟨((2011, -2980, -3248), (-3748,
    -3035,
    464), (-2320, 2320, -3565)), 3, 3, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0266 : BasePool := (.leaf ⟨((3043, -2380, -2924), (1340,
    4195, -2020),
    (3524, 460, 3293)), 3, 3, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0267 : BasePool := (.node gPool1p20_pool20_part_0265
    gPool1p20_pool20_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0268 : BasePool := (.node gPool1p20_pool20_part_0264
    gPool1p20_pool20_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0269 : BasePool := (.node gPool1p20_pool20_part_0261
    gPool1p20_pool20_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0270 : BasePool := (.leaf ⟨((563, 4216, -2320), (4616,
    187, 1460), (1360, -2380, -3995)), 3, 4, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0271 : BasePool := (.leaf ⟨((-539, 4352, -2060), (-800,
    -2125,
    -4280), (-4748, -136, 955)), 3, 4, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0272 : BasePool := (.node gPool1p20_pool20_part_0270
    gPool1p20_pool20_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0273 : BasePool := (.leaf ⟨((-227, -1564, -4580), (436,
    -4573,
    1540), (-4820, -340, 355)), 3, 4, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0274 : BasePool := (.leaf ⟨((805, -3424, -3332), (4480,
    1715, -680),
    (1660, -2968, 3451)), 3, 5, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0275 : BasePool := (.node gPool1p20_pool20_part_0273
    gPool1p20_pool20_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0276 : BasePool := (.node gPool1p20_pool20_part_0272
    gPool1p20_pool20_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0277 : BasePool := (.leaf ⟨((805, 740, 4720), (4580,
    1243,
    -976), (-1360, 4624, -493)), 3, 5, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0278 : BasePool := (.leaf ⟨((-845, -4000, -2600), (320,
    2587, -4084),
    (4760, -884, -187)), 3, 5, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0279 : BasePool := (.node gPool1p20_pool20_part_0277
    gPool1p20_pool20_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0280 : BasePool := (.leaf ⟨((1715, -3992, 2144), (4520,
    1669, -508),
    (-320, 2180, 4315)), 3, 5, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0281 : BasePool := (.leaf ⟨((2125, 1928, 3904), (3400,
    1979,
    -2828), (-2720,
    3980, -485)), 3, 5, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0282 : BasePool := (.node gPool1p20_pool20_part_0280
    gPool1p20_pool20_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0283 : BasePool := (.node gPool1p20_pool20_part_0279
    gPool1p20_pool20_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0284 : BasePool := (.node gPool1p20_pool20_part_0276
    gPool1p20_pool20_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0285 : BasePool := (.node gPool1p20_pool20_part_0269
    gPool1p20_pool20_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0286 : BasePool := (.leaf ⟨((485, -4112, 2516),
    (-4720, 109, 1088), (-980, -2560, -3995)), 3, 6, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0287 : BasePool := (.leaf ⟨((605, 3916, -2788), (1180,
    -2845, -3740), (-4660, -212, -1309)), 3, 6, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0288 : BasePool := (.node gPool1p20_pool20_part_0286
    gPool1p20_pool20_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0289 : BasePool := (.leaf ⟨((-2275, 3436, -2548),
    (4220, 2275, -700), (700, -2548, -4061)), 3, 6, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0290 : BasePool := (.leaf ⟨((-2845, 3916, 212), (-1180,
    -605, -4660), (-3740, -2788, 1309)), 3, 6, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0291 : BasePool := (.node gPool1p20_pool20_part_0289
    gPool1p20_pool20_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0292 : BasePool := (.node gPool1p20_pool20_part_0288
    gPool1p20_pool20_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0293 : BasePool := (.leaf ⟨((-955, -3176,
    -3532), (4520, -1715, 320), (-1460, -3232, 3301)), 3, 6, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0294 : BasePool := (.leaf ⟨((-2125, 136, 4352),
    (-1720, -4475, -700), (4000, -1852, 2011)), 3, 6, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0295 : BasePool := (.node gPool1p20_pool20_part_0293
    gPool1p20_pool20_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0296 : BasePool := (.leaf ⟨((-3995, 1460,
    2320), (-2380, 187, -4216), (-1360, -4616, 563)), 3, 6, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0297 : BasePool := (.leaf ⟨((3485, -1988,
    -2716), (-2380, 1309, -4012), (2380, 4220, -35)), 3, 6, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0298 : BasePool := (.node gPool1p20_pool20_part_0296
    gPool1p20_pool20_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0299 : BasePool := (.node gPool1p20_pool20_part_0295
    gPool1p20_pool20_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0300 : BasePool := (.node gPool1p20_pool20_part_0292
    gPool1p20_pool20_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0301 : BasePool := (.leaf ⟨((-3491, 812, 3260), (-1060,
    4195, -2180), (-3188, -2284, -2845)), 4, 1, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0302 : BasePool := (.leaf ⟨((-2021, 2672, 3500), (4400,
    1075, 1720), (172, 3896, -2875)), 4, 1, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0303 : BasePool := (.node gPool1p20_pool20_part_0301
    gPool1p20_pool20_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0304 : BasePool := (.leaf ⟨((5, 4840, 220), (2728, 179,
    -4000), (-4004, 128, -2725)), 4, 1, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0305 : BasePool := (.leaf ⟨((-3301,
    3532, -320), (1460, 955, -4520), (-3232, -3176, -1715)), 4, 1, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0306 : BasePool := (.node gPool1p20_pool20_part_0304
    gPool1p20_pool20_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0307 : BasePool := (.node gPool1p20_pool20_part_0303
    gPool1p20_pool20_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0308 : BasePool := (.leaf ⟨((-1741, 1360, 4312), (-4112,
    1445, -2116), (-1880, -4420, 635)), 4, 2, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0309 : BasePool := (.leaf ⟨((2509, 3440, 2312), (-4112,
    2405, 884), (-520, -2420, 4165)), 4, 2, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0310 : BasePool := (.node gPool1p20_pool20_part_0308
    gPool1p20_pool20_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0311 : BasePool := (.leaf ⟨((-1715, -4480, 680), (3424,
    -805, 3332), (-2968, 1660, 3451)), 4, 2, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0312 : BasePool := (.leaf ⟨((3077,
    -3740, 136), (220, 5, -4840), (3736, 3080, 173)), 4, 2, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0313 : BasePool := (.node gPool1p20_pool20_part_0311
    gPool1p20_pool20_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0314 : BasePool := (.node gPool1p20_pool20_part_0310
    gPool1p20_pool20_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0315 : BasePool := (.node gPool1p20_pool20_part_0307
    gPool1p20_pool20_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0316 : BasePool := (.node gPool1p20_pool20_part_0300
    gPool1p20_pool20_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0317 : BasePool := (.node gPool1p20_pool20_part_0285
    gPool1p20_pool20_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0318 : BasePool := (.leaf ⟨((1445, 4420, 1360), (-2236,
    1915, -3848), (-4048, 520, 2611)), 4, 2, 5,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0319 : BasePool := (.leaf ⟨((-2747, 2840, 2804), (-3560,
    -205, -3280), (-1804, -3920, 2203)), 4, 2, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0320 : BasePool := (.node gPool1p20_pool20_part_0318
    gPool1p20_pool20_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0321 : BasePool := (.leaf ⟨((1477, -4600, -364), (-680,
    -595, 4760), (-4564, -1400, -827)), 4, 2, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0322 : BasePool := (.leaf ⟨((-3869, 2900, 308), (-2908,
    -3875, -44), (220, -220, 4835)), 4, 2, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0323 : BasePool := (.node gPool1p20_pool20_part_0321
    gPool1p20_pool20_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0324 : BasePool := (.node gPool1p20_pool20_part_0320
    gPool1p20_pool20_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0325 : BasePool := (.leaf ⟨((4525, -1720, 200), (1256,
    2875,
    -3692), (1192, 3500, 3131)), 4, 2, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0326 : BasePool := (.leaf ⟨((4091, -1640, -2012), (2312,
    595, 4216), (-1180, -4520, 1285)), 4, 2, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0327 : BasePool := (.node gPool1p20_pool20_part_0325
    gPool1p20_pool20_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0328 : BasePool := (.leaf ⟨((-3877, 1540, 2464), (-1540,
    2395, -3920), (-2464, -3920, -1427)), 4, 2, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0329 : BasePool := (.leaf ⟨((-1741, -4520, 112), (3112,
    -1285, -3484), (3280, -1180, 3365)), 4, 2, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0330 : BasePool := (.node gPool1p20_pool20_part_0328
    gPool1p20_pool20_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0331 : BasePool := (.node gPool1p20_pool20_part_0327
    gPool1p20_pool20_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0332 : BasePool := (.node gPool1p20_pool20_part_0324
    gPool1p20_pool20_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0333 : BasePool := (.leaf ⟨((-2971, 2740, -2672), (1972,
    3995, 1904), (3280, 80, -3565)), 4,
    3, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0334 : BasePool := (.leaf ⟨((4165, -2380, 680), (1036,
    2885,
    3752), (-2248, -3080, 2989)), 4, 3, 8,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0335 : BasePool := (.node gPool1p20_pool20_part_0333
    gPool1p20_pool20_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0336 : BasePool := (.leaf ⟨((187, -2380, -4216), (-3020,
    -3355, 1760), (-3784, 2560, -1613)), 4, 3,
    13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0337 : BasePool := (.leaf ⟨((2611, -520, -4048), (-3848,
    -1915, -2236), (-1360, 4420, -1445)), 4, 3, 13,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0338 : BasePool := (.node gPool1p20_pool20_part_0336
    gPool1p20_pool20_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0339 : BasePool := (.node gPool1p20_pool20_part_0335
    gPool1p20_pool20_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0340 : BasePool := (.leaf ⟨((-4165, 1780, 1720), (-884,
    2075, -4288), (-2312, -4000,
    -1459)), 4, 3, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0341 : BasePool := (.leaf ⟨((4589, -752, 1360), (1360,
    3995,
    -2380), (-752, 2636, 3995)),
    4, 4, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0342 : BasePool := (.node gPool1p20_pool20_part_0340
    gPool1p20_pool20_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0343 : BasePool := (.leaf ⟨((2333, -3644, -2180), (-4244,
    -2083, -1060), (-140, 2420,
    -4195)), 4, 4, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0344 : BasePool := (.leaf ⟨((-2075, 2900, -3280), (-2132,
    2501, 3560), (3824, 2968, 205)),
    4, 4, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0345 : BasePool := (.node gPool1p20_pool20_part_0343
    gPool1p20_pool20_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0346 : BasePool := (.node gPool1p20_pool20_part_0342
    gPool1p20_pool20_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0347 : BasePool := (.node gPool1p20_pool20_part_0339
    gPool1p20_pool20_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0348 : BasePool := (.node gPool1p20_pool20_part_0332
    gPool1p20_pool20_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0349 : BasePool := (.leaf ⟨((595, 1640, 4520), (2312,
    -4091,
    1180), (4216, 2012, -1285)), 4, 4, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0350 : BasePool := (.leaf ⟨((1075, -4624, 968), (-3280,
    -1445, -3260),
    (3400, 68, -3451)), 4, 5, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0351 : BasePool := (.node gPool1p20_pool20_part_0349
    gPool1p20_pool20_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0352 : BasePool := (.leaf ⟨((3245, -3560, 520), (520,
    1157,
    4676),
    (-3560, -3076, 1157)), 4, 5, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0353 : BasePool := (.leaf ⟨((1445, 4420, 1360), (-4540,
    1627, -464), (-880,
    -1136, 4627)), 4, 5, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0354 : BasePool := (.node gPool1p20_pool20_part_0352
    gPool1p20_pool20_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0355 : BasePool := (.node gPool1p20_pool20_part_0351
    gPool1p20_pool20_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0356 : BasePool := (.leaf ⟨((955, -4492, 1544), (4660,
    581,
    -1192),
    (920, 1720, 4435)), 4, 5, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0357 : BasePool := (.leaf ⟨((4475, -1796, 472), (1220,
    1915,
    -4280), (1400,
    4072, 2221)), 4, 5, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0358 : BasePool := (.node gPool1p20_pool20_part_0356
    gPool1p20_pool20_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0359 : BasePool := (.leaf ⟨((-1445, 4352, -1564), (-640,
    -1811, -4448),
    (-4580, -1120, 1115)), 4, 5, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0360 : BasePool := (.leaf ⟨((-605, -4660, -1180), (4540,
    -163, -1684),
    (1580, -1316, 4387)), 4, 5, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0361 : BasePool := (.node gPool1p20_pool20_part_0359
    gPool1p20_pool20_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0362 : BasePool := (.node gPool1p20_pool20_part_0358
    gPool1p20_pool20_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0363 : BasePool := (.node gPool1p20_pool20_part_0355
    gPool1p20_pool20_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0364 : BasePool := (.leaf ⟨((925, -4732, 476),
    (3500, 349, -3332), (3220, 980, 3485)), 4, 6, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0365 : BasePool := (.leaf ⟨((-2395, -2576, -3332), (3920,
    -2765, -680), (-1540, -3032, 3451)), 4, 6, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0366 : BasePool := (.node gPool1p20_pool20_part_0364
    gPool1p20_pool20_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0367 : BasePool := (.leaf ⟨((-1955, 3332, 2924),
    (-3860, -2851, 668), (2180, -2060, 3805)), 4, 6, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0368 : BasePool := (.leaf ⟨((3245, 520, -3560), (3560,
    -1157, 3076), (-520, -4676, -1157)), 4, 6, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0369 : BasePool := (.node gPool1p20_pool20_part_0367
    gPool1p20_pool20_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0370 : BasePool := (.node gPool1p20_pool20_part_0366
    gPool1p20_pool20_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0371 : BasePool := (.leaf ⟨((4165, -1972,
    1496), (1780, 4421, 872), (-1720, -200, 4525)), 4, 6, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0372 : BasePool := (.leaf ⟨((-485, -3616, 3188),
    (-4480, -845, -1640), (1780, -3112, -3259)), 4, 6, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0373 : BasePool := (.node gPool1p20_pool20_part_0371
    gPool1p20_pool20_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0374 : BasePool := (.leaf ⟨((1071, -4590,
    1122), (3978, 255, -2754), (2550, 1530, 3825)), 0, 3, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0375 : BasePool := (.leaf ⟨((4335, -306, 2142),
    (-1530, -3825, 2550), (1530, -2958, -3519)), 0, 5, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0376 : BasePool := (.node gPool1p20_pool20_part_0374
    gPool1p20_pool20_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0377 : BasePool := (.node gPool1p20_pool20_part_0373
    gPool1p20_pool20_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0378 : BasePool := (.node gPool1p20_pool20_part_0370
    gPool1p20_pool20_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0379 : BasePool := (.node gPool1p20_pool20_part_0363
    gPool1p20_pool20_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0380 : BasePool := (.node gPool1p20_pool20_part_0348
    gPool1p20_pool20_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0381 : BasePool := (.node gPool1p20_pool20_part_0317
    gPool1p20_pool20_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0382 : BasePool := (.leaf ⟨((493, 4624, -1360), (1360,
    -1445, -4420), (-4624, 68, -1445)), 2, 1, 0,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0383 : BasePool := (.leaf ⟨((595, -3400, -3400), (-680,
    -3451, 3332), (-4760, 68, -901)), 4, 5, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0384 : BasePool := (.node gPool1p20_pool20_part_0382
    gPool1p20_pool20_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0385 : BasePool := (.leaf ⟨((-1915, -4280, -1220),
    (-3880,
    955, 2740), (-2180, 2060, -3805)), 4, 0, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0386 : BasePool := (.leaf ⟨((-3155, 1880, -3160), (920,
    4435, 1720), (3560, 520, -3245)), 4, 0, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0387 : BasePool := (.node gPool1p20_pool20_part_0385
    gPool1p20_pool20_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0388 : BasePool := (.node gPool1p20_pool20_part_0384
    gPool1p20_pool20_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0389 : BasePool := (.leaf ⟨((849, 4518, -1530), (-18,
    -1551,
    -4590), (-4770, 810, -255)), 0, 4, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0390 : BasePool := (.leaf ⟨((-1377, 4386, -1530), (-2790,
    495, 3930), (3714, 1998, 2385)), 0, 4, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0391 : BasePool := (.node gPool1p20_pool20_part_0389
    gPool1p20_pool20_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0392 : BasePool := (.leaf ⟨((-3451, 3332, -680), (-68,
    901,
    4760), (3400, 3400, -595)), 2, 1, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0393 : BasePool := (.leaf ⟨((-2245, 2840, 3220), (-1960,
    2555, -3620), (-3820, -2980, -35)), 2, 0, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0394 : BasePool := (.node gPool1p20_pool20_part_0392
    gPool1p20_pool20_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0395 : BasePool := (.node gPool1p20_pool20_part_0391
    gPool1p20_pool20_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0396 : BasePool := (.node gPool1p20_pool20_part_0388
    gPool1p20_pool20_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0397 : BasePool := (.leaf ⟨((-1377, 1530, -4386), (-4386,
    -1935, 702), (-1530, 4170, 1935)), 0, 2,
    17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0398 : BasePool := (.leaf ⟨((3231, -2070, -2958), (3390,
    3105, 1530), (1242, -3090, 3519)), 0, 3, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0399 : BasePool := (.node gPool1p20_pool20_part_0397
    gPool1p20_pool20_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0400 : BasePool := (.leaf ⟨((3519, -1530, 2958), (690,
    4545,
    1530), (-3258, -690, 3519)), 0, 3, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0401 : BasePool := (.leaf ⟨((927, 3714, -2970), (810,
    -3105,
    -3630), (-4686, 198, -1215)), 0, 4, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0402 : BasePool := (.node gPool1p20_pool20_part_0400
    gPool1p20_pool20_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0403 : BasePool := (.node gPool1p20_pool20_part_0399
    gPool1p20_pool20_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0404 : BasePool := (.leaf ⟨((4545, 810, -1470), (1470,
    -3969, 2358), (-810, -2658, -3969)), 0, 5,
    13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0405 : BasePool := (.leaf ⟨((-2175, 1206, -4158), (3150,
    3633, -594), (2970, -2970, -2415)), 0, 6, 14,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0406 : BasePool := (.node gPool1p20_pool20_part_0404
    gPool1p20_pool20_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0407 : BasePool := (.leaf ⟨((417, -1494, -4590), (450,
    -4575, 1530), (-4806, -558, -255)), 0, 1, 4,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0408 : BasePool := (.leaf ⟨((4545, -1638, 366), (1470,
    3375,
    -3150), (810, 3066, 3663)), 0, 5, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0409 : BasePool := (.node gPool1p20_pool20_part_0407
    gPool1p20_pool20_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0410 : BasePool := (.node gPool1p20_pool20_part_0406
    gPool1p20_pool20_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0411 : BasePool := (.node gPool1p20_pool20_part_0403
    gPool1p20_pool20_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0412 : BasePool := (.node gPool1p20_pool20_part_0396
    gPool1p20_pool20_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0413 : BasePool := (.leaf ⟨((-3825, -2286, 1902), (-2550,
    927, -4014), (1530, -4170,
    -1935)), 0, 5, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0414 : BasePool := (.leaf ⟨((-2395, 3920, 1540), (-2576,
    -2765, 3032), (3332, 680, 3451)),
    2, 2, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0415 : BasePool := (.node gPool1p20_pool20_part_0413
    gPool1p20_pool20_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0416 : BasePool := (.leaf ⟨((-901, -520, 4732), (-1768,
    -4435, -824), (4420, -1880, 635)),
    2, 2, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0417 : BasePool := (.leaf ⟨((4645, 220, -1360), (-1244,
    2725, -3808), (592, 4000, 2669)), 2, 3, 4,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0418 : BasePool := (.node gPool1p20_pool20_part_0416
    gPool1p20_pool20_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0419 : BasePool := (.node gPool1p20_pool20_part_0415
    gPool1p20_pool20_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0420 : BasePool := (.leaf ⟨((4445, 740, 1780), (-212,
    -4259,
    2300), (1916, -2188, -3875)),
    2, 4, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0421 : BasePool := (.leaf ⟨((3685, 1228, -2896), (-3020,
    2629, -2728), (880, 3880, 2765)), 2, 5,
    13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0422 : BasePool := (.node gPool1p20_pool20_part_0420
    gPool1p20_pool20_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0423 : BasePool := (.leaf ⟨((845, 320, -4760), (-4000,
    -2587, -884), (-2600, 4084, -187)), 2, 6,
    4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0424 : BasePool := (.leaf ⟨((-493, -3440, -3376), (1360,
    -3355, 3220), (-4624, -620, 1307)), 3, 3, 17,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0425 : BasePool := (.node gPool1p20_pool20_part_0423
    gPool1p20_pool20_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0426 : BasePool := (.node gPool1p20_pool20_part_0422
    gPool1p20_pool20_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0427 : BasePool := (.node gPool1p20_pool20_part_0419
    gPool1p20_pool20_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0428 : BasePool := (.leaf ⟨((3013, -1684, 3400), (-2516,
    2363, 3400), (-2840, -3880,
    595)), 3, 4, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0429 : BasePool := (.leaf ⟨((3485, -980, -3220), (3332,
    349,
    3500), (-476, -4732, 925)), 3,
    4, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0430 : BasePool := (.node gPool1p20_pool20_part_0428
    gPool1p20_pool20_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0431 : BasePool := (.leaf ⟨((-805, -3836, -2848), (4220,
    -1925, 1400), (-2240, -2248, 3661)),
    3, 5, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0432 : BasePool := (.leaf ⟨((2555, -3620, -1960), (4060,
    2597, 496), (680, -1904, 4403)), 3, 5,
    16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0433 : BasePool := (.node gPool1p20_pool20_part_0431
    gPool1p20_pool20_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0434 : BasePool := (.node gPool1p20_pool20_part_0430
    gPool1p20_pool20_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0435 : BasePool := (.leaf ⟨((4205, 640, -2320), (2240,
    667,
    4244), (880, -4756, 283)), 3,
    6, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0436 : BasePool := (.leaf ⟨((-4195, -140, 2420), (2180,
    -2333, 3644), (1060, 4244, 2083)), 3, 6, 13,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0437 : BasePool := (.node gPool1p20_pool20_part_0435
    gPool1p20_pool20_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0438 : BasePool := (.leaf ⟨((-4525, -200, 1720), (-1192,
    -3131, -3500), (1256, -3692, 2875)), 4, 1,
    10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0439 : BasePool := (.leaf ⟨((283, -2320, 4244), (-880,
    -4205, -2240), (4756, -640, -667)), 4, 2, 15,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0440 : BasePool := (.node gPool1p20_pool20_part_0438
    gPool1p20_pool20_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0441 : BasePool := (.node gPool1p20_pool20_part_0437
    gPool1p20_pool20_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0442 : BasePool := (.node gPool1p20_pool20_part_0434
    gPool1p20_pool20_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0443 : BasePool := (.node gPool1p20_pool20_part_0427
    gPool1p20_pool20_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0444 : BasePool := (.node gPool1p20_pool20_part_0412
    gPool1p20_pool20_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0445 : BasePool := (.leaf ⟨((-3475, -2144, 2608), (2720,
    -3995, 340),
    (2000, 1708, 4069)), 4, 5, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0446 : BasePool := (.leaf ⟨((-35, -2716, -4012), (2380,
    3485, -2380), (4220,
    -1988, 1309)), 4, 6, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0447 : BasePool := (.node gPool1p20_pool20_part_0445
    gPool1p20_pool20_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0448 : BasePool := (.leaf ⟨((-2995, -56, 3808), (3080,
    -2885, 2380), (2240,
    3892, 1819)), 4, 6, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0449 : BasePool := (.leaf ⟨((3997, -2060, -1804), (-2620,
    -3805, -1460), (-796, 2180,
    -4253)), 2, 2, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0450 : BasePool := (.node gPool1p20_pool20_part_0448
    gPool1p20_pool20_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0451 : BasePool := (.node gPool1p20_pool20_part_0447
    gPool1p20_pool20_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0452 : BasePool := (.leaf ⟨((-3043, -3076, -2180),
    (-2924,
    157, 3860),
    (-2380, 3740, -1955)), 2, 4, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0453 : BasePool := (.leaf ⟨((-2669, -1360, 3808), (2992,
    2405, 2956),
    (-2720, 3980, -485)), 3, 2, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0454 : BasePool := (.node gPool1p20_pool20_part_0452
    gPool1p20_pool20_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0455 : BasePool := (.leaf ⟨((3355, -2380, 2560), (-3020,
    -187,
    3784), (-1760, -4216, -1613)), 3, 5, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0456 : BasePool := (.leaf ⟨((3485, -2380, 2380), (2380,
    4165, 680),
    (-2380, 680, 4165)), 2, 0, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0457 : BasePool := (.node gPool1p20_pool20_part_0455
    gPool1p20_pool20_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0458 : BasePool := (.node gPool1p20_pool20_part_0454
    gPool1p20_pool20_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0459 : BasePool := (.node gPool1p20_pool20_part_0451
    gPool1p20_pool20_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0460 : BasePool := (.leaf ⟨((-3439, -2698, -2090),
    (3230, -1615, -3230), (1102, -3686, 2945)), 2, 4, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0461 : BasePool := (.leaf ⟨((-2125, -4280, 800),
    (-3400, 1075, -3280), (2720, -2000, -3475)), 3, 0, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0462 : BasePool := (.node gPool1p20_pool20_part_0460
    gPool1p20_pool20_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0463 : BasePool := (.leaf ⟨((-1377, -3414,
    3150), (-4590, 495, -1470), (714, -3402, -3375)), 0, 4, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0464 : BasePool := (.leaf ⟨((-227, 1564, 4580),
    (-436, -4573, 1540), (4820, -340, 355)), 2, 1, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0465 : BasePool := (.node gPool1p20_pool20_part_0463
    gPool1p20_pool20_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0466 : BasePool := (.node gPool1p20_pool20_part_0462
    gPool1p20_pool20_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0467 : BasePool := (.leaf ⟨((1925, -2248,
    -3836), (-1400, 3661, -2848), (4220, 2240, 805)), 2, 6, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0468 : BasePool := (.leaf ⟨((2531, -3908, 1340),
    (-3980, -1885, 2020), (-1108, -2156, -4195)), 3, 4, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0469 : BasePool := (.node gPool1p20_pool20_part_0467
    gPool1p20_pool20_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0470 : BasePool := (.leaf ⟨((2405, 3820,
    1760), (1300, 1253, -4496), (-4000, 2704, -403)), 3, 5, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0471 : BasePool := (.leaf ⟨((-2555, 2840, 2980),
    (-1720, -3923, 2264), (3740, 136, 3077)), 3, 6, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0472 : BasePool := (.node gPool1p20_pool20_part_0470
    gPool1p20_pool20_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0473 : BasePool := (.node gPool1p20_pool20_part_0469
    gPool1p20_pool20_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0474 : BasePool := (.node gPool1p20_pool20_part_0466
    gPool1p20_pool20_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0475 : BasePool := (.node gPool1p20_pool20_part_0459
    gPool1p20_pool20_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0476 : BasePool := (.leaf ⟨((2125, 3400, 2720), (4216,
    -2363, -340), (1088, 2516, -3995)), 2, 4, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0477 : BasePool := (.leaf ⟨((-3375,
    -1470, -3150), (1638, -4545, 366), (-3066, -810, 3663)), 0, 3, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0478 : BasePool := (.node gPool1p20_pool20_part_0476
    gPool1p20_pool20_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0479 : BasePool := (.leaf ⟨((205,
    880, 4760), (-4624, 1445, -68), (-1432, -4540, 901)), 2, 3, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0480 : BasePool := (.leaf ⟨((173, 4840,
    -136), (-3080, 5, -3740), (-3736, 220, 3077)), 3, 2, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0481 : BasePool := (.node gPool1p20_pool20_part_0479
    gPool1p20_pool20_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0482 : BasePool := (.node gPool1p20_pool20_part_0478
    gPool1p20_pool20_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0483 : BasePool := (.leaf ⟨((95,
    4750, 950), (-2090, -817, 4294), (4370, -494, 2033)), 3, 5, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0484 : BasePool := (.leaf ⟨((-1309, -2788,
    -3740), (4012, 1309, -2380), (2380, -3740, 1955)), 2, 4, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0485 : BasePool := (.node gPool1p20_pool20_part_0483
    gPool1p20_pool20_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0486 : BasePool := (.leaf ⟨((3365, 2180,
    -2720), (-1180, -2845, -3740), (-3280, 3260, -1445)), 2, 0, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0487 : BasePool := (.leaf ⟨((3875, -220,
    -2900), (2300, -2725, 3280), (-1780, -4000, -2075)), 2, 0, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0488 : BasePool := (.node gPool1p20_pool20_part_0486
    gPool1p20_pool20_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0489 : BasePool := (.node gPool1p20_pool20_part_0485
    gPool1p20_pool20_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0490 : BasePool := (.node gPool1p20_pool20_part_0482
    gPool1p20_pool20_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0491 : BasePool := (.leaf ⟨((4671, 822, 990), (1278,
    -2529,
    -3930), (-150, 4050, -2655)), 0, 4, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0492 : BasePool := (.leaf ⟨((2079, 1122, 4230), (4122,
    1071,
    -2310), (-1470, 4590, -495)), 0, 1, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0493 : BasePool := (.node gPool1p20_pool20_part_0491
    gPool1p20_pool20_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0494 : BasePool := (.leaf ⟨((-1377, 714, -4590), (-4590,
    -945, 1230), (-714, 4698, 945)), 0, 1, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0495 : BasePool := (.leaf ⟨((1071,
    4578, 1170), (3978, -1521, 2310), (2550, 450, -4095)), 0, 1, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0496 : BasePool := (.node gPool1p20_pool20_part_0494
    gPool1p20_pool20_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0497 : BasePool := (.node gPool1p20_pool20_part_0493
    gPool1p20_pool20_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0498 : BasePool := (.leaf ⟨((-1669, -508, -4520), (2180,
    -4315, -320), (-3992, -2144, 1715)), 2, 4, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0499 : BasePool := (.leaf ⟨((95, 4826, -418), (4370, 95,
    2090), (2090, -418, -4351)), 1, 6, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0500 : BasePool := (.node gPool1p20_pool20_part_0498
    gPool1p20_pool20_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0501 : BasePool := (.leaf ⟨((1445, -4576, 668), (-2720,
    -275, 4000), (-3740, -1568, -2651)), 1, 6, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0502 : BasePool := (.leaf ⟨((-1445, 3260, 3280), (-3740,
    -2845, 1180), (2720, -2180, 3365)), 3, 0, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0503 : BasePool := (.node gPool1p20_pool20_part_0501
    gPool1p20_pool20_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0504 : BasePool := (.node gPool1p20_pool20_part_0500
    gPool1p20_pool20_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0505 : BasePool := (.node gPool1p20_pool20_part_0497
    gPool1p20_pool20_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0506 : BasePool := (.node gPool1p20_pool20_part_0490
    gPool1p20_pool20_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0507 : BasePool := (.node gPool1p20_pool20_part_0475
    gPool1p20_pool20_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0508 : BasePool := (.node gPool1p20_pool20_part_0444
    gPool1p20_pool20_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0509 : BasePool := (.node gPool1p20_pool20_part_0381
    gPool1p20_pool20_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p20_pool20_part_0510 : BasePool := (.node gPool1p20_pool20_part_0254
    gPool1p20_pool20_part_0509)

/-- Generated certificate root. -/
noncomputable def pool20 : BasePool := gPool1p20_pool20_part_0510

theorem pool20_ok : poolValid 17 19 dirs17 dirs19 pool20 = true := by
  decide +kernel

end Sun273568.Quad.Geo1
