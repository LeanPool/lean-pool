/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable1

/-! # Quad Geo Pool1p24 -/

@[expose] public section

namespace Sun273568.Quad.Geo1
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool24` for the quad geo pool1p24 case. -/
noncomputable abbrev gPool1p24_pool24_part_0000 : BasePool := (.leaf ⟨((-1215, 2970, -3630), (-4686,
    -927, 810), (-198, 3714, 3105)), 0, 4, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0001 : BasePool := (.leaf ⟨((945, 2466, -4062), (-4710,
    -63,
    -1134), (-630, 4170, 2385)), 0, 5, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0002 : BasePool := (.node gPool1p24_pool24_part_0000
    gPool1p24_pool24_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0003 : BasePool := (.leaf ⟨((945, -2466, 4062), (4710,
    -63,
    -1134), (630, 4170, 2385)), 0, 5, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0004 : BasePool := (.leaf ⟨((3105, -3090, -2070), (1530,
    3519, -2958),
    (3390, 1242, 3231)), 0, 5, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0005 : BasePool := (.node gPool1p24_pool24_part_0003
    gPool1p24_pool24_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0006 : BasePool := (.node gPool1p24_pool24_part_0002
    gPool1p24_pool24_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0007 : BasePool := (.leaf ⟨((-1935, 1902, -4014), (1530,
    -3825, -2550), (-4170, -2286, 927)), 0, 5, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0008 : BasePool := (.leaf ⟨((-2175, 2322, -3654), (-2970,
    2175, 3150), (3150, 3654, 447)), 0, 5, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0009 : BasePool := (.node gPool1p24_pool24_part_0007
    gPool1p24_pool24_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0010 : BasePool := (.leaf ⟨((2415, 4158, 594), (2970,
    -2175, 3150), (2970, -1206, -3633)), 0, 5, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0011 : BasePool := (.leaf ⟨((3105, 810, 3630), (1230,
    4239,
    -1998), (-3510, 2202, 2511)), 0, 5, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0012 : BasePool := (.node gPool1p24_pool24_part_0010
    gPool1p24_pool24_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0013 : BasePool := (.node gPool1p24_pool24_part_0009
    gPool1p24_pool24_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0014 : BasePool := (.node gPool1p24_pool24_part_0006
    gPool1p24_pool24_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0015 : BasePool := (.leaf ⟨((-2655, -4050,
    150), (3930, -2529, 1278), (-990, 822, 4671)), 0, 5, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0016 : BasePool := (.leaf ⟨((2655, 990, -3930),
    (-150, -4671, -1278), (-4050, 822, -2529)), 0, 5, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0017 : BasePool := (.node gPool1p24_pool24_part_0015
    gPool1p24_pool24_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0018 : BasePool := (.leaf ⟨((-495, -690,
    4770), (-2790, 3951, 282), (-3930, -2718, -801)), 0, 6, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0019 : BasePool := (.leaf ⟨((-2145, 990, 4230),
    (-4230, -1551, -1782), (990, -4482, 1551)), 0, 6, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0020 : BasePool := (.node gPool1p24_pool24_part_0018
    gPool1p24_pool24_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0021 : BasePool := (.node gPool1p24_pool24_part_0017
    gPool1p24_pool24_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0022 : BasePool := (.leaf ⟨((-495, 4554,
    1578), (-690, 1503, -4554), (-4770, -690, 495)), 0, 6, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0023 : BasePool := (.leaf ⟨((-2655, 1278, 3846),
    (3930, 1935, 2070), (-990, 4254, -2097)), 0, 6, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0024 : BasePool := (.node gPool1p24_pool24_part_0022
    gPool1p24_pool24_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0025 : BasePool := (.leaf ⟨((4545, 810, 1470),
    (1470, -3969, -2358), (810, 2658, -3969)), 0, 6, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0026 : BasePool := (.leaf ⟨((635, 2180, -4280), (4420,
    -1955, -340), (-1880, -3860, -2245)), 2, 0, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0027 : BasePool := (.node gPool1p24_pool24_part_0025
    gPool1p24_pool24_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0028 : BasePool := (.node gPool1p24_pool24_part_0024
    gPool1p24_pool24_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0029 : BasePool := (.node gPool1p24_pool24_part_0021
    gPool1p24_pool24_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0030 : BasePool := (.node gPool1p24_pool24_part_0014
    gPool1p24_pool24_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0031 : BasePool := (.leaf ⟨((-1915, 1220, -4280), (2180,
    -3805, -2060), (-3880, -2740, 955)), 2, 0, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0032 : BasePool := (.leaf ⟨((605, 1460, -4580), (4660,
    955,
    920), (1180, -4520, -1285)), 2, 0, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0033 : BasePool := (.node gPool1p24_pool24_part_0031
    gPool1p24_pool24_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0034 : BasePool := (.leaf ⟨((-925, 3500, 3220), (3220,
    2875,
    -2200), (-3500, 1720, -2875)), 2, 0, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0035 : BasePool := (.leaf ⟨((-845, 4000, 2600), (4000,
    -845,
    2600), (2600, 2600, -3155)), 2, 0, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0036 : BasePool := (.node gPool1p24_pool24_part_0034
    gPool1p24_pool24_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0037 : BasePool := (.node gPool1p24_pool24_part_0033
    gPool1p24_pool24_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0038 : BasePool := (.leaf ⟨((-2405, -620, 4160), (3980,
    -1885, 2020), (1360, 4420, 1445)), 2, 0, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0039 : BasePool := (.leaf ⟨((-1445, 3280, 3260), (2720,
    3365, -2180), (-3740, 1180, -2845)), 2, 0, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0040 : BasePool := (.node gPool1p24_pool24_part_0038
    gPool1p24_pool24_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0041 : BasePool := (.leaf ⟨((-3475, -2720, -2000), (-800,
    -2125, 4280), (-3280, 3400, 1075)), 4, 0, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0042 : BasePool := (.leaf ⟨((1445, 4420, 1360), (2020,
    -1885, 3980), (4160, -620, -2405)), 4, 0, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0043 : BasePool := (.node gPool1p24_pool24_part_0041
    gPool1p24_pool24_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0044 : BasePool := (.node gPool1p24_pool24_part_0040
    gPool1p24_pool24_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0045 : BasePool := (.node gPool1p24_pool24_part_0037
    gPool1p24_pool24_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0046 : BasePool := (.leaf ⟨((-595, -680, -4760), (3880,
    2765, -880), (2840, -3920, 205)), 4,
    0, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0047 : BasePool := (.leaf ⟨((-1647, 3630, -2754), (-4554,
    -1215, 1122), (150, 2970, 3825)), 0, 3, 1,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0048 : BasePool := (.node gPool1p24_pool24_part_0046
    gPool1p24_pool24_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0049 : BasePool := (.leaf ⟨((2817, -2550, -3006), (-306,
    -3825, 2958), (-3930, -1530, -2385)), 0, 3,
    2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0050 : BasePool := (.leaf ⟨((3969, 1470, 2358), (810,
    -4545,
    1470), (2658, -810, -3969)), 0, 3, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0051 : BasePool := (.node gPool1p24_pool24_part_0049
    gPool1p24_pool24_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0052 : BasePool := (.node gPool1p24_pool24_part_0048
    gPool1p24_pool24_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0053 : BasePool := (.leaf ⟨((-1935, -4170, -1530),
    (-4014,
    927, 2550), (-1902, 2286, -3825)), 0, 4,
    4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0054 : BasePool := (.leaf ⟨((-495, -2790, -3930), (4386,
    1377, -1530), (1998, -3714, 2385)), 0, 4, 11,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0055 : BasePool := (.node gPool1p24_pool24_part_0053
    gPool1p24_pool24_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0056 : BasePool := (.leaf ⟨((-4671, 378, -1230), (1122,
    -1071, -4590), (-630, -4710, 945)), 0, 4,
    12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0057 : BasePool := (.leaf ⟨((1713, -2034, -4050), (1530,
    4335, -1530), (4266, -738, 2175)), 0, 4, 15,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0058 : BasePool := (.node gPool1p24_pool24_part_0056
    gPool1p24_pool24_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0059 : BasePool := (.node gPool1p24_pool24_part_0055
    gPool1p24_pool24_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0060 : BasePool := (.node gPool1p24_pool24_part_0052
    gPool1p24_pool24_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0061 : BasePool := (.node gPool1p24_pool24_part_0045
    gPool1p24_pool24_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0062 : BasePool := (.node gPool1p24_pool24_part_0030
    gPool1p24_pool24_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0063 : BasePool := (.leaf ⟨((4545, 1530, 690), (690,
    -3519,
    3258),
    (1530, -2958, -3519)), 0, 5, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0064 : BasePool := (.leaf ⟨((2655, -990, 3930), (150,
    -4671,
    -1278), (4050,
    822, -2529)), 0, 5, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0065 : BasePool := (.node gPool1p24_pool24_part_0063
    gPool1p24_pool24_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0066 : BasePool := (.leaf ⟨((-945, -3330, -3390), (-1770,
    -2961, 3402),
    (-4410, 1902, -639)), 0, 5, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0067 : BasePool := (.leaf ⟨((2175, 4266, 738), (-4050,
    1713,
    2034), (1530,
    -1530, 4335)), 0, 5, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0068 : BasePool := (.node gPool1p24_pool24_part_0066
    gPool1p24_pool24_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0069 : BasePool := (.node gPool1p24_pool24_part_0065
    gPool1p24_pool24_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0070 : BasePool := (.leaf ⟨((4575, -954, 1278), (-450,
    -4497,
    -1746), (1530, 1530, -4335)), 0, 5, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0071 : BasePool := (.leaf ⟨((-945, 3330, 3390), (1770,
    -2961, 3402),
    (4410, 1902, -639)), 0, 5, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0072 : BasePool := (.node gPool1p24_pool24_part_0070
    gPool1p24_pool24_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0073 : BasePool := (.leaf ⟨((-4335, -1746, -1278),
    (-1530,
    4497,
    -954), (1530, -450, -4575)), 0, 5, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0074 : BasePool := (.leaf ⟨((4305, -594, 2142), (810,
    4767,
    -306),
    (-2070, 630, 4335)), 0, 6, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0075 : BasePool := (.node gPool1p24_pool24_part_0073
    gPool1p24_pool24_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0076 : BasePool := (.node gPool1p24_pool24_part_0072
    gPool1p24_pool24_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0077 : BasePool := (.node gPool1p24_pool24_part_0069
    gPool1p24_pool24_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0078 : BasePool := (.leaf ⟨((-4095, -2550, 450),
    (-1170, 1071, -4578), (2310, -3978, -1521)), 0, 6, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0079 : BasePool := (.leaf ⟨((-255, 3510, -3330),
    (4590, -879, -1278), (-1530, -3222, -3279)), 0, 6, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0080 : BasePool := (.node gPool1p24_pool24_part_0078
    gPool1p24_pool24_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0081 : BasePool := (.leaf ⟨((595, 2840, 3880),
    (-4760, -205, 880), (680, -3920, 2765)), 3, 0, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0082 : BasePool := (.leaf ⟨((-1925, 1400, 4220), (1720,
    4475, -700), (-4100, 1220, -2275)), 4, 0, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0083 : BasePool := (.node gPool1p24_pool24_part_0081
    gPool1p24_pool24_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0084 : BasePool := (.node gPool1p24_pool24_part_0080
    gPool1p24_pool24_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0085 : BasePool := (.leaf ⟨((-2875, 1720,
    -3500), (-2200, 2875, 3220), (3220, 3500, -925)), 4, 0, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0086 : BasePool := (.leaf ⟨((-495, 1470, -4590),
    (-3402, -3375, -714), (-3414, 3150, 1377)), 0, 3, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0087 : BasePool := (.node gPool1p24_pool24_part_0085
    gPool1p24_pool24_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0088 : BasePool := (.leaf ⟨((-2175, 1530,
    -4050), (738, -4335, -2034), (-4266, -1530, 1713)), 0, 3, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0089 : BasePool := (.leaf ⟨((-3825, 1530,
    -2550), (-1122, 3105, 3546), (2754, 3390, -2097)), 0, 3, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0090 : BasePool := (.node gPool1p24_pool24_part_0088
    gPool1p24_pool24_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0091 : BasePool := (.node gPool1p24_pool24_part_0087
    gPool1p24_pool24_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0092 : BasePool := (.node gPool1p24_pool24_part_0084
    gPool1p24_pool24_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0093 : BasePool := (.node gPool1p24_pool24_part_0077
    gPool1p24_pool24_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0094 : BasePool := (.leaf ⟨((1071, -2310, 4122), (-4590,
    495, 1470), (-1122, -4230, -2079)), 0, 3, 18,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0095 : BasePool := (.leaf ⟨((-4575, 450, -1530), (-1494,
    417, 4590), (558, 4806, -255)), 0, 4, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0096 : BasePool := (.node gPool1p24_pool24_part_0094
    gPool1p24_pool24_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0097 : BasePool := (.leaf ⟨((-495, -4590, -1470), (-3414,
    1377, -3150), (3402, 714, -3375)), 0, 4, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0098 : BasePool := (.leaf ⟨((-2175, -3150, -2970), (1206,
    -3633, 2970), (-4158, 594, 2415)), 0, 4, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0099 : BasePool := (.node gPool1p24_pool24_part_0097
    gPool1p24_pool24_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0100 : BasePool := (.node gPool1p24_pool24_part_0096
    gPool1p24_pool24_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0101 : BasePool := (.leaf ⟨((1905, 4410, 630), (-3906,
    1983,
    -2070), (-2142, 306, 4335)), 0, 4, 15,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0102 : BasePool := (.leaf ⟨((255, 3978, 2754), (-4770,
    -255,
    810), (810, -2754, 3903)), 0, 5, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0103 : BasePool := (.node gPool1p24_pool24_part_0101
    gPool1p24_pool24_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0104 : BasePool := (.leaf ⟨((-101, 340, -4832), (-2732,
    -3995, -224), (-4000, 2720, 275)), 1, 3, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0105 : BasePool := (.leaf ⟨((-1979, 3400, -2828), (1928,
    -2125, -3904), (-3980, -2720, -485)), 1, 3, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0106 : BasePool := (.node gPool1p24_pool24_part_0104
    gPool1p24_pool24_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0107 : BasePool := (.node gPool1p24_pool24_part_0103
    gPool1p24_pool24_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0108 : BasePool := (.node gPool1p24_pool24_part_0100
    gPool1p24_pool24_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0109 : BasePool := (.leaf ⟨((3355, 3220, 1360), (3476,
    -2875, -1768), (-368, 2200, -4301)),
    1, 3, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0110 : BasePool := (.leaf ⟨((-1811, 1120, -4352), (4448,
    1115, -1564), (640, -4580, -1445)), 1, 3,
    4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0111 : BasePool := (.node gPool1p24_pool24_part_0109
    gPool1p24_pool24_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0112 : BasePool := (.leaf ⟨((-3451, -3400, 68), (968,
    -1075,
    -4624), (3260, -3280, 1445)), 1, 3,
    4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0113 : BasePool := (.leaf ⟨((3973, -1640, 2236), (2600,
    845,
    -4000), (964, 4480, 1573)), 1, 3, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0114 : BasePool := (.node gPool1p24_pool24_part_0112
    gPool1p24_pool24_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0115 : BasePool := (.node gPool1p24_pool24_part_0111
    gPool1p24_pool24_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0116 : BasePool := (.leaf ⟨((-3131, -200, -3692), (-1192,
    -4525, 1256), (-3500, 1720, 2875)), 1, 3,
    9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0117 : BasePool := (.leaf ⟨((-2011, -4000, -1852),
    (-4352,
    2125, 136), (700, 1720, -4475)), 1, 3, 11,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0118 : BasePool := (.node gPool1p24_pool24_part_0116
    gPool1p24_pool24_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0119 : BasePool := (.leaf ⟨((-3707, -2600, -1724), (520,
    -3155, 3640), (-3076, 2600, 2693)), 1, 3,
    14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0120 : BasePool := (.leaf ⟨((733, -1844, 4420), (4156,
    2467,
    340), (-2380, 3740, 1955)), 1, 4, 1,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0121 : BasePool := (.node gPool1p24_pool24_part_0119
    gPool1p24_pool24_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0122 : BasePool := (.node gPool1p24_pool24_part_0118
    gPool1p24_pool24_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0123 : BasePool := (.node gPool1p24_pool24_part_0115
    gPool1p24_pool24_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0124 : BasePool := (.node gPool1p24_pool24_part_0108
    gPool1p24_pool24_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0125 : BasePool := (.node gPool1p24_pool24_part_0093
    gPool1p24_pool24_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0126 : BasePool := (.node gPool1p24_pool24_part_0062
    gPool1p24_pool24_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0127 : BasePool := (.leaf ⟨((-581, -692, -4760), (-140,
    4795, -680), (4808, 56, -595)), 1, 4, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0128 : BasePool := (.leaf ⟨((1445, -1360, -4420), (4048,
    2611, 520),
    (2236, -3848, 1915)), 1, 4, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0129 : BasePool := (.node gPool1p24_pool24_part_0127
    gPool1p24_pool24_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0130 : BasePool := (.leaf ⟨((4387, 1684, 1180), (1316,
    -163,
    -4660),
    (-1580, 4540, -605)), 1, 4, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0131 : BasePool := (.leaf ⟨((2963, -1984, -3280), (-3584,
    37, -3260), (1360,
    4420, -1445)), 1, 4, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0132 : BasePool := (.node gPool1p24_pool24_part_0130
    gPool1p24_pool24_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0133 : BasePool := (.node gPool1p24_pool24_part_0129
    gPool1p24_pool24_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0134 : BasePool := (.leaf ⟨((3155, 3560, 920), (-392,
    1531,
    -4580),
    (-3656, 2908, 1285)), 1, 4, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0135 : BasePool := (.leaf ⟨((-2555, 1720, -3740), (-2840,
    -3923, 136),
    (-2980, 2264, 3077)), 1, 5, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0136 : BasePool := (.node gPool1p24_pool24_part_0134
    gPool1p24_pool24_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0137 : BasePool := (.leaf ⟨((-3995, -2516, -1088), (1580,
    -3685,
    2720), (-2240, 1888, 3859)), 1, 5, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0138 : BasePool := (.leaf ⟨((3355, 2560, 2380), (1760,
    1613,
    -4216),
    (-3020, 3784, 187)), 1, 5, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0139 : BasePool := (.node gPool1p24_pool24_part_0137
    gPool1p24_pool24_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0140 : BasePool := (.node gPool1p24_pool24_part_0136
    gPool1p24_pool24_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0141 : BasePool := (.node gPool1p24_pool24_part_0133
    gPool1p24_pool24_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0142 : BasePool := (.leaf ⟨((-605, 3916, 2788),
    (-1180, -2845, 3740), (4660, -212, 1309)), 1, 5, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0143 : BasePool := (.leaf ⟨((2405, -2992, -2956), (1360,
    -2669, 3808), (-3980, -2720, -485)), 1, 5, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0144 : BasePool := (.node gPool1p24_pool24_part_0142
    gPool1p24_pool24_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0145 : BasePool := (.leaf ⟨((-595, -3400, -3400),
    (-1640, -3077, 3364), (-4520, 1564, -773)), 1, 5, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0146 : BasePool := (.leaf ⟨((-955, 4520, 1460), (-4280,
    -173, -2264), (-2060, -1736, 4027)), 1, 5, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0147 : BasePool := (.node gPool1p24_pool24_part_0145
    gPool1p24_pool24_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0148 : BasePool := (.node gPool1p24_pool24_part_0144
    gPool1p24_pool24_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0149 : BasePool := (.leaf ⟨((845, 1640,
    -4480), (2600, -3973, -964), (-4000, -2236, -1573)), 1, 5, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0150 : BasePool := (.leaf ⟨((-2555, 604,
    4072), (2980, -3035, 2320), (2840, 3728, 1229)), 1, 5, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0151 : BasePool := (.node gPool1p24_pool24_part_0149
    gPool1p24_pool24_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0152 : BasePool := (.leaf ⟨((-2125, -136,
    4352), (1720, -4475, 700), (4000, 1852, 2011)), 1, 5, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0153 : BasePool := (.leaf ⟨((3995, -1972, 1904),
    (-2740, -2971, 2672), (80, -3280, -3565)), 1, 5, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0154 : BasePool := (.node gPool1p24_pool24_part_0152
    gPool1p24_pool24_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0155 : BasePool := (.node gPool1p24_pool24_part_0151
    gPool1p24_pool24_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0156 : BasePool := (.node gPool1p24_pool24_part_0148
    gPool1p24_pool24_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0157 : BasePool := (.node gPool1p24_pool24_part_0141
    gPool1p24_pool24_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0158 : BasePool := (.leaf ⟨((4835, 308, 44), (-220, 3869,
    -2908), (-220, 2900, 3875)), 1, 5, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0159 : BasePool := (.leaf ⟨((1915, 3544, 2692), (-3880,
    2765, -880), (-2180, -1808, 3931)), 1, 5, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0160 : BasePool := (.node gPool1p24_pool24_part_0158
    gPool1p24_pool24_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0161 : BasePool := (.leaf ⟨((-635, 4312, 2116), (-1880,
    1741, -4112), (-4420, -1360, 1445)), 1, 5, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0162 : BasePool := (.leaf ⟨((2765, -2896, -2728), (880,
    3685, -3020), (3880, 1228, 2629)), 1, 5, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0163 : BasePool := (.node gPool1p24_pool24_part_0161
    gPool1p24_pool24_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0164 : BasePool := (.node gPool1p24_pool24_part_0160
    gPool1p24_pool24_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0165 : BasePool := (.leaf ⟨((1445, 668, -4576), (-3740,
    -2651, -1568), (-2720, 4000, -275)), 1, 5,
    17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0166 : BasePool := (.leaf ⟨((-2275, -2548, -3436), (700,
    -4061, 2548), (-4220, 700, 2275)), 1, 6, 6,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0167 : BasePool := (.node gPool1p24_pool24_part_0165
    gPool1p24_pool24_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0168 : BasePool := (.leaf ⟨((-605, 1180, 4660), (-1580,
    4387, -1316), (-4540, -1684, -163)), 1, 6,
    11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0169 : BasePool := (.leaf ⟨((1715, -3232, 3176), (-320,
    3301, 3532), (-4520, -1460, 955)), 1, 6, 11,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0170 : BasePool := (.node gPool1p24_pool24_part_0168
    gPool1p24_pool24_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0171 : BasePool := (.node gPool1p24_pool24_part_0167
    gPool1p24_pool24_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0172 : BasePool := (.node gPool1p24_pool24_part_0164
    gPool1p24_pool24_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0173 : BasePool := (.leaf ⟨((-1955, -572, 4396), (340,
    4771,
    772), (-4420, 620,
    -1885)), 1, 6, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0174 : BasePool := (.leaf ⟨((-1979, -2828, -3400),
    (-3980,
    -485, 2720), (-1928, 3904,
    -2125)), 2, 4, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0175 : BasePool := (.node gPool1p24_pool24_part_0173
    gPool1p24_pool24_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0176 : BasePool := (.leaf ⟨((1123, 1636, -4420), (-4364,
    2077, -340), (1780, 4060,
    1955)), 2, 4, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0177 : BasePool := (.leaf ⟨((1445, -1360, 4420), (4112,
    -1741, -1880), (2116, 4312, 635)),
    2, 4, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0178 : BasePool := (.node gPool1p24_pool24_part_0176
    gPool1p24_pool24_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0179 : BasePool := (.node gPool1p24_pool24_part_0175
    gPool1p24_pool24_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0180 : BasePool := (.leaf ⟨((485, -1780, 4480), (3188,
    -3259, -1640), (3616, 3112,
    845)), 2, 4, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0181 : BasePool := (.leaf ⟨((485, 4820, -80), (212, 59,
    4840), (4816, -488, -205)), 2, 4,
    11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0182 : BasePool := (.node gPool1p24_pool24_part_0180
    gPool1p24_pool24_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0183 : BasePool := (.leaf ⟨((-667, -4144, -2420), (-3056,
    -1517, 3440), (-3700, 2000, -2405)),
    2, 4, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0184 : BasePool := (.leaf ⟨((3077, 2264, 2980), (-136,
    3923,
    -2840), (-3740, 1720, 2555)), 2, 4,
    17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0185 : BasePool := (.node gPool1p24_pool24_part_0183
    gPool1p24_pool24_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0186 : BasePool := (.node gPool1p24_pool24_part_0182
    gPool1p24_pool24_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0187 : BasePool := (.node gPool1p24_pool24_part_0179
    gPool1p24_pool24_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0188 : BasePool := (.node gPool1p24_pool24_part_0172
    gPool1p24_pool24_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0189 : BasePool := (.node gPool1p24_pool24_part_0157
    gPool1p24_pool24_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0190 : BasePool := (.leaf ⟨((-3451, 968, -3260), (-3400,
    -1075,
    3280), (-68, 4624, 1445)), 2, 4, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0191 : BasePool := (.leaf ⟨((-1115, -4448, -1564),
    (-1120,
    1811,
    -4352), (4580, -640, -1445)), 2, 5, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0192 : BasePool := (.node gPool1p24_pool24_part_0190
    gPool1p24_pool24_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0193 : BasePool := (.leaf ⟨((805, -2588, 4016), (-740,
    -4091,
    -2488), (4720, -200, -1075)), 2, 5, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0194 : BasePool := (.leaf ⟨((1915, -1592, -4156), (-3880,
    1619,
    -2408), (2180, 4280, -635)), 2, 5, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0195 : BasePool := (.node gPool1p24_pool24_part_0193
    gPool1p24_pool24_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0196 : BasePool := (.node gPool1p24_pool24_part_0192
    gPool1p24_pool24_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0197 : BasePool := (.leaf ⟨((-35, -92, 4844), (-3220,
    -3619, -92), (3620, -3220, -35)), 2, 5, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0198 : BasePool := (.leaf ⟨((-3995, 844, -2608), (2380,
    3355,
    -2560), (1360, -3392, -3181)), 2, 5, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0199 : BasePool := (.node gPool1p24_pool24_part_0197
    gPool1p24_pool24_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0200 : BasePool := (.leaf ⟨((-2555, 1720, 3740), (-2840,
    -3923, -136), (2980, -2264, 3077)), 2, 6, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0201 : BasePool := (.leaf ⟨((-1925, 4216, 1412), (-1720,
    -2125,
    4000), (4100, 1088, 2341)), 2, 6, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0202 : BasePool := (.node gPool1p24_pool24_part_0200
    gPool1p24_pool24_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0203 : BasePool := (.node gPool1p24_pool24_part_0199
    gPool1p24_pool24_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0204 : BasePool := (.node gPool1p24_pool24_part_0196
    gPool1p24_pool24_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0205 : BasePool := (.leaf ⟨((-1075, -4624,
    -968), (-3280, 1445, -3260), (3400, -68, -3451)), 2, 6, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0206 : BasePool := (.leaf ⟨((4445, 980, 1660),
    (-1660, 4067, 2044), (-980, -2444, 4067)), 2, 6, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0207 : BasePool := (.node gPool1p24_pool24_part_0205
    gPool1p24_pool24_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0208 : BasePool := (.leaf ⟨((3245, 3560, 520),
    (-520, 1157, -4676), (-3560, 3076, 1157)), 2, 6, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0209 : BasePool := (.leaf ⟨((605, 4436, 1852), (-4580,
    -35, 1580), (1460, -1948, 4189)), 2, 6, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0210 : BasePool := (.node gPool1p24_pool24_part_0208
    gPool1p24_pool24_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0211 : BasePool := (.node gPool1p24_pool24_part_0207
    gPool1p24_pool24_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0212 : BasePool := (.leaf ⟨((-2075, 352, 4364),
    (-4000, 1811, -2048), (-1780, -4480, -485)), 2, 6, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0213 : BasePool := (.leaf ⟨((-3035, -464, -3748),
    (2320, 3565, -2320), (2980, -3248, -2011)), 2, 6, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0214 : BasePool := (.node gPool1p24_pool24_part_0212
    gPool1p24_pool24_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0215 : BasePool := (.leaf ⟨((2885, -1036,
    -3752), (2380, 4165, 680), (3080, -2248, 2989)), 2, 6, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0216 : BasePool := (.leaf ⟨((-2395, -1120, 4060),
    (-1120, -4333, -1856), (4060, -1856, 1883)), 2, 6, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0217 : BasePool := (.node gPool1p24_pool24_part_0215
    gPool1p24_pool24_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0218 : BasePool := (.node gPool1p24_pool24_part_0214
    gPool1p24_pool24_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0219 : BasePool := (.node gPool1p24_pool24_part_0211
    gPool1p24_pool24_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0220 : BasePool := (.node gPool1p24_pool24_part_0204
    gPool1p24_pool24_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0221 : BasePool := (.leaf ⟨((4445, 740, 1780), (-1780,
    3293,
    3076), (-740, -3476, 3293)), 2, 6, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0222 : BasePool := (.leaf ⟨((-2395, -2212, -3584),
    (-4060,
    2309, 1288), (1120, 3640, -2995)), 2, 6, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0223 : BasePool := (.node gPool1p24_pool24_part_0221
    gPool1p24_pool24_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0224 : BasePool := (.leaf ⟨((355, 2620, -4060), (-3980,
    2467, 1244), (2740, 3244, 2333)), 2, 6, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0225 : BasePool := (.leaf ⟨((-275, -1568, -4576), (4000,
    -2651, 668), (-2720, -3740, 1445)), 2, 6, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0226 : BasePool := (.node gPool1p24_pool24_part_0224
    gPool1p24_pool24_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0227 : BasePool := (.node gPool1p24_pool24_part_0223
    gPool1p24_pool24_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0228 : BasePool := (.leaf ⟨((-1915, 3068, -3224), (4420,
    901, -1768), (-520, -3640, -3155)), 2, 6, 15,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0229 : BasePool := (.leaf ⟨((355, 1516, -4588), (2620,
    3805,
    1460), (4060, -2588, -541)), 2, 6, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0230 : BasePool := (.node gPool1p24_pool24_part_0228
    gPool1p24_pool24_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0231 : BasePool := (.leaf ⟨((3485, 1148, -3164), (2380,
    -4061, 1148), (-2380, -2380, -3485)), 2, 6, 17,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0232 : BasePool := (.leaf ⟨((-2075, -1780, 4000), (4364,
    -485, 2048), (-352, 4480, 1811)), 3, 3, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0233 : BasePool := (.node gPool1p24_pool24_part_0231
    gPool1p24_pool24_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0234 : BasePool := (.node gPool1p24_pool24_part_0230
    gPool1p24_pool24_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0235 : BasePool := (.node gPool1p24_pool24_part_0227
    gPool1p24_pool24_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0236 : BasePool := (.leaf ⟨((1709, -1400, -4312), (-4312,
    -1925, -1084), (-1400, 4220,
    -1925)), 3, 3, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0237 : BasePool := (.leaf ⟨((-4067, 980, -2444), (-1660,
    -4445, 980), (-2044, 1660, 4067)),
    3, 3, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0238 : BasePool := (.node gPool1p24_pool24_part_0236
    gPool1p24_pool24_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0239 : BasePool := (.leaf ⟨((-1115, 3920, 2620), (4336,
    -205, 2152), (1852, 2840, -3461)),
    3, 3, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0240 : BasePool := (.leaf ⟨((-4435, -920, -1720), (-1544,
    -955, 4492), (-1192, 4660, 581)), 3, 3,
    14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0241 : BasePool := (.node gPool1p24_pool24_part_0239
    gPool1p24_pool24_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0242 : BasePool := (.node gPool1p24_pool24_part_0238
    gPool1p24_pool24_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0243 : BasePool := (.leaf ⟨((-2915, 620, 3820), (-124,
    4765,
    -868), (-3868, -620,
    -2851)), 3, 3, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0244 : BasePool := (.leaf ⟨((1613, 4216, 1760), (3784,
    -187,
    -3020), (-2560, 2380,
    -3355)), 3, 4, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0245 : BasePool := (.node gPool1p24_pool24_part_0243
    gPool1p24_pool24_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0246 : BasePool := (.leaf ⟨((2053, 3896, 2020), (-2296,
    -947, 4160), (3740, -2720,
    1445)), 3, 4, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0247 : BasePool := (.leaf ⟨((-3475, -800, -3280), (-32,
    -4699, 1180), (-3376, 868, 3365)),
    3, 4, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0248 : BasePool := (.node gPool1p24_pool24_part_0246
    gPool1p24_pool24_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0249 : BasePool := (.node gPool1p24_pool24_part_0245
    gPool1p24_pool24_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0250 : BasePool := (.node gPool1p24_pool24_part_0242
    gPool1p24_pool24_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0251 : BasePool := (.node gPool1p24_pool24_part_0235
    gPool1p24_pool24_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0252 : BasePool := (.node gPool1p24_pool24_part_0220
    gPool1p24_pool24_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0253 : BasePool := (.node gPool1p24_pool24_part_0189
    gPool1p24_pool24_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0254 : BasePool := (.node gPool1p24_pool24_part_0126
    gPool1p24_pool24_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0255 : BasePool := (.leaf ⟨((2467, 1244,
    -3980), (3244, 2333, 2740), (2620, -4060, 355)), 3, 4, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0256 : BasePool := (.leaf ⟨((-221, -1972, 4420),
    (-4100, -2275, -1220), (2572, -3796, -1565)), 3, 4, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0257 : BasePool := (.node gPool1p24_pool24_part_0255
    gPool1p24_pool24_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0258 : BasePool := (.leaf ⟨((3685, -880,
    -3020), (368, -4499, 1760), (-3124, -1568, -3355)), 3, 4, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0259 : BasePool := (.leaf ⟨((-2747, -1804,
    -3560), (-2804, -2203, 3280), (-2840, 3920, 205)), 3, 4, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0260 : BasePool := (.node gPool1p24_pool24_part_0258
    gPool1p24_pool24_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0261 : BasePool := (.node gPool1p24_pool24_part_0257
    gPool1p24_pool24_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0262 : BasePool := (.leaf ⟨((3035, -68, 3776), (2620,
    -3451,
    -2168), (2720, 3400, -2125)), 3, 5, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0263 : BasePool := (.leaf ⟨((3155,
    3400, 1400), (-3560, 2363, 2284), (920, -2516, 4037)), 3, 5, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0264 : BasePool := (.node gPool1p24_pool24_part_0262
    gPool1p24_pool24_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0265 : BasePool := (.leaf ⟨((1445,
    -68, -4624), (-4540, 901, -1432), (880, 4760, 205)), 3, 5, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0266 : BasePool := (.leaf ⟨((1925, -1412,
    -4216), (4100, 2341, 1088), (1720, -4000, 2125)), 3, 5, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0267 : BasePool := (.node gPool1p24_pool24_part_0265
    gPool1p24_pool24_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0268 : BasePool := (.node gPool1p24_pool24_part_0264
    gPool1p24_pool24_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0269 : BasePool := (.node gPool1p24_pool24_part_0261
    gPool1p24_pool24_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0270 : BasePool := (.leaf ⟨((595, 2312, 4216), (2840,
    3259,
    -2188), (-3880, 2740, -955)), 3, 5, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0271 : BasePool := (.leaf ⟨((-1075,
    -584, 4688), (4280, 1915, 1220), (-2000, 4412, 91)), 3, 5, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0272 : BasePool := (.node gPool1p24_pool24_part_0270
    gPool1p24_pool24_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0273 : BasePool := (.leaf ⟨((355,
    3164, 3652), (3980, 1885, -2020), (-2740, 3148, -2461)), 3, 5, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0274 : BasePool := (.leaf ⟨((355, 3980,
    2740), (-2620, 2467, -3244), (-4060, -1244, 2333)), 3, 5, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0275 : BasePool := (.node gPool1p24_pool24_part_0273
    gPool1p24_pool24_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0276 : BasePool := (.node gPool1p24_pool24_part_0272
    gPool1p24_pool24_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0277 : BasePool := (.leaf ⟨((205, -2968, -3824), (3560,
    -2501, 2132), (-3280, -2900, 2075)), 3, 5, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0278 : BasePool := (.leaf ⟨((955, -3532, -3176), (1460,
    3301, -3232), (4520, -320, 1715)), 3, 5, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0279 : BasePool := (.node gPool1p24_pool24_part_0277
    gPool1p24_pool24_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0280 : BasePool := (.leaf ⟨((2125, -1024, -4232), (2720,
    -3365, 2180), (-3400, -3332, -901)), 3, 5, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0281 : BasePool := (.leaf ⟨((2845, 3740, 1180), (-3700,
    3043, -724), (-1300, -476, 4643)), 3, 6, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0282 : BasePool := (.node gPool1p24_pool24_part_0280
    gPool1p24_pool24_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0283 : BasePool := (.node gPool1p24_pool24_part_0279
    gPool1p24_pool24_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0284 : BasePool := (.node gPool1p24_pool24_part_0276
    gPool1p24_pool24_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0285 : BasePool := (.node gPool1p24_pool24_part_0269
    gPool1p24_pool24_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0286 : BasePool := (.leaf ⟨((1285, -3484, 3112), (1180,
    3365, 3280), (-4520, -112, 1741)),
    3, 6, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0287 : BasePool := (.leaf ⟨((605, -4436, -1852), (4580,
    -35,
    1580), (-1460, -1948, 4189)), 3, 6, 5,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0288 : BasePool := (.node gPool1p24_pool24_part_0286
    gPool1p24_pool24_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0289 : BasePool := (.leaf ⟨((-1955, 2924, -3332), (-2180,
    -3805, -2060), (-3860, 668, 2851)), 3, 6,
    6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0290 : BasePool := (.leaf ⟨((-2915, 1796, -3428), (-2420,
    -4195, -140), (-3020, 1628, 3421)), 3, 6, 7,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0291 : BasePool := (.node gPool1p24_pool24_part_0289
    gPool1p24_pool24_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0292 : BasePool := (.node gPool1p24_pool24_part_0288
    gPool1p24_pool24_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0293 : BasePool := (.leaf ⟨((3155, -392, 3656), (-3560,
    -1531, 2908), (920, -4580, -1285)),
    3, 6, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0294 : BasePool := (.leaf ⟨((-2275, 2956, 3092), (1220,
    3805, -2740), (-4100, -508, -2531)), 3, 6,
    8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0295 : BasePool := (.node gPool1p24_pool24_part_0293
    gPool1p24_pool24_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0296 : BasePool := (.leaf ⟨((355, -1516, 4588), (-2620,
    3805, 1460), (-4060, -2588, -541)), 3, 6,
    9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0297 : BasePool := (.leaf ⟨((-3805, -2588, -1516),
    (-1460,
    -541, 4588), (-2620, 4060, -355)), 3, 6, 10,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0298 : BasePool := (.node gPool1p24_pool24_part_0296
    gPool1p24_pool24_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0299 : BasePool := (.node gPool1p24_pool24_part_0295
    gPool1p24_pool24_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0300 : BasePool := (.node gPool1p24_pool24_part_0292
    gPool1p24_pool24_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0301 : BasePool := (.leaf ⟨((-4195, -812, -2284), (-1060,
    -3491, 3188), (-2180,
    3260, 2845)), 3, 6, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0302 : BasePool := (.leaf ⟨((-2405, -4204, -128), (3820,
    -2245, 1960), (-1760, 872,
    4429)), 3, 6, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0303 : BasePool := (.node gPool1p24_pool24_part_0301
    gPool1p24_pool24_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0304 : BasePool := (.leaf ⟨((-595, 4600, 1400), (4760,
    763,
    -484), (-680, 1316,
    -4613)), 3, 6, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0305 : BasePool := (.leaf ⟨((5, -3080, -3740), (-1144,
    -3635, 2992), (-4708, 880, -731)),
    4, 3, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0306 : BasePool := (.node gPool1p24_pool24_part_0304
    gPool1p24_pool24_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0307 : BasePool := (.node gPool1p24_pool24_part_0303
    gPool1p24_pool24_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0308 : BasePool := (.leaf ⟨((187, -2380, -4216), (1460,
    -3995, 2320), (-4616,
    -1360, 563)), 4, 3, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0309 : BasePool := (.leaf ⟨((2917, 3860, -256), (-3220,
    2245, -2840), (-2144, 1880,
    3917)), 4, 3, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0310 : BasePool := (.node gPool1p24_pool24_part_0308
    gPool1p24_pool24_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0311 : BasePool := (.leaf ⟨((-35, 1580, 4580), (-4804,
    -605,
    172), (628, -4540,
    1571)), 4, 3, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0312 : BasePool := (.leaf ⟨((2917, -3220, 2144), (3860,
    2245, -1880), (256, 2840, 3917)),
    4, 3, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0313 : BasePool := (.node gPool1p24_pool24_part_0311
    gPool1p24_pool24_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0314 : BasePool := (.node gPool1p24_pool24_part_0310
    gPool1p24_pool24_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0315 : BasePool := (.node gPool1p24_pool24_part_0307
    gPool1p24_pool24_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0316 : BasePool := (.node gPool1p24_pool24_part_0300
    gPool1p24_pool24_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0317 : BasePool := (.node gPool1p24_pool24_part_0285
    gPool1p24_pool24_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0318 : BasePool := (.leaf ⟨((3451, 680, 3332), (3032,
    -2765, -2576), (1540, 3920, -2395)), 4, 3, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0319 : BasePool := (.leaf ⟨((-3077, -3400, -1564), (1880,
    -3155, 3160), (-3236, 1400, 3323)), 4, 3, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0320 : BasePool := (.node gPool1p24_pool24_part_0318
    gPool1p24_pool24_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0321 : BasePool := (.leaf ⟨((-2669, -1360, -3808),
    (2992, 2405, -2956), (2720, -3980, -485)), 4, 3, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0322 : BasePool := (.leaf ⟨((-1115, -2992, 3644),
    (3920, -2669, -992), (2620, 2720, 3035)), 4, 5, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0323 : BasePool := (.node gPool1p24_pool24_part_0321
    gPool1p24_pool24_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0324 : BasePool := (.node gPool1p24_pool24_part_0320
    gPool1p24_pool24_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0325 : BasePool := (.leaf ⟨((-2555, -484,
    4088), (3620, -2555, 1960), (1960, 4088, 1709)), 4, 5, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0326 : BasePool := (.leaf ⟨((-955, -4520, -1460),
    (4280, -173, -2264), (2060, -1736, 4027)), 4, 5, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0327 : BasePool := (.node gPool1p24_pool24_part_0325
    gPool1p24_pool24_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0328 : BasePool := (.leaf ⟨((845, -1640, 4480),
    (-2600, -3973, -964), (4000, -2236, -1573)), 4, 5, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0329 : BasePool := (.leaf ⟨((355, -2740, 3980), (4060,
    2333, 1244), (-2620, 3244, 2467)), 4, 5, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0330 : BasePool := (.node gPool1p24_pool24_part_0328
    gPool1p24_pool24_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0331 : BasePool := (.node gPool1p24_pool24_part_0327
    gPool1p24_pool24_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0332 : BasePool := (.node gPool1p24_pool24_part_0324
    gPool1p24_pool24_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0333 : BasePool := (.leaf ⟨((-635,
    -4312, -2116), (1880, 1741, -4112), (4420, -1360, 1445)), 4, 5, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0334 : BasePool := (.leaf ⟨((-2405,
    -4000, -1300), (1760, 403, -4496), (3820, -2704, 1253)), 4, 5, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0335 : BasePool := (.node gPool1p24_pool24_part_0333
    gPool1p24_pool24_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0336 : BasePool := (.leaf ⟨((2405,
    4204, -128), (3820, -2245, -1960), (-1760, 872, -4429)), 4, 5, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0337 : BasePool := (.leaf ⟨((3245, 1720,
    3160), (-3160, 3397, 1396), (-1720, -2996, 3397)), 4, 5, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0338 : BasePool := (.node gPool1p24_pool24_part_0336
    gPool1p24_pool24_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0339 : BasePool := (.node gPool1p24_pool24_part_0335
    gPool1p24_pool24_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0340 : BasePool := (.leaf ⟨((4835, -308, -44), (220,
    3869,
    -2908), (220, 2900, 3875)), 4, 5, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0341 : BasePool := (.leaf ⟨((605,
    -3020, -3740), (4580, 1507, -476), (1460, -3476, 3043)), 4, 6, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0342 : BasePool := (.node gPool1p24_pool24_part_0340
    gPool1p24_pool24_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0343 : BasePool := (.leaf ⟨((-1075,
    -968, 4624), (3400, -3451, 68), (3280, 3260, 1445)), 4, 6, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0344 : BasePool := (.leaf ⟨((-635, 824,
    -4732), (1880, 4435, 520), (4420, -1768, -901)), 4, 6, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0345 : BasePool := (.node gPool1p24_pool24_part_0343
    gPool1p24_pool24_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0346 : BasePool := (.node gPool1p24_pool24_part_0342
    gPool1p24_pool24_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0347 : BasePool := (.node gPool1p24_pool24_part_0339
    gPool1p24_pool24_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0348 : BasePool := (.node gPool1p24_pool24_part_0332
    gPool1p24_pool24_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0349 : BasePool := (.leaf ⟨((2765, -1808, 3544), (-880,
    3931, 2692), (-3880, -2180, 1915)), 4, 6, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0350 : BasePool := (.leaf ⟨((-1445, -1564, 4352), (-4580,
    1115, -1120), (-640, -4448, -1811)), 4, 6, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0351 : BasePool := (.node gPool1p24_pool24_part_0349
    gPool1p24_pool24_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0352 : BasePool := (.leaf ⟨((-3365, -868, -3376), (-1180,
    4699, -32), (3280, 800, -3475)), 4, 6, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0353 : BasePool := (.leaf ⟨((-1955, 572, -4396), (-340,
    4771, 772), (4420, 620, -1885)), 4, 6, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0354 : BasePool := (.node gPool1p24_pool24_part_0352
    gPool1p24_pool24_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0355 : BasePool := (.node gPool1p24_pool24_part_0351
    gPool1p24_pool24_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0356 : BasePool := (.leaf ⟨((1955, 1012, -4316), (-3740,
    2909, -1012), (2380, 3740, 1955)), 4, 6, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0357 : BasePool := (.leaf ⟨((-1955, -2380, -3740), (-340,
    -3995, 2720), (-4420, 1360, 1445)), 3, 0, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0358 : BasePool := (.node gPool1p24_pool24_part_0356
    gPool1p24_pool24_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0359 : BasePool := (.leaf ⟨((-703, 3610, 3154), (4750,
    95,
    950), (646, 3230, -3553)), 4, 3, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0360 : BasePool := (.leaf ⟨((-3485, 476, -3332), (2380,
    -3043, -2924), (-2380, -3740, 1955)), 3, 5, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0361 : BasePool := (.node gPool1p24_pool24_part_0359
    gPool1p24_pool24_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0362 : BasePool := (.node gPool1p24_pool24_part_0358
    gPool1p24_pool24_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0363 : BasePool := (.node gPool1p24_pool24_part_0355
    gPool1p24_pool24_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0364 : BasePool := (.leaf ⟨((-95, 4370, -2090), (4826,
    -95,
    -418), (-418, -2090, -4351)), 3, 3, 8,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0365 : BasePool := (.leaf ⟨((2945, 1102, 3686), (-2090,
    -3439, 2698), (3230, -3230, -1615)), 3, 5, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0366 : BasePool := (.node gPool1p24_pool24_part_0364
    gPool1p24_pool24_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0367 : BasePool := (.leaf ⟨((95, -950, 4750), (-4370,
    2033,
    494), (-2090, -4294, -817)), 4, 5, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0368 : BasePool := (.leaf ⟨((-4165, -2380, -680), (884,
    -187, -4760), (2312, -4216, 595)), 2, 4, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0369 : BasePool := (.node gPool1p24_pool24_part_0367
    gPool1p24_pool24_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0370 : BasePool := (.node gPool1p24_pool24_part_0366
    gPool1p24_pool24_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0371 : BasePool := (.leaf ⟨((-3485, -476, 3332), (-2380,
    -3043, -2924), (2380, -3740, 1955)), 2, 5, 0,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0372 : BasePool := (.leaf ⟨((-1955, 2380, 3740), (340,
    -3995, 2720), (4420, 1360, 1445)), 2, 0, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0373 : BasePool := (.node gPool1p24_pool24_part_0371
    gPool1p24_pool24_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0374 : BasePool := (.leaf ⟨((2033, -494, 4370), (-4294,
    817,
    2090), (-950, -4750, -95)), 3, 4, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0375 : BasePool := (.leaf ⟨((-1445, 1564, 4352), (3740,
    3077, 136), (-2720, 3400, -2125)), 2, 5, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0376 : BasePool := (.node gPool1p24_pool24_part_0374
    gPool1p24_pool24_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0377 : BasePool := (.node gPool1p24_pool24_part_0373
    gPool1p24_pool24_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0378 : BasePool := (.node gPool1p24_pool24_part_0370
    gPool1p24_pool24_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0379 : BasePool := (.node gPool1p24_pool24_part_0363
    gPool1p24_pool24_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0380 : BasePool := (.node gPool1p24_pool24_part_0348
    gPool1p24_pool24_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0381 : BasePool := (.node gPool1p24_pool24_part_0317
    gPool1p24_pool24_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0382 : BasePool := (.leaf ⟨((3995, -1904, -1972), (-1360,
    -4403, 1496),
    (-2380, -680, -4165)), 3, 5, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0383 : BasePool := (.leaf ⟨((3857, -950, 2774), (-190,
    -4655, -1330), (2926,
    950, -3743)), 3, 3, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0384 : BasePool := (.node gPool1p24_pool24_part_0382
    gPool1p24_pool24_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0385 : BasePool := (.leaf ⟨((3995, 1904, 1972), (1360,
    -4403, 1496), (2380,
    -680, -4165)), 2, 5, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0386 : BasePool := (.leaf ⟨((1955, -4148, -1564), (-4420,
    -1955, -340), (-340, 1564,
    -4573)), 3, 5, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0387 : BasePool := (.node gPool1p24_pool24_part_0385
    gPool1p24_pool24_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0388 : BasePool := (.node gPool1p24_pool24_part_0384
    gPool1p24_pool24_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0389 : BasePool := (.leaf ⟨((1955, 340, 4420), (-4420,
    -221,
    1972), (340,
    -4828, 221)), 4, 5, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0390 : BasePool := (.leaf ⟨((-3077, -3740, 136), (-1564,
    1445, 4352), (-3400, 2720,
    -2125)), 1, 3, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0391 : BasePool := (.node gPool1p24_pool24_part_0389
    gPool1p24_pool24_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0392 : BasePool := (.leaf ⟨((-2125, 3400, 2720), (-136,
    -3077, 3740), (4352, 1564,
    1445)), 3, 4, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0393 : BasePool := (.leaf ⟨((-95, 950, -4750), (-3230,
    -3553, -646), (-3610, 3154, 703)), 4,
    6, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0394 : BasePool := (.node gPool1p24_pool24_part_0392
    gPool1p24_pool24_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0395 : BasePool := (.node gPool1p24_pool24_part_0391
    gPool1p24_pool24_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0396 : BasePool := (.node gPool1p24_pool24_part_0388
    gPool1p24_pool24_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0397 : BasePool := (.leaf ⟨((595, 4600, -1400), (-3400,
    -595, -3400), (-3400,
    1400, 3155)), 1, 0, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0398 : BasePool := (.leaf ⟨((-3105, -3390, 1530), (1230,
    945, 4590), (-3510, 3330,
    255)), 0, 0, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0399 : BasePool := (.node gPool1p24_pool24_part_0397
    gPool1p24_pool24_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0400 : BasePool := (.leaf ⟨((1935, -3930, -2070), (-4170,
    -2385, 630), (-1530, 1530,
    -4335)), 0, 0, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0401 : BasePool := (.leaf ⟨((-4315, -2020, -880), (2180,
    -4195, -1060), (-320, -1340,
    4645)), 1, 0, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0402 : BasePool := (.node gPool1p24_pool24_part_0400
    gPool1p24_pool24_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0403 : BasePool := (.node gPool1p24_pool24_part_0399
    gPool1p24_pool24_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0404 : BasePool := (.leaf ⟨((955, 4280, -2060), (3880,
    -1915, -2180),
    (-2740, -1220, -3805)), 3, 0, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0405 : BasePool := (.leaf ⟨((-63, -4710, 1134), (-2466,
    -945, -4062),
    (4170, -630, -2385)), 0, 3, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0406 : BasePool := (.node gPool1p24_pool24_part_0404
    gPool1p24_pool24_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0407 : BasePool := (.leaf ⟨((2097, -3846, 2070), (990,
    2655,
    3930),
    (-4254, -1278, 1935)), 0, 4, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0408 : BasePool := (.leaf ⟨((3951, 282, -2790), (-2718,
    -801, -3930), (-690,
    4770, -495)), 0, 4, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0409 : BasePool := (.node gPool1p24_pool24_part_0407
    gPool1p24_pool24_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0410 : BasePool := (.node gPool1p24_pool24_part_0406
    gPool1p24_pool24_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0411 : BasePool := (.node gPool1p24_pool24_part_0403
    gPool1p24_pool24_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0412 : BasePool := (.node gPool1p24_pool24_part_0396
    gPool1p24_pool24_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0413 : BasePool := (.leaf ⟨((-495, -3414, -3402),
    (-4590, 1377, -714), (1470, 3150, -3375)), 0, 5, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0414 : BasePool := (.leaf ⟨((255, -3978, -2754), (3330,
    2145, -2790), (3510, -1746, 2847)), 0, 5, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0415 : BasePool := (.node gPool1p24_pool24_part_0413
    gPool1p24_pool24_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0416 : BasePool := (.leaf ⟨((-3475, 2720, 2000), (800,
    -2125, 4280), (3280, 3400, 1075)), 1, 0, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0417 : BasePool := (.leaf ⟨((1925, 4220, 1400), (4100,
    -2275,
    1220), (1720, 700, -4475)), 1, 0, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0418 : BasePool := (.node gPool1p24_pool24_part_0416
    gPool1p24_pool24_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0419 : BasePool := (.node gPool1p24_pool24_part_0415
    gPool1p24_pool24_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0420 : BasePool := (.leaf ⟨((-1445, -2720, -3740),
    (-880, -3685, 3020), (-4540, 1580, 605)), 1, 0, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0421 : BasePool := (.leaf ⟨((-2245, 4280, 340), (-1880,
    -635, -4420), (-3860, -2180, 1955)), 2, 0, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0422 : BasePool := (.node gPool1p24_pool24_part_0420
    gPool1p24_pool24_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0423 : BasePool := (.leaf ⟨((-1915, -1220, 4280),
    (-2180, -3805, -2060), (3880, -2740, 955)), 3, 0, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0424 : BasePool := (.leaf ⟨((1115, 1120, 4580), (-3920,
    -2395, 1540), (2620, -4060, 355)), 3, 0, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0425 : BasePool := (.node gPool1p24_pool24_part_0423
    gPool1p24_pool24_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0426 : BasePool := (.node gPool1p24_pool24_part_0422
    gPool1p24_pool24_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0427 : BasePool := (.node gPool1p24_pool24_part_0419
    gPool1p24_pool24_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0428 : BasePool := (.leaf ⟨((605,
    -1460, 4580), (-4660, 955, 920), (-1180, -4520, -1285)), 3, 0, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0429 : BasePool := (.leaf ⟨((-1915, -1220,
    -4280), (-2180, -3805, 2060), (-3880, 2740, 955)), 4, 0, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0430 : BasePool := (.node gPool1p24_pool24_part_0428
    gPool1p24_pool24_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0431 : BasePool := (.leaf ⟨((-955, -1460,
    -4520), (-4660, -605, 1180), (-920, 4580, -1285)), 4, 0, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0432 : BasePool := (.leaf ⟨((3105, -2070,
    -3090), (2418, -1935, 3726), (-2826, -3930, -207)), 0, 3, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0433 : BasePool := (.node gPool1p24_pool24_part_0431
    gPool1p24_pool24_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0434 : BasePool := (.node gPool1p24_pool24_part_0430
    gPool1p24_pool24_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0435 : BasePool := (.leaf ⟨((1905, 630, 4410), (-2142,
    4335,
    306), (-3906, -2070, 1983)), 0, 3, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0436 : BasePool := (.leaf ⟨((-3519, 2142, 2550), (2742,
    3969, 450), (-1890, 1770, -4095)), 0, 4, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0437 : BasePool := (.node gPool1p24_pool24_part_0435
    gPool1p24_pool24_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0438 : BasePool := (.leaf ⟨((-927, 2286, 4170), (2550,
    3825,
    -1530), (-4014, 1902, -1935)), 0, 4, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0439 : BasePool := (.leaf ⟨((3105, 3090, 2070), (-1530,
    3519, -2958), (-3390, 1242, 3231)), 0, 5, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0440 : BasePool := (.node gPool1p24_pool24_part_0438
    gPool1p24_pool24_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0441 : BasePool := (.node gPool1p24_pool24_part_0437
    gPool1p24_pool24_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0442 : BasePool := (.node gPool1p24_pool24_part_0434
    gPool1p24_pool24_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0443 : BasePool := (.node gPool1p24_pool24_part_0427
    gPool1p24_pool24_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0444 : BasePool := (.node gPool1p24_pool24_part_0412
    gPool1p24_pool24_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0445 : BasePool := (.leaf ⟨((-1215, -198, 4686), (-3630,
    3105, -810), (-2970, -3714,
    -927)), 0, 5, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0446 : BasePool := (.leaf ⟨((-1215, 198, -4686), (3630,
    3105, -810), (2970, -3714, -927)),
    0, 5, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0447 : BasePool := (.node gPool1p24_pool24_part_0445
    gPool1p24_pool24_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0448 : BasePool := (.leaf ⟨((4545, -1470, -810), (810,
    3969,
    -2658), (1470, 2358, 3969)),
    0, 5, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0449 : BasePool := (.leaf ⟨((-2655, 4050, -150), (-3930,
    -2529, 1278), (990, 822, 4671)), 0, 5, 10,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0450 : BasePool := (.node gPool1p24_pool24_part_0448
    gPool1p24_pool24_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0451 : BasePool := (.node gPool1p24_pool24_part_0447
    gPool1p24_pool24_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0452 : BasePool := (.leaf ⟨((3105, -810, -3630), (-1230,
    4239, -1998), (3510, 2202, 2511)),
    0, 5, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0453 : BasePool := (.leaf ⟨((2415, -4158, -594), (-2970,
    -2175, 3150), (-2970, -1206, -3633)), 0,
    5, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0454 : BasePool := (.node gPool1p24_pool24_part_0452
    gPool1p24_pool24_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0455 : BasePool := (.leaf ⟨((-2245, 4280, -340), (-1880,
    -635, 4420), (3860, 2180, 1955)), 1,
    0, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0456 : BasePool := (.leaf ⟨((-2125, -1720, -4000), (3400,
    2125, -2720), (2720, -4000, 275)), 1, 0, 17,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0457 : BasePool := (.node gPool1p24_pool24_part_0455
    gPool1p24_pool24_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0458 : BasePool := (.node gPool1p24_pool24_part_0454
    gPool1p24_pool24_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0459 : BasePool := (.node gPool1p24_pool24_part_0451
    gPool1p24_pool24_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0460 : BasePool := (.leaf ⟨((-635, -1880, -4420), (4280,
    -2245, 340), (-2180, -3860,
    1955)), 2, 0, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0461 : BasePool := (.leaf ⟨((2395, -3920, -1540), (1120,
    -1115, 4580), (-4060, -2620,
    355)), 2, 0, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0462 : BasePool := (.node gPool1p24_pool24_part_0460
    gPool1p24_pool24_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0463 : BasePool := (.leaf ⟨((355, 4060, -2620), (1540,
    2395,
    3920), (4580, -1120,
    -1115)), 2, 0, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0464 : BasePool := (.leaf ⟨((3155, 3560, -920), (3160,
    -3245, -1720), (-1880, 520, -4435)),
    2, 0, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0465 : BasePool := (.node gPool1p24_pool24_part_0463
    gPool1p24_pool24_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0466 : BasePool := (.node gPool1p24_pool24_part_0462
    gPool1p24_pool24_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0467 : BasePool := (.leaf ⟨((2555, 2840, 2980), (1960,
    2245,
    -3820), (-3620, 3220,
    35)), 2, 0, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0468 : BasePool := (.leaf ⟨((3995, 2240, -1580), (1360,
    805,
    4580), (2380, -4220, 35)), 2, 0,
    18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0469 : BasePool := (.node gPool1p24_pool24_part_0467
    gPool1p24_pool24_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0470 : BasePool := (.leaf ⟨((-2725, 220, -4000), (-2300,
    3875, 1780), (3280, 2900, -2075)), 3,
    0, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0471 : BasePool := (.leaf ⟨((-925, -3500, -3220), (-3220,
    2875, -2200), (3500, 1720, -2875)), 3, 0,
    15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0472 : BasePool := (.node gPool1p24_pool24_part_0470
    gPool1p24_pool24_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0473 : BasePool := (.node gPool1p24_pool24_part_0469
    gPool1p24_pool24_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0474 : BasePool := (.node gPool1p24_pool24_part_0466
    gPool1p24_pool24_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0475 : BasePool := (.node gPool1p24_pool24_part_0459
    gPool1p24_pool24_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0476 : BasePool := (.leaf ⟨((-205, -3560, -3280), (4840,
    -205, -80),
    (-80, -3280, 3565)), 3, 0, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0477 : BasePool := (.leaf ⟨((3995, 1360, 2380), (2560,
    -3355, -2380), (980,
    3220, -3485)), 4, 0, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0478 : BasePool := (.node gPool1p24_pool24_part_0476
    gPool1p24_pool24_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0479 : BasePool := (.leaf ⟨((-2245, -4280, 340), (1880,
    -635, 4420), (-3860,
    2180, 1955)), 4, 0, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0480 : BasePool := (.leaf ⟨((605, -4580, -1460), (-1180,
    1285, -4520), (4660, 920,
    -955)), 4, 0, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0481 : BasePool := (.node gPool1p24_pool24_part_0479
    gPool1p24_pool24_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0482 : BasePool := (.node gPool1p24_pool24_part_0478
    gPool1p24_pool24_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0483 : BasePool := (.leaf ⟨((955, -2740, -3880), (-2060,
    -3805, 2180),
    (-4280, 1220, -1915)), 4, 0, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0484 : BasePool := (.leaf ⟨((2817, -3930, -306), (3006,
    2385, -2958), (2550,
    1530, 3825)), 0, 3, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0485 : BasePool := (.node gPool1p24_pool24_part_0483
    gPool1p24_pool24_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0486 : BasePool := (.leaf ⟨((-4335, 1530, 1530), (-738,
    2175, -4266), (-2034,
    -4050, -1713)), 0, 3, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0487 : BasePool := (.leaf ⟨((3951, 2790, 282), (690,
    -495,
    -4770), (-2718, 3930,
    -801)), 0, 3, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0488 : BasePool := (.node gPool1p24_pool24_part_0486
    gPool1p24_pool24_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0489 : BasePool := (.node gPool1p24_pool24_part_0485
    gPool1p24_pool24_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0490 : BasePool := (.node gPool1p24_pool24_part_0482
    gPool1p24_pool24_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0491 : BasePool := (.leaf ⟨((3375, -1470, -3150), (3402,
    495,
    3414), (-714, -4590, 1377)), 0, 3, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0492 : BasePool := (.leaf ⟨((-2817, 3006, 2550), (-3930,
    -2385,
    -1530), (306, -2958, 3825)), 0, 4, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0493 : BasePool := (.node gPool1p24_pool24_part_0491
    gPool1p24_pool24_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0494 : BasePool := (.leaf ⟨((-81, -4842, -150), (-2658,
    -81,
    4050), (-4050, 150, -2655)), 0, 4, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0495 : BasePool := (.leaf ⟨((-4095, -2550, -450), (-1170,
    1071, 4578),
    (-2310, 3978, -1521)), 0, 5, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0496 : BasePool := (.node gPool1p24_pool24_part_0494
    gPool1p24_pool24_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0497 : BasePool := (.node gPool1p24_pool24_part_0493
    gPool1p24_pool24_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0498 : BasePool := (.leaf ⟨((255, -3978, -2754), (4770,
    -255, 810), (-810, -2754, 3903)), 0, 5, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0499 : BasePool := (.leaf ⟨((4545, -1530, -690), (-690,
    -3519,
    3258), (-1530, -2958, -3519)), 0, 5, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0500 : BasePool := (.node gPool1p24_pool24_part_0498
    gPool1p24_pool24_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0501 : BasePool := (.leaf ⟨((3105, 2418, -2826), (2070,
    1935, 3930), (3090, -3726, 207)), 0, 5, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0502 : BasePool := (.leaf ⟨((945, -1770, -4410), (-3330,
    2961,
    -1902), (3390, 3402, -639)), 0, 5, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0503 : BasePool := (.node gPool1p24_pool24_part_0501
    gPool1p24_pool24_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0504 : BasePool := (.node gPool1p24_pool24_part_0500
    gPool1p24_pool24_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0505 : BasePool := (.node gPool1p24_pool24_part_0497
    gPool1p24_pool24_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0506 : BasePool := (.node gPool1p24_pool24_part_0490
    gPool1p24_pool24_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0507 : BasePool := (.node gPool1p24_pool24_part_0475
    gPool1p24_pool24_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0508 : BasePool := (.node gPool1p24_pool24_part_0444
    gPool1p24_pool24_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0509 : BasePool := (.node gPool1p24_pool24_part_0381
    gPool1p24_pool24_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24_part_0510 : BasePool := (.node gPool1p24_pool24_part_0254
    gPool1p24_pool24_part_0509)

/-- Generated certificate root. -/
noncomputable def pool24 : BasePool := gPool1p24_pool24_part_0510

theorem pool24_ok : poolValid 17 19 dirs17 dirs19 pool24 = true := by
  decide +kernel

end Sun273568.Quad.Geo1
