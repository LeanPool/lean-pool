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
noncomputable abbrev gPool1p24_pool24Part0000 : BasePool := (.leaf ⟨((-1215, 2970, -3630), (-4686,
    -927, 810), (-198, 3714, 3105)), 0, 4, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0001 : BasePool := (.leaf ⟨((945, 2466, -4062), (-4710,
    -63,
    -1134), (-630, 4170, 2385)), 0, 5, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0002 : BasePool := (.node gPool1p24_pool24Part0000
    gPool1p24_pool24Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0003 : BasePool := (.leaf ⟨((945, -2466, 4062), (4710,
    -63,
    -1134), (630, 4170, 2385)), 0, 5, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0004 : BasePool := (.leaf ⟨((3105, -3090, -2070), (1530,
    3519, -2958),
    (3390, 1242, 3231)), 0, 5, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0005 : BasePool := (.node gPool1p24_pool24Part0003
    gPool1p24_pool24Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0006 : BasePool := (.node gPool1p24_pool24Part0002
    gPool1p24_pool24Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0007 : BasePool := (.leaf ⟨((-1935, 1902, -4014), (1530,
    -3825, -2550), (-4170, -2286, 927)), 0, 5, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0008 : BasePool := (.leaf ⟨((-2175, 2322, -3654), (-2970,
    2175, 3150), (3150, 3654, 447)), 0, 5, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0009 : BasePool := (.node gPool1p24_pool24Part0007
    gPool1p24_pool24Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0010 : BasePool := (.leaf ⟨((2415, 4158, 594), (2970,
    -2175, 3150), (2970, -1206, -3633)), 0, 5, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0011 : BasePool := (.leaf ⟨((3105, 810, 3630), (1230,
    4239,
    -1998), (-3510, 2202, 2511)), 0, 5, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0012 : BasePool := (.node gPool1p24_pool24Part0010
    gPool1p24_pool24Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0013 : BasePool := (.node gPool1p24_pool24Part0009
    gPool1p24_pool24Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0014 : BasePool := (.node gPool1p24_pool24Part0006
    gPool1p24_pool24Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0015 : BasePool := (.leaf ⟨((-2655, -4050,
    150), (3930, -2529, 1278), (-990, 822, 4671)), 0, 5, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0016 : BasePool := (.leaf ⟨((2655, 990, -3930),
    (-150, -4671, -1278), (-4050, 822, -2529)), 0, 5, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0017 : BasePool := (.node gPool1p24_pool24Part0015
    gPool1p24_pool24Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0018 : BasePool := (.leaf ⟨((-495, -690,
    4770), (-2790, 3951, 282), (-3930, -2718, -801)), 0, 6, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0019 : BasePool := (.leaf ⟨((-2145, 990, 4230),
    (-4230, -1551, -1782), (990, -4482, 1551)), 0, 6, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0020 : BasePool := (.node gPool1p24_pool24Part0018
    gPool1p24_pool24Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0021 : BasePool := (.node gPool1p24_pool24Part0017
    gPool1p24_pool24Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0022 : BasePool := (.leaf ⟨((-495, 4554,
    1578), (-690, 1503, -4554), (-4770, -690, 495)), 0, 6, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0023 : BasePool := (.leaf ⟨((-2655, 1278, 3846),
    (3930, 1935, 2070), (-990, 4254, -2097)), 0, 6, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0024 : BasePool := (.node gPool1p24_pool24Part0022
    gPool1p24_pool24Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0025 : BasePool := (.leaf ⟨((4545, 810, 1470),
    (1470, -3969, -2358), (810, 2658, -3969)), 0, 6, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0026 : BasePool := (.leaf ⟨((635, 2180, -4280), (4420,
    -1955, -340), (-1880, -3860, -2245)), 2, 0, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0027 : BasePool := (.node gPool1p24_pool24Part0025
    gPool1p24_pool24Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0028 : BasePool := (.node gPool1p24_pool24Part0024
    gPool1p24_pool24Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0029 : BasePool := (.node gPool1p24_pool24Part0021
    gPool1p24_pool24Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0030 : BasePool := (.node gPool1p24_pool24Part0014
    gPool1p24_pool24Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0031 : BasePool := (.leaf ⟨((-1915, 1220, -4280), (2180,
    -3805, -2060), (-3880, -2740, 955)), 2, 0, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0032 : BasePool := (.leaf ⟨((605, 1460, -4580), (4660,
    955,
    920), (1180, -4520, -1285)), 2, 0, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0033 : BasePool := (.node gPool1p24_pool24Part0031
    gPool1p24_pool24Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0034 : BasePool := (.leaf ⟨((-925, 3500, 3220), (3220,
    2875,
    -2200), (-3500, 1720, -2875)), 2, 0, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0035 : BasePool := (.leaf ⟨((-845, 4000, 2600), (4000,
    -845,
    2600), (2600, 2600, -3155)), 2, 0, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0036 : BasePool := (.node gPool1p24_pool24Part0034
    gPool1p24_pool24Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0037 : BasePool := (.node gPool1p24_pool24Part0033
    gPool1p24_pool24Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0038 : BasePool := (.leaf ⟨((-2405, -620, 4160), (3980,
    -1885, 2020), (1360, 4420, 1445)), 2, 0, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0039 : BasePool := (.leaf ⟨((-1445, 3280, 3260), (2720,
    3365, -2180), (-3740, 1180, -2845)), 2, 0, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0040 : BasePool := (.node gPool1p24_pool24Part0038
    gPool1p24_pool24Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0041 : BasePool := (.leaf ⟨((-3475, -2720, -2000), (-800,
    -2125, 4280), (-3280, 3400, 1075)), 4, 0, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0042 : BasePool := (.leaf ⟨((1445, 4420, 1360), (2020,
    -1885, 3980), (4160, -620, -2405)), 4, 0, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0043 : BasePool := (.node gPool1p24_pool24Part0041
    gPool1p24_pool24Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0044 : BasePool := (.node gPool1p24_pool24Part0040
    gPool1p24_pool24Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0045 : BasePool := (.node gPool1p24_pool24Part0037
    gPool1p24_pool24Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0046 : BasePool := (.leaf ⟨((-595, -680, -4760), (3880,
    2765, -880), (2840, -3920, 205)), 4,
    0, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0047 : BasePool := (.leaf ⟨((-1647, 3630, -2754), (-4554,
    -1215, 1122), (150, 2970, 3825)), 0, 3, 1,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0048 : BasePool := (.node gPool1p24_pool24Part0046
    gPool1p24_pool24Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0049 : BasePool := (.leaf ⟨((2817, -2550, -3006), (-306,
    -3825, 2958), (-3930, -1530, -2385)), 0, 3,
    2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0050 : BasePool := (.leaf ⟨((3969, 1470, 2358), (810,
    -4545,
    1470), (2658, -810, -3969)), 0, 3, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0051 : BasePool := (.node gPool1p24_pool24Part0049
    gPool1p24_pool24Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0052 : BasePool := (.node gPool1p24_pool24Part0048
    gPool1p24_pool24Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0053 : BasePool := (.leaf ⟨((-1935, -4170, -1530),
    (-4014,
    927, 2550), (-1902, 2286, -3825)), 0, 4,
    4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0054 : BasePool := (.leaf ⟨((-495, -2790, -3930), (4386,
    1377, -1530), (1998, -3714, 2385)), 0, 4, 11,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0055 : BasePool := (.node gPool1p24_pool24Part0053
    gPool1p24_pool24Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0056 : BasePool := (.leaf ⟨((-4671, 378, -1230), (1122,
    -1071, -4590), (-630, -4710, 945)), 0, 4,
    12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0057 : BasePool := (.leaf ⟨((1713, -2034, -4050), (1530,
    4335, -1530), (4266, -738, 2175)), 0, 4, 15,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0058 : BasePool := (.node gPool1p24_pool24Part0056
    gPool1p24_pool24Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0059 : BasePool := (.node gPool1p24_pool24Part0055
    gPool1p24_pool24Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0060 : BasePool := (.node gPool1p24_pool24Part0052
    gPool1p24_pool24Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0061 : BasePool := (.node gPool1p24_pool24Part0045
    gPool1p24_pool24Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0062 : BasePool := (.node gPool1p24_pool24Part0030
    gPool1p24_pool24Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0063 : BasePool := (.leaf ⟨((4545, 1530, 690), (690,
    -3519,
    3258),
    (1530, -2958, -3519)), 0, 5, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0064 : BasePool := (.leaf ⟨((2655, -990, 3930), (150,
    -4671,
    -1278), (4050,
    822, -2529)), 0, 5, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0065 : BasePool := (.node gPool1p24_pool24Part0063
    gPool1p24_pool24Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0066 : BasePool := (.leaf ⟨((-945, -3330, -3390), (-1770,
    -2961, 3402),
    (-4410, 1902, -639)), 0, 5, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0067 : BasePool := (.leaf ⟨((2175, 4266, 738), (-4050,
    1713,
    2034), (1530,
    -1530, 4335)), 0, 5, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0068 : BasePool := (.node gPool1p24_pool24Part0066
    gPool1p24_pool24Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0069 : BasePool := (.node gPool1p24_pool24Part0065
    gPool1p24_pool24Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0070 : BasePool := (.leaf ⟨((4575, -954, 1278), (-450,
    -4497,
    -1746), (1530, 1530, -4335)), 0, 5, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0071 : BasePool := (.leaf ⟨((-945, 3330, 3390), (1770,
    -2961, 3402),
    (4410, 1902, -639)), 0, 5, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0072 : BasePool := (.node gPool1p24_pool24Part0070
    gPool1p24_pool24Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0073 : BasePool := (.leaf ⟨((-4335, -1746, -1278),
    (-1530,
    4497,
    -954), (1530, -450, -4575)), 0, 5, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0074 : BasePool := (.leaf ⟨((4305, -594, 2142), (810,
    4767,
    -306),
    (-2070, 630, 4335)), 0, 6, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0075 : BasePool := (.node gPool1p24_pool24Part0073
    gPool1p24_pool24Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0076 : BasePool := (.node gPool1p24_pool24Part0072
    gPool1p24_pool24Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0077 : BasePool := (.node gPool1p24_pool24Part0069
    gPool1p24_pool24Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0078 : BasePool := (.leaf ⟨((-4095, -2550, 450),
    (-1170, 1071, -4578), (2310, -3978, -1521)), 0, 6, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0079 : BasePool := (.leaf ⟨((-255, 3510, -3330),
    (4590, -879, -1278), (-1530, -3222, -3279)), 0, 6, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0080 : BasePool := (.node gPool1p24_pool24Part0078
    gPool1p24_pool24Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0081 : BasePool := (.leaf ⟨((595, 2840, 3880),
    (-4760, -205, 880), (680, -3920, 2765)), 3, 0, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0082 : BasePool := (.leaf ⟨((-1925, 1400, 4220), (1720,
    4475, -700), (-4100, 1220, -2275)), 4, 0, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0083 : BasePool := (.node gPool1p24_pool24Part0081
    gPool1p24_pool24Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0084 : BasePool := (.node gPool1p24_pool24Part0080
    gPool1p24_pool24Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0085 : BasePool := (.leaf ⟨((-2875, 1720,
    -3500), (-2200, 2875, 3220), (3220, 3500, -925)), 4, 0, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0086 : BasePool := (.leaf ⟨((-495, 1470, -4590),
    (-3402, -3375, -714), (-3414, 3150, 1377)), 0, 3, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0087 : BasePool := (.node gPool1p24_pool24Part0085
    gPool1p24_pool24Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0088 : BasePool := (.leaf ⟨((-2175, 1530,
    -4050), (738, -4335, -2034), (-4266, -1530, 1713)), 0, 3, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0089 : BasePool := (.leaf ⟨((-3825, 1530,
    -2550), (-1122, 3105, 3546), (2754, 3390, -2097)), 0, 3, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0090 : BasePool := (.node gPool1p24_pool24Part0088
    gPool1p24_pool24Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0091 : BasePool := (.node gPool1p24_pool24Part0087
    gPool1p24_pool24Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0092 : BasePool := (.node gPool1p24_pool24Part0084
    gPool1p24_pool24Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0093 : BasePool := (.node gPool1p24_pool24Part0077
    gPool1p24_pool24Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0094 : BasePool := (.leaf ⟨((1071, -2310, 4122), (-4590,
    495, 1470), (-1122, -4230, -2079)), 0, 3, 18,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0095 : BasePool := (.leaf ⟨((-4575, 450, -1530), (-1494,
    417, 4590), (558, 4806, -255)), 0, 4, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0096 : BasePool := (.node gPool1p24_pool24Part0094
    gPool1p24_pool24Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0097 : BasePool := (.leaf ⟨((-495, -4590, -1470), (-3414,
    1377, -3150), (3402, 714, -3375)), 0, 4, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0098 : BasePool := (.leaf ⟨((-2175, -3150, -2970), (1206,
    -3633, 2970), (-4158, 594, 2415)), 0, 4, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0099 : BasePool := (.node gPool1p24_pool24Part0097
    gPool1p24_pool24Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0100 : BasePool := (.node gPool1p24_pool24Part0096
    gPool1p24_pool24Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0101 : BasePool := (.leaf ⟨((1905, 4410, 630), (-3906,
    1983,
    -2070), (-2142, 306, 4335)), 0, 4, 15,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0102 : BasePool := (.leaf ⟨((255, 3978, 2754), (-4770,
    -255,
    810), (810, -2754, 3903)), 0, 5, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0103 : BasePool := (.node gPool1p24_pool24Part0101
    gPool1p24_pool24Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0104 : BasePool := (.leaf ⟨((-101, 340, -4832), (-2732,
    -3995, -224), (-4000, 2720, 275)), 1, 3, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0105 : BasePool := (.leaf ⟨((-1979, 3400, -2828), (1928,
    -2125, -3904), (-3980, -2720, -485)), 1, 3, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0106 : BasePool := (.node gPool1p24_pool24Part0104
    gPool1p24_pool24Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0107 : BasePool := (.node gPool1p24_pool24Part0103
    gPool1p24_pool24Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0108 : BasePool := (.node gPool1p24_pool24Part0100
    gPool1p24_pool24Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0109 : BasePool := (.leaf ⟨((3355, 3220, 1360), (3476,
    -2875, -1768), (-368, 2200, -4301)),
    1, 3, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0110 : BasePool := (.leaf ⟨((-1811, 1120, -4352), (4448,
    1115, -1564), (640, -4580, -1445)), 1, 3,
    4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0111 : BasePool := (.node gPool1p24_pool24Part0109
    gPool1p24_pool24Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0112 : BasePool := (.leaf ⟨((-3451, -3400, 68), (968,
    -1075,
    -4624), (3260, -3280, 1445)), 1, 3,
    4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0113 : BasePool := (.leaf ⟨((3973, -1640, 2236), (2600,
    845,
    -4000), (964, 4480, 1573)), 1, 3, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0114 : BasePool := (.node gPool1p24_pool24Part0112
    gPool1p24_pool24Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0115 : BasePool := (.node gPool1p24_pool24Part0111
    gPool1p24_pool24Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0116 : BasePool := (.leaf ⟨((-3131, -200, -3692), (-1192,
    -4525, 1256), (-3500, 1720, 2875)), 1, 3,
    9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0117 : BasePool := (.leaf ⟨((-2011, -4000, -1852),
    (-4352,
    2125, 136), (700, 1720, -4475)), 1, 3, 11,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0118 : BasePool := (.node gPool1p24_pool24Part0116
    gPool1p24_pool24Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0119 : BasePool := (.leaf ⟨((-3707, -2600, -1724), (520,
    -3155, 3640), (-3076, 2600, 2693)), 1, 3,
    14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0120 : BasePool := (.leaf ⟨((733, -1844, 4420), (4156,
    2467,
    340), (-2380, 3740, 1955)), 1, 4, 1,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0121 : BasePool := (.node gPool1p24_pool24Part0119
    gPool1p24_pool24Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0122 : BasePool := (.node gPool1p24_pool24Part0118
    gPool1p24_pool24Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0123 : BasePool := (.node gPool1p24_pool24Part0115
    gPool1p24_pool24Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0124 : BasePool := (.node gPool1p24_pool24Part0108
    gPool1p24_pool24Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0125 : BasePool := (.node gPool1p24_pool24Part0093
    gPool1p24_pool24Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0126 : BasePool := (.node gPool1p24_pool24Part0062
    gPool1p24_pool24Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0127 : BasePool := (.leaf ⟨((-581, -692, -4760), (-140,
    4795, -680), (4808, 56, -595)), 1, 4, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0128 : BasePool := (.leaf ⟨((1445, -1360, -4420), (4048,
    2611, 520),
    (2236, -3848, 1915)), 1, 4, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0129 : BasePool := (.node gPool1p24_pool24Part0127
    gPool1p24_pool24Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0130 : BasePool := (.leaf ⟨((4387, 1684, 1180), (1316,
    -163,
    -4660),
    (-1580, 4540, -605)), 1, 4, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0131 : BasePool := (.leaf ⟨((2963, -1984, -3280), (-3584,
    37, -3260), (1360,
    4420, -1445)), 1, 4, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0132 : BasePool := (.node gPool1p24_pool24Part0130
    gPool1p24_pool24Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0133 : BasePool := (.node gPool1p24_pool24Part0129
    gPool1p24_pool24Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0134 : BasePool := (.leaf ⟨((3155, 3560, 920), (-392,
    1531,
    -4580),
    (-3656, 2908, 1285)), 1, 4, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0135 : BasePool := (.leaf ⟨((-2555, 1720, -3740), (-2840,
    -3923, 136),
    (-2980, 2264, 3077)), 1, 5, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0136 : BasePool := (.node gPool1p24_pool24Part0134
    gPool1p24_pool24Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0137 : BasePool := (.leaf ⟨((-3995, -2516, -1088), (1580,
    -3685,
    2720), (-2240, 1888, 3859)), 1, 5, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0138 : BasePool := (.leaf ⟨((3355, 2560, 2380), (1760,
    1613,
    -4216),
    (-3020, 3784, 187)), 1, 5, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0139 : BasePool := (.node gPool1p24_pool24Part0137
    gPool1p24_pool24Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0140 : BasePool := (.node gPool1p24_pool24Part0136
    gPool1p24_pool24Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0141 : BasePool := (.node gPool1p24_pool24Part0133
    gPool1p24_pool24Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0142 : BasePool := (.leaf ⟨((-605, 3916, 2788),
    (-1180, -2845, 3740), (4660, -212, 1309)), 1, 5, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0143 : BasePool := (.leaf ⟨((2405, -2992, -2956), (1360,
    -2669, 3808), (-3980, -2720, -485)), 1, 5, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0144 : BasePool := (.node gPool1p24_pool24Part0142
    gPool1p24_pool24Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0145 : BasePool := (.leaf ⟨((-595, -3400, -3400),
    (-1640, -3077, 3364), (-4520, 1564, -773)), 1, 5, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0146 : BasePool := (.leaf ⟨((-955, 4520, 1460), (-4280,
    -173, -2264), (-2060, -1736, 4027)), 1, 5, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0147 : BasePool := (.node gPool1p24_pool24Part0145
    gPool1p24_pool24Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0148 : BasePool := (.node gPool1p24_pool24Part0144
    gPool1p24_pool24Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0149 : BasePool := (.leaf ⟨((845, 1640,
    -4480), (2600, -3973, -964), (-4000, -2236, -1573)), 1, 5, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0150 : BasePool := (.leaf ⟨((-2555, 604,
    4072), (2980, -3035, 2320), (2840, 3728, 1229)), 1, 5, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0151 : BasePool := (.node gPool1p24_pool24Part0149
    gPool1p24_pool24Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0152 : BasePool := (.leaf ⟨((-2125, -136,
    4352), (1720, -4475, 700), (4000, 1852, 2011)), 1, 5, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0153 : BasePool := (.leaf ⟨((3995, -1972, 1904),
    (-2740, -2971, 2672), (80, -3280, -3565)), 1, 5, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0154 : BasePool := (.node gPool1p24_pool24Part0152
    gPool1p24_pool24Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0155 : BasePool := (.node gPool1p24_pool24Part0151
    gPool1p24_pool24Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0156 : BasePool := (.node gPool1p24_pool24Part0148
    gPool1p24_pool24Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0157 : BasePool := (.node gPool1p24_pool24Part0141
    gPool1p24_pool24Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0158 : BasePool := (.leaf ⟨((4835, 308, 44), (-220, 3869,
    -2908), (-220, 2900, 3875)), 1, 5, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0159 : BasePool := (.leaf ⟨((1915, 3544, 2692), (-3880,
    2765, -880), (-2180, -1808, 3931)), 1, 5, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0160 : BasePool := (.node gPool1p24_pool24Part0158
    gPool1p24_pool24Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0161 : BasePool := (.leaf ⟨((-635, 4312, 2116), (-1880,
    1741, -4112), (-4420, -1360, 1445)), 1, 5, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0162 : BasePool := (.leaf ⟨((2765, -2896, -2728), (880,
    3685, -3020), (3880, 1228, 2629)), 1, 5, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0163 : BasePool := (.node gPool1p24_pool24Part0161
    gPool1p24_pool24Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0164 : BasePool := (.node gPool1p24_pool24Part0160
    gPool1p24_pool24Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0165 : BasePool := (.leaf ⟨((1445, 668, -4576), (-3740,
    -2651, -1568), (-2720, 4000, -275)), 1, 5,
    17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0166 : BasePool := (.leaf ⟨((-2275, -2548, -3436), (700,
    -4061, 2548), (-4220, 700, 2275)), 1, 6, 6,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0167 : BasePool := (.node gPool1p24_pool24Part0165
    gPool1p24_pool24Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0168 : BasePool := (.leaf ⟨((-605, 1180, 4660), (-1580,
    4387, -1316), (-4540, -1684, -163)), 1, 6,
    11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0169 : BasePool := (.leaf ⟨((1715, -3232, 3176), (-320,
    3301, 3532), (-4520, -1460, 955)), 1, 6, 11,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0170 : BasePool := (.node gPool1p24_pool24Part0168
    gPool1p24_pool24Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0171 : BasePool := (.node gPool1p24_pool24Part0167
    gPool1p24_pool24Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0172 : BasePool := (.node gPool1p24_pool24Part0164
    gPool1p24_pool24Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0173 : BasePool := (.leaf ⟨((-1955, -572, 4396), (340,
    4771,
    772), (-4420, 620,
    -1885)), 1, 6, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0174 : BasePool := (.leaf ⟨((-1979, -2828, -3400),
    (-3980,
    -485, 2720), (-1928, 3904,
    -2125)), 2, 4, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0175 : BasePool := (.node gPool1p24_pool24Part0173
    gPool1p24_pool24Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0176 : BasePool := (.leaf ⟨((1123, 1636, -4420), (-4364,
    2077, -340), (1780, 4060,
    1955)), 2, 4, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0177 : BasePool := (.leaf ⟨((1445, -1360, 4420), (4112,
    -1741, -1880), (2116, 4312, 635)),
    2, 4, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0178 : BasePool := (.node gPool1p24_pool24Part0176
    gPool1p24_pool24Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0179 : BasePool := (.node gPool1p24_pool24Part0175
    gPool1p24_pool24Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0180 : BasePool := (.leaf ⟨((485, -1780, 4480), (3188,
    -3259, -1640), (3616, 3112,
    845)), 2, 4, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0181 : BasePool := (.leaf ⟨((485, 4820, -80), (212, 59,
    4840), (4816, -488, -205)), 2, 4,
    11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0182 : BasePool := (.node gPool1p24_pool24Part0180
    gPool1p24_pool24Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0183 : BasePool := (.leaf ⟨((-667, -4144, -2420), (-3056,
    -1517, 3440), (-3700, 2000, -2405)),
    2, 4, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0184 : BasePool := (.leaf ⟨((3077, 2264, 2980), (-136,
    3923,
    -2840), (-3740, 1720, 2555)), 2, 4,
    17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0185 : BasePool := (.node gPool1p24_pool24Part0183
    gPool1p24_pool24Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0186 : BasePool := (.node gPool1p24_pool24Part0182
    gPool1p24_pool24Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0187 : BasePool := (.node gPool1p24_pool24Part0179
    gPool1p24_pool24Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0188 : BasePool := (.node gPool1p24_pool24Part0172
    gPool1p24_pool24Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0189 : BasePool := (.node gPool1p24_pool24Part0157
    gPool1p24_pool24Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0190 : BasePool := (.leaf ⟨((-3451, 968, -3260), (-3400,
    -1075,
    3280), (-68, 4624, 1445)), 2, 4, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0191 : BasePool := (.leaf ⟨((-1115, -4448, -1564),
    (-1120,
    1811,
    -4352), (4580, -640, -1445)), 2, 5, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0192 : BasePool := (.node gPool1p24_pool24Part0190
    gPool1p24_pool24Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0193 : BasePool := (.leaf ⟨((805, -2588, 4016), (-740,
    -4091,
    -2488), (4720, -200, -1075)), 2, 5, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0194 : BasePool := (.leaf ⟨((1915, -1592, -4156), (-3880,
    1619,
    -2408), (2180, 4280, -635)), 2, 5, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0195 : BasePool := (.node gPool1p24_pool24Part0193
    gPool1p24_pool24Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0196 : BasePool := (.node gPool1p24_pool24Part0192
    gPool1p24_pool24Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0197 : BasePool := (.leaf ⟨((-35, -92, 4844), (-3220,
    -3619, -92), (3620, -3220, -35)), 2, 5, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0198 : BasePool := (.leaf ⟨((-3995, 844, -2608), (2380,
    3355,
    -2560), (1360, -3392, -3181)), 2, 5, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0199 : BasePool := (.node gPool1p24_pool24Part0197
    gPool1p24_pool24Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0200 : BasePool := (.leaf ⟨((-2555, 1720, 3740), (-2840,
    -3923, -136), (2980, -2264, 3077)), 2, 6, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0201 : BasePool := (.leaf ⟨((-1925, 4216, 1412), (-1720,
    -2125,
    4000), (4100, 1088, 2341)), 2, 6, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0202 : BasePool := (.node gPool1p24_pool24Part0200
    gPool1p24_pool24Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0203 : BasePool := (.node gPool1p24_pool24Part0199
    gPool1p24_pool24Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0204 : BasePool := (.node gPool1p24_pool24Part0196
    gPool1p24_pool24Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0205 : BasePool := (.leaf ⟨((-1075, -4624,
    -968), (-3280, 1445, -3260), (3400, -68, -3451)), 2, 6, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0206 : BasePool := (.leaf ⟨((4445, 980, 1660),
    (-1660, 4067, 2044), (-980, -2444, 4067)), 2, 6, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0207 : BasePool := (.node gPool1p24_pool24Part0205
    gPool1p24_pool24Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0208 : BasePool := (.leaf ⟨((3245, 3560, 520),
    (-520, 1157, -4676), (-3560, 3076, 1157)), 2, 6, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0209 : BasePool := (.leaf ⟨((605, 4436, 1852), (-4580,
    -35, 1580), (1460, -1948, 4189)), 2, 6, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0210 : BasePool := (.node gPool1p24_pool24Part0208
    gPool1p24_pool24Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0211 : BasePool := (.node gPool1p24_pool24Part0207
    gPool1p24_pool24Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0212 : BasePool := (.leaf ⟨((-2075, 352, 4364),
    (-4000, 1811, -2048), (-1780, -4480, -485)), 2, 6, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0213 : BasePool := (.leaf ⟨((-3035, -464, -3748),
    (2320, 3565, -2320), (2980, -3248, -2011)), 2, 6, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0214 : BasePool := (.node gPool1p24_pool24Part0212
    gPool1p24_pool24Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0215 : BasePool := (.leaf ⟨((2885, -1036,
    -3752), (2380, 4165, 680), (3080, -2248, 2989)), 2, 6, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0216 : BasePool := (.leaf ⟨((-2395, -1120, 4060),
    (-1120, -4333, -1856), (4060, -1856, 1883)), 2, 6, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0217 : BasePool := (.node gPool1p24_pool24Part0215
    gPool1p24_pool24Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0218 : BasePool := (.node gPool1p24_pool24Part0214
    gPool1p24_pool24Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0219 : BasePool := (.node gPool1p24_pool24Part0211
    gPool1p24_pool24Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0220 : BasePool := (.node gPool1p24_pool24Part0204
    gPool1p24_pool24Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0221 : BasePool := (.leaf ⟨((4445, 740, 1780), (-1780,
    3293,
    3076), (-740, -3476, 3293)), 2, 6, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0222 : BasePool := (.leaf ⟨((-2395, -2212, -3584),
    (-4060,
    2309, 1288), (1120, 3640, -2995)), 2, 6, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0223 : BasePool := (.node gPool1p24_pool24Part0221
    gPool1p24_pool24Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0224 : BasePool := (.leaf ⟨((355, 2620, -4060), (-3980,
    2467, 1244), (2740, 3244, 2333)), 2, 6, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0225 : BasePool := (.leaf ⟨((-275, -1568, -4576), (4000,
    -2651, 668), (-2720, -3740, 1445)), 2, 6, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0226 : BasePool := (.node gPool1p24_pool24Part0224
    gPool1p24_pool24Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0227 : BasePool := (.node gPool1p24_pool24Part0223
    gPool1p24_pool24Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0228 : BasePool := (.leaf ⟨((-1915, 3068, -3224), (4420,
    901, -1768), (-520, -3640, -3155)), 2, 6, 15,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0229 : BasePool := (.leaf ⟨((355, 1516, -4588), (2620,
    3805,
    1460), (4060, -2588, -541)), 2, 6, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0230 : BasePool := (.node gPool1p24_pool24Part0228
    gPool1p24_pool24Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0231 : BasePool := (.leaf ⟨((3485, 1148, -3164), (2380,
    -4061, 1148), (-2380, -2380, -3485)), 2, 6, 17,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0232 : BasePool := (.leaf ⟨((-2075, -1780, 4000), (4364,
    -485, 2048), (-352, 4480, 1811)), 3, 3, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0233 : BasePool := (.node gPool1p24_pool24Part0231
    gPool1p24_pool24Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0234 : BasePool := (.node gPool1p24_pool24Part0230
    gPool1p24_pool24Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0235 : BasePool := (.node gPool1p24_pool24Part0227
    gPool1p24_pool24Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0236 : BasePool := (.leaf ⟨((1709, -1400, -4312), (-4312,
    -1925, -1084), (-1400, 4220,
    -1925)), 3, 3, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0237 : BasePool := (.leaf ⟨((-4067, 980, -2444), (-1660,
    -4445, 980), (-2044, 1660, 4067)),
    3, 3, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0238 : BasePool := (.node gPool1p24_pool24Part0236
    gPool1p24_pool24Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0239 : BasePool := (.leaf ⟨((-1115, 3920, 2620), (4336,
    -205, 2152), (1852, 2840, -3461)),
    3, 3, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0240 : BasePool := (.leaf ⟨((-4435, -920, -1720), (-1544,
    -955, 4492), (-1192, 4660, 581)), 3, 3,
    14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0241 : BasePool := (.node gPool1p24_pool24Part0239
    gPool1p24_pool24Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0242 : BasePool := (.node gPool1p24_pool24Part0238
    gPool1p24_pool24Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0243 : BasePool := (.leaf ⟨((-2915, 620, 3820), (-124,
    4765,
    -868), (-3868, -620,
    -2851)), 3, 3, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0244 : BasePool := (.leaf ⟨((1613, 4216, 1760), (3784,
    -187,
    -3020), (-2560, 2380,
    -3355)), 3, 4, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0245 : BasePool := (.node gPool1p24_pool24Part0243
    gPool1p24_pool24Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0246 : BasePool := (.leaf ⟨((2053, 3896, 2020), (-2296,
    -947, 4160), (3740, -2720,
    1445)), 3, 4, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0247 : BasePool := (.leaf ⟨((-3475, -800, -3280), (-32,
    -4699, 1180), (-3376, 868, 3365)),
    3, 4, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0248 : BasePool := (.node gPool1p24_pool24Part0246
    gPool1p24_pool24Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0249 : BasePool := (.node gPool1p24_pool24Part0245
    gPool1p24_pool24Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0250 : BasePool := (.node gPool1p24_pool24Part0242
    gPool1p24_pool24Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0251 : BasePool := (.node gPool1p24_pool24Part0235
    gPool1p24_pool24Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0252 : BasePool := (.node gPool1p24_pool24Part0220
    gPool1p24_pool24Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0253 : BasePool := (.node gPool1p24_pool24Part0189
    gPool1p24_pool24Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0254 : BasePool := (.node gPool1p24_pool24Part0126
    gPool1p24_pool24Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0255 : BasePool := (.leaf ⟨((2467, 1244,
    -3980), (3244, 2333, 2740), (2620, -4060, 355)), 3, 4, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0256 : BasePool := (.leaf ⟨((-221, -1972, 4420),
    (-4100, -2275, -1220), (2572, -3796, -1565)), 3, 4, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0257 : BasePool := (.node gPool1p24_pool24Part0255
    gPool1p24_pool24Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0258 : BasePool := (.leaf ⟨((3685, -880,
    -3020), (368, -4499, 1760), (-3124, -1568, -3355)), 3, 4, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0259 : BasePool := (.leaf ⟨((-2747, -1804,
    -3560), (-2804, -2203, 3280), (-2840, 3920, 205)), 3, 4, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0260 : BasePool := (.node gPool1p24_pool24Part0258
    gPool1p24_pool24Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0261 : BasePool := (.node gPool1p24_pool24Part0257
    gPool1p24_pool24Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0262 : BasePool := (.leaf ⟨((3035, -68, 3776), (2620,
    -3451,
    -2168), (2720, 3400, -2125)), 3, 5, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0263 : BasePool := (.leaf ⟨((3155,
    3400, 1400), (-3560, 2363, 2284), (920, -2516, 4037)), 3, 5, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0264 : BasePool := (.node gPool1p24_pool24Part0262
    gPool1p24_pool24Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0265 : BasePool := (.leaf ⟨((1445,
    -68, -4624), (-4540, 901, -1432), (880, 4760, 205)), 3, 5, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0266 : BasePool := (.leaf ⟨((1925, -1412,
    -4216), (4100, 2341, 1088), (1720, -4000, 2125)), 3, 5, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0267 : BasePool := (.node gPool1p24_pool24Part0265
    gPool1p24_pool24Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0268 : BasePool := (.node gPool1p24_pool24Part0264
    gPool1p24_pool24Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0269 : BasePool := (.node gPool1p24_pool24Part0261
    gPool1p24_pool24Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0270 : BasePool := (.leaf ⟨((595, 2312, 4216), (2840,
    3259,
    -2188), (-3880, 2740, -955)), 3, 5, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0271 : BasePool := (.leaf ⟨((-1075,
    -584, 4688), (4280, 1915, 1220), (-2000, 4412, 91)), 3, 5, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0272 : BasePool := (.node gPool1p24_pool24Part0270
    gPool1p24_pool24Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0273 : BasePool := (.leaf ⟨((355,
    3164, 3652), (3980, 1885, -2020), (-2740, 3148, -2461)), 3, 5, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0274 : BasePool := (.leaf ⟨((355, 3980,
    2740), (-2620, 2467, -3244), (-4060, -1244, 2333)), 3, 5, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0275 : BasePool := (.node gPool1p24_pool24Part0273
    gPool1p24_pool24Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0276 : BasePool := (.node gPool1p24_pool24Part0272
    gPool1p24_pool24Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0277 : BasePool := (.leaf ⟨((205, -2968, -3824), (3560,
    -2501, 2132), (-3280, -2900, 2075)), 3, 5, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0278 : BasePool := (.leaf ⟨((955, -3532, -3176), (1460,
    3301, -3232), (4520, -320, 1715)), 3, 5, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0279 : BasePool := (.node gPool1p24_pool24Part0277
    gPool1p24_pool24Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0280 : BasePool := (.leaf ⟨((2125, -1024, -4232), (2720,
    -3365, 2180), (-3400, -3332, -901)), 3, 5, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0281 : BasePool := (.leaf ⟨((2845, 3740, 1180), (-3700,
    3043, -724), (-1300, -476, 4643)), 3, 6, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0282 : BasePool := (.node gPool1p24_pool24Part0280
    gPool1p24_pool24Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0283 : BasePool := (.node gPool1p24_pool24Part0279
    gPool1p24_pool24Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0284 : BasePool := (.node gPool1p24_pool24Part0276
    gPool1p24_pool24Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0285 : BasePool := (.node gPool1p24_pool24Part0269
    gPool1p24_pool24Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0286 : BasePool := (.leaf ⟨((1285, -3484, 3112), (1180,
    3365, 3280), (-4520, -112, 1741)),
    3, 6, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0287 : BasePool := (.leaf ⟨((605, -4436, -1852), (4580,
    -35,
    1580), (-1460, -1948, 4189)), 3, 6, 5,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0288 : BasePool := (.node gPool1p24_pool24Part0286
    gPool1p24_pool24Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0289 : BasePool := (.leaf ⟨((-1955, 2924, -3332), (-2180,
    -3805, -2060), (-3860, 668, 2851)), 3, 6,
    6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0290 : BasePool := (.leaf ⟨((-2915, 1796, -3428), (-2420,
    -4195, -140), (-3020, 1628, 3421)), 3, 6, 7,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0291 : BasePool := (.node gPool1p24_pool24Part0289
    gPool1p24_pool24Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0292 : BasePool := (.node gPool1p24_pool24Part0288
    gPool1p24_pool24Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0293 : BasePool := (.leaf ⟨((3155, -392, 3656), (-3560,
    -1531, 2908), (920, -4580, -1285)),
    3, 6, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0294 : BasePool := (.leaf ⟨((-2275, 2956, 3092), (1220,
    3805, -2740), (-4100, -508, -2531)), 3, 6,
    8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0295 : BasePool := (.node gPool1p24_pool24Part0293
    gPool1p24_pool24Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0296 : BasePool := (.leaf ⟨((355, -1516, 4588), (-2620,
    3805, 1460), (-4060, -2588, -541)), 3, 6,
    9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0297 : BasePool := (.leaf ⟨((-3805, -2588, -1516),
    (-1460,
    -541, 4588), (-2620, 4060, -355)), 3, 6, 10,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0298 : BasePool := (.node gPool1p24_pool24Part0296
    gPool1p24_pool24Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0299 : BasePool := (.node gPool1p24_pool24Part0295
    gPool1p24_pool24Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0300 : BasePool := (.node gPool1p24_pool24Part0292
    gPool1p24_pool24Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0301 : BasePool := (.leaf ⟨((-4195, -812, -2284), (-1060,
    -3491, 3188), (-2180,
    3260, 2845)), 3, 6, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0302 : BasePool := (.leaf ⟨((-2405, -4204, -128), (3820,
    -2245, 1960), (-1760, 872,
    4429)), 3, 6, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0303 : BasePool := (.node gPool1p24_pool24Part0301
    gPool1p24_pool24Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0304 : BasePool := (.leaf ⟨((-595, 4600, 1400), (4760,
    763,
    -484), (-680, 1316,
    -4613)), 3, 6, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0305 : BasePool := (.leaf ⟨((5, -3080, -3740), (-1144,
    -3635, 2992), (-4708, 880, -731)),
    4, 3, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0306 : BasePool := (.node gPool1p24_pool24Part0304
    gPool1p24_pool24Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0307 : BasePool := (.node gPool1p24_pool24Part0303
    gPool1p24_pool24Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0308 : BasePool := (.leaf ⟨((187, -2380, -4216), (1460,
    -3995, 2320), (-4616,
    -1360, 563)), 4, 3, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0309 : BasePool := (.leaf ⟨((2917, 3860, -256), (-3220,
    2245, -2840), (-2144, 1880,
    3917)), 4, 3, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0310 : BasePool := (.node gPool1p24_pool24Part0308
    gPool1p24_pool24Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0311 : BasePool := (.leaf ⟨((-35, 1580, 4580), (-4804,
    -605,
    172), (628, -4540,
    1571)), 4, 3, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0312 : BasePool := (.leaf ⟨((2917, -3220, 2144), (3860,
    2245, -1880), (256, 2840, 3917)),
    4, 3, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0313 : BasePool := (.node gPool1p24_pool24Part0311
    gPool1p24_pool24Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0314 : BasePool := (.node gPool1p24_pool24Part0310
    gPool1p24_pool24Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0315 : BasePool := (.node gPool1p24_pool24Part0307
    gPool1p24_pool24Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0316 : BasePool := (.node gPool1p24_pool24Part0300
    gPool1p24_pool24Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0317 : BasePool := (.node gPool1p24_pool24Part0285
    gPool1p24_pool24Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0318 : BasePool := (.leaf ⟨((3451, 680, 3332), (3032,
    -2765, -2576), (1540, 3920, -2395)), 4, 3, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0319 : BasePool := (.leaf ⟨((-3077, -3400, -1564), (1880,
    -3155, 3160), (-3236, 1400, 3323)), 4, 3, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0320 : BasePool := (.node gPool1p24_pool24Part0318
    gPool1p24_pool24Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0321 : BasePool := (.leaf ⟨((-2669, -1360, -3808),
    (2992, 2405, -2956), (2720, -3980, -485)), 4, 3, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0322 : BasePool := (.leaf ⟨((-1115, -2992, 3644),
    (3920, -2669, -992), (2620, 2720, 3035)), 4, 5, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0323 : BasePool := (.node gPool1p24_pool24Part0321
    gPool1p24_pool24Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0324 : BasePool := (.node gPool1p24_pool24Part0320
    gPool1p24_pool24Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0325 : BasePool := (.leaf ⟨((-2555, -484,
    4088), (3620, -2555, 1960), (1960, 4088, 1709)), 4, 5, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0326 : BasePool := (.leaf ⟨((-955, -4520, -1460),
    (4280, -173, -2264), (2060, -1736, 4027)), 4, 5, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0327 : BasePool := (.node gPool1p24_pool24Part0325
    gPool1p24_pool24Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0328 : BasePool := (.leaf ⟨((845, -1640, 4480),
    (-2600, -3973, -964), (4000, -2236, -1573)), 4, 5, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0329 : BasePool := (.leaf ⟨((355, -2740, 3980), (4060,
    2333, 1244), (-2620, 3244, 2467)), 4, 5, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0330 : BasePool := (.node gPool1p24_pool24Part0328
    gPool1p24_pool24Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0331 : BasePool := (.node gPool1p24_pool24Part0327
    gPool1p24_pool24Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0332 : BasePool := (.node gPool1p24_pool24Part0324
    gPool1p24_pool24Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0333 : BasePool := (.leaf ⟨((-635,
    -4312, -2116), (1880, 1741, -4112), (4420, -1360, 1445)), 4, 5, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0334 : BasePool := (.leaf ⟨((-2405,
    -4000, -1300), (1760, 403, -4496), (3820, -2704, 1253)), 4, 5, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0335 : BasePool := (.node gPool1p24_pool24Part0333
    gPool1p24_pool24Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0336 : BasePool := (.leaf ⟨((2405,
    4204, -128), (3820, -2245, -1960), (-1760, 872, -4429)), 4, 5, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0337 : BasePool := (.leaf ⟨((3245, 1720,
    3160), (-3160, 3397, 1396), (-1720, -2996, 3397)), 4, 5, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0338 : BasePool := (.node gPool1p24_pool24Part0336
    gPool1p24_pool24Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0339 : BasePool := (.node gPool1p24_pool24Part0335
    gPool1p24_pool24Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0340 : BasePool := (.leaf ⟨((4835, -308, -44), (220,
    3869,
    -2908), (220, 2900, 3875)), 4, 5, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0341 : BasePool := (.leaf ⟨((605,
    -3020, -3740), (4580, 1507, -476), (1460, -3476, 3043)), 4, 6, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0342 : BasePool := (.node gPool1p24_pool24Part0340
    gPool1p24_pool24Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0343 : BasePool := (.leaf ⟨((-1075,
    -968, 4624), (3400, -3451, 68), (3280, 3260, 1445)), 4, 6, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0344 : BasePool := (.leaf ⟨((-635, 824,
    -4732), (1880, 4435, 520), (4420, -1768, -901)), 4, 6, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0345 : BasePool := (.node gPool1p24_pool24Part0343
    gPool1p24_pool24Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0346 : BasePool := (.node gPool1p24_pool24Part0342
    gPool1p24_pool24Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0347 : BasePool := (.node gPool1p24_pool24Part0339
    gPool1p24_pool24Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0348 : BasePool := (.node gPool1p24_pool24Part0332
    gPool1p24_pool24Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0349 : BasePool := (.leaf ⟨((2765, -1808, 3544), (-880,
    3931, 2692), (-3880, -2180, 1915)), 4, 6, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0350 : BasePool := (.leaf ⟨((-1445, -1564, 4352), (-4580,
    1115, -1120), (-640, -4448, -1811)), 4, 6, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0351 : BasePool := (.node gPool1p24_pool24Part0349
    gPool1p24_pool24Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0352 : BasePool := (.leaf ⟨((-3365, -868, -3376), (-1180,
    4699, -32), (3280, 800, -3475)), 4, 6, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0353 : BasePool := (.leaf ⟨((-1955, 572, -4396), (-340,
    4771, 772), (4420, 620, -1885)), 4, 6, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0354 : BasePool := (.node gPool1p24_pool24Part0352
    gPool1p24_pool24Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0355 : BasePool := (.node gPool1p24_pool24Part0351
    gPool1p24_pool24Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0356 : BasePool := (.leaf ⟨((1955, 1012, -4316), (-3740,
    2909, -1012), (2380, 3740, 1955)), 4, 6, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0357 : BasePool := (.leaf ⟨((-1955, -2380, -3740), (-340,
    -3995, 2720), (-4420, 1360, 1445)), 3, 0, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0358 : BasePool := (.node gPool1p24_pool24Part0356
    gPool1p24_pool24Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0359 : BasePool := (.leaf ⟨((-703, 3610, 3154), (4750,
    95,
    950), (646, 3230, -3553)), 4, 3, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0360 : BasePool := (.leaf ⟨((-3485, 476, -3332), (2380,
    -3043, -2924), (-2380, -3740, 1955)), 3, 5, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0361 : BasePool := (.node gPool1p24_pool24Part0359
    gPool1p24_pool24Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0362 : BasePool := (.node gPool1p24_pool24Part0358
    gPool1p24_pool24Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0363 : BasePool := (.node gPool1p24_pool24Part0355
    gPool1p24_pool24Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0364 : BasePool := (.leaf ⟨((-95, 4370, -2090), (4826,
    -95,
    -418), (-418, -2090, -4351)), 3, 3, 8,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0365 : BasePool := (.leaf ⟨((2945, 1102, 3686), (-2090,
    -3439, 2698), (3230, -3230, -1615)), 3, 5, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0366 : BasePool := (.node gPool1p24_pool24Part0364
    gPool1p24_pool24Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0367 : BasePool := (.leaf ⟨((95, -950, 4750), (-4370,
    2033,
    494), (-2090, -4294, -817)), 4, 5, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0368 : BasePool := (.leaf ⟨((-4165, -2380, -680), (884,
    -187, -4760), (2312, -4216, 595)), 2, 4, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0369 : BasePool := (.node gPool1p24_pool24Part0367
    gPool1p24_pool24Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0370 : BasePool := (.node gPool1p24_pool24Part0366
    gPool1p24_pool24Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0371 : BasePool := (.leaf ⟨((-3485, -476, 3332), (-2380,
    -3043, -2924), (2380, -3740, 1955)), 2, 5, 0,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0372 : BasePool := (.leaf ⟨((-1955, 2380, 3740), (340,
    -3995, 2720), (4420, 1360, 1445)), 2, 0, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0373 : BasePool := (.node gPool1p24_pool24Part0371
    gPool1p24_pool24Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0374 : BasePool := (.leaf ⟨((2033, -494, 4370), (-4294,
    817,
    2090), (-950, -4750, -95)), 3, 4, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0375 : BasePool := (.leaf ⟨((-1445, 1564, 4352), (3740,
    3077, 136), (-2720, 3400, -2125)), 2, 5, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0376 : BasePool := (.node gPool1p24_pool24Part0374
    gPool1p24_pool24Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0377 : BasePool := (.node gPool1p24_pool24Part0373
    gPool1p24_pool24Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0378 : BasePool := (.node gPool1p24_pool24Part0370
    gPool1p24_pool24Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0379 : BasePool := (.node gPool1p24_pool24Part0363
    gPool1p24_pool24Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0380 : BasePool := (.node gPool1p24_pool24Part0348
    gPool1p24_pool24Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0381 : BasePool := (.node gPool1p24_pool24Part0317
    gPool1p24_pool24Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0382 : BasePool := (.leaf ⟨((3995, -1904, -1972), (-1360,
    -4403, 1496),
    (-2380, -680, -4165)), 3, 5, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0383 : BasePool := (.leaf ⟨((3857, -950, 2774), (-190,
    -4655, -1330), (2926,
    950, -3743)), 3, 3, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0384 : BasePool := (.node gPool1p24_pool24Part0382
    gPool1p24_pool24Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0385 : BasePool := (.leaf ⟨((3995, 1904, 1972), (1360,
    -4403, 1496), (2380,
    -680, -4165)), 2, 5, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0386 : BasePool := (.leaf ⟨((1955, -4148, -1564), (-4420,
    -1955, -340), (-340, 1564,
    -4573)), 3, 5, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0387 : BasePool := (.node gPool1p24_pool24Part0385
    gPool1p24_pool24Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0388 : BasePool := (.node gPool1p24_pool24Part0384
    gPool1p24_pool24Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0389 : BasePool := (.leaf ⟨((1955, 340, 4420), (-4420,
    -221,
    1972), (340,
    -4828, 221)), 4, 5, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0390 : BasePool := (.leaf ⟨((-3077, -3740, 136), (-1564,
    1445, 4352), (-3400, 2720,
    -2125)), 1, 3, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0391 : BasePool := (.node gPool1p24_pool24Part0389
    gPool1p24_pool24Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0392 : BasePool := (.leaf ⟨((-2125, 3400, 2720), (-136,
    -3077, 3740), (4352, 1564,
    1445)), 3, 4, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0393 : BasePool := (.leaf ⟨((-95, 950, -4750), (-3230,
    -3553, -646), (-3610, 3154, 703)), 4,
    6, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0394 : BasePool := (.node gPool1p24_pool24Part0392
    gPool1p24_pool24Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0395 : BasePool := (.node gPool1p24_pool24Part0391
    gPool1p24_pool24Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0396 : BasePool := (.node gPool1p24_pool24Part0388
    gPool1p24_pool24Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0397 : BasePool := (.leaf ⟨((595, 4600, -1400), (-3400,
    -595, -3400), (-3400,
    1400, 3155)), 1, 0, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0398 : BasePool := (.leaf ⟨((-3105, -3390, 1530), (1230,
    945, 4590), (-3510, 3330,
    255)), 0, 0, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0399 : BasePool := (.node gPool1p24_pool24Part0397
    gPool1p24_pool24Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0400 : BasePool := (.leaf ⟨((1935, -3930, -2070), (-4170,
    -2385, 630), (-1530, 1530,
    -4335)), 0, 0, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0401 : BasePool := (.leaf ⟨((-4315, -2020, -880), (2180,
    -4195, -1060), (-320, -1340,
    4645)), 1, 0, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0402 : BasePool := (.node gPool1p24_pool24Part0400
    gPool1p24_pool24Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0403 : BasePool := (.node gPool1p24_pool24Part0399
    gPool1p24_pool24Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0404 : BasePool := (.leaf ⟨((955, 4280, -2060), (3880,
    -1915, -2180),
    (-2740, -1220, -3805)), 3, 0, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0405 : BasePool := (.leaf ⟨((-63, -4710, 1134), (-2466,
    -945, -4062),
    (4170, -630, -2385)), 0, 3, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0406 : BasePool := (.node gPool1p24_pool24Part0404
    gPool1p24_pool24Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0407 : BasePool := (.leaf ⟨((2097, -3846, 2070), (990,
    2655,
    3930),
    (-4254, -1278, 1935)), 0, 4, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0408 : BasePool := (.leaf ⟨((3951, 282, -2790), (-2718,
    -801, -3930), (-690,
    4770, -495)), 0, 4, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0409 : BasePool := (.node gPool1p24_pool24Part0407
    gPool1p24_pool24Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0410 : BasePool := (.node gPool1p24_pool24Part0406
    gPool1p24_pool24Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0411 : BasePool := (.node gPool1p24_pool24Part0403
    gPool1p24_pool24Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0412 : BasePool := (.node gPool1p24_pool24Part0396
    gPool1p24_pool24Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0413 : BasePool := (.leaf ⟨((-495, -3414, -3402),
    (-4590, 1377, -714), (1470, 3150, -3375)), 0, 5, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0414 : BasePool := (.leaf ⟨((255, -3978, -2754), (3330,
    2145, -2790), (3510, -1746, 2847)), 0, 5, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0415 : BasePool := (.node gPool1p24_pool24Part0413
    gPool1p24_pool24Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0416 : BasePool := (.leaf ⟨((-3475, 2720, 2000), (800,
    -2125, 4280), (3280, 3400, 1075)), 1, 0, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0417 : BasePool := (.leaf ⟨((1925, 4220, 1400), (4100,
    -2275,
    1220), (1720, 700, -4475)), 1, 0, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0418 : BasePool := (.node gPool1p24_pool24Part0416
    gPool1p24_pool24Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0419 : BasePool := (.node gPool1p24_pool24Part0415
    gPool1p24_pool24Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0420 : BasePool := (.leaf ⟨((-1445, -2720, -3740),
    (-880, -3685, 3020), (-4540, 1580, 605)), 1, 0, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0421 : BasePool := (.leaf ⟨((-2245, 4280, 340), (-1880,
    -635, -4420), (-3860, -2180, 1955)), 2, 0, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0422 : BasePool := (.node gPool1p24_pool24Part0420
    gPool1p24_pool24Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0423 : BasePool := (.leaf ⟨((-1915, -1220, 4280),
    (-2180, -3805, -2060), (3880, -2740, 955)), 3, 0, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0424 : BasePool := (.leaf ⟨((1115, 1120, 4580), (-3920,
    -2395, 1540), (2620, -4060, 355)), 3, 0, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0425 : BasePool := (.node gPool1p24_pool24Part0423
    gPool1p24_pool24Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0426 : BasePool := (.node gPool1p24_pool24Part0422
    gPool1p24_pool24Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0427 : BasePool := (.node gPool1p24_pool24Part0419
    gPool1p24_pool24Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0428 : BasePool := (.leaf ⟨((605,
    -1460, 4580), (-4660, 955, 920), (-1180, -4520, -1285)), 3, 0, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0429 : BasePool := (.leaf ⟨((-1915, -1220,
    -4280), (-2180, -3805, 2060), (-3880, 2740, 955)), 4, 0, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0430 : BasePool := (.node gPool1p24_pool24Part0428
    gPool1p24_pool24Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0431 : BasePool := (.leaf ⟨((-955, -1460,
    -4520), (-4660, -605, 1180), (-920, 4580, -1285)), 4, 0, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0432 : BasePool := (.leaf ⟨((3105, -2070,
    -3090), (2418, -1935, 3726), (-2826, -3930, -207)), 0, 3, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0433 : BasePool := (.node gPool1p24_pool24Part0431
    gPool1p24_pool24Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0434 : BasePool := (.node gPool1p24_pool24Part0430
    gPool1p24_pool24Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0435 : BasePool := (.leaf ⟨((1905, 630, 4410), (-2142,
    4335,
    306), (-3906, -2070, 1983)), 0, 3, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0436 : BasePool := (.leaf ⟨((-3519, 2142, 2550), (2742,
    3969, 450), (-1890, 1770, -4095)), 0, 4, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0437 : BasePool := (.node gPool1p24_pool24Part0435
    gPool1p24_pool24Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0438 : BasePool := (.leaf ⟨((-927, 2286, 4170), (2550,
    3825,
    -1530), (-4014, 1902, -1935)), 0, 4, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0439 : BasePool := (.leaf ⟨((3105, 3090, 2070), (-1530,
    3519, -2958), (-3390, 1242, 3231)), 0, 5, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0440 : BasePool := (.node gPool1p24_pool24Part0438
    gPool1p24_pool24Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0441 : BasePool := (.node gPool1p24_pool24Part0437
    gPool1p24_pool24Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0442 : BasePool := (.node gPool1p24_pool24Part0434
    gPool1p24_pool24Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0443 : BasePool := (.node gPool1p24_pool24Part0427
    gPool1p24_pool24Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0444 : BasePool := (.node gPool1p24_pool24Part0412
    gPool1p24_pool24Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0445 : BasePool := (.leaf ⟨((-1215, -198, 4686), (-3630,
    3105, -810), (-2970, -3714,
    -927)), 0, 5, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0446 : BasePool := (.leaf ⟨((-1215, 198, -4686), (3630,
    3105, -810), (2970, -3714, -927)),
    0, 5, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0447 : BasePool := (.node gPool1p24_pool24Part0445
    gPool1p24_pool24Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0448 : BasePool := (.leaf ⟨((4545, -1470, -810), (810,
    3969,
    -2658), (1470, 2358, 3969)),
    0, 5, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0449 : BasePool := (.leaf ⟨((-2655, 4050, -150), (-3930,
    -2529, 1278), (990, 822, 4671)), 0, 5, 10,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0450 : BasePool := (.node gPool1p24_pool24Part0448
    gPool1p24_pool24Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0451 : BasePool := (.node gPool1p24_pool24Part0447
    gPool1p24_pool24Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0452 : BasePool := (.leaf ⟨((3105, -810, -3630), (-1230,
    4239, -1998), (3510, 2202, 2511)),
    0, 5, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0453 : BasePool := (.leaf ⟨((2415, -4158, -594), (-2970,
    -2175, 3150), (-2970, -1206, -3633)), 0,
    5, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0454 : BasePool := (.node gPool1p24_pool24Part0452
    gPool1p24_pool24Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0455 : BasePool := (.leaf ⟨((-2245, 4280, -340), (-1880,
    -635, 4420), (3860, 2180, 1955)), 1,
    0, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0456 : BasePool := (.leaf ⟨((-2125, -1720, -4000), (3400,
    2125, -2720), (2720, -4000, 275)), 1, 0, 17,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0457 : BasePool := (.node gPool1p24_pool24Part0455
    gPool1p24_pool24Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0458 : BasePool := (.node gPool1p24_pool24Part0454
    gPool1p24_pool24Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0459 : BasePool := (.node gPool1p24_pool24Part0451
    gPool1p24_pool24Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0460 : BasePool := (.leaf ⟨((-635, -1880, -4420), (4280,
    -2245, 340), (-2180, -3860,
    1955)), 2, 0, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0461 : BasePool := (.leaf ⟨((2395, -3920, -1540), (1120,
    -1115, 4580), (-4060, -2620,
    355)), 2, 0, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0462 : BasePool := (.node gPool1p24_pool24Part0460
    gPool1p24_pool24Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0463 : BasePool := (.leaf ⟨((355, 4060, -2620), (1540,
    2395,
    3920), (4580, -1120,
    -1115)), 2, 0, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0464 : BasePool := (.leaf ⟨((3155, 3560, -920), (3160,
    -3245, -1720), (-1880, 520, -4435)),
    2, 0, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0465 : BasePool := (.node gPool1p24_pool24Part0463
    gPool1p24_pool24Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0466 : BasePool := (.node gPool1p24_pool24Part0462
    gPool1p24_pool24Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0467 : BasePool := (.leaf ⟨((2555, 2840, 2980), (1960,
    2245,
    -3820), (-3620, 3220,
    35)), 2, 0, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0468 : BasePool := (.leaf ⟨((3995, 2240, -1580), (1360,
    805,
    4580), (2380, -4220, 35)), 2, 0,
    18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0469 : BasePool := (.node gPool1p24_pool24Part0467
    gPool1p24_pool24Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0470 : BasePool := (.leaf ⟨((-2725, 220, -4000), (-2300,
    3875, 1780), (3280, 2900, -2075)), 3,
    0, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0471 : BasePool := (.leaf ⟨((-925, -3500, -3220), (-3220,
    2875, -2200), (3500, 1720, -2875)), 3, 0,
    15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0472 : BasePool := (.node gPool1p24_pool24Part0470
    gPool1p24_pool24Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0473 : BasePool := (.node gPool1p24_pool24Part0469
    gPool1p24_pool24Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0474 : BasePool := (.node gPool1p24_pool24Part0466
    gPool1p24_pool24Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0475 : BasePool := (.node gPool1p24_pool24Part0459
    gPool1p24_pool24Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0476 : BasePool := (.leaf ⟨((-205, -3560, -3280), (4840,
    -205, -80),
    (-80, -3280, 3565)), 3, 0, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0477 : BasePool := (.leaf ⟨((3995, 1360, 2380), (2560,
    -3355, -2380), (980,
    3220, -3485)), 4, 0, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0478 : BasePool := (.node gPool1p24_pool24Part0476
    gPool1p24_pool24Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0479 : BasePool := (.leaf ⟨((-2245, -4280, 340), (1880,
    -635, 4420), (-3860,
    2180, 1955)), 4, 0, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0480 : BasePool := (.leaf ⟨((605, -4580, -1460), (-1180,
    1285, -4520), (4660, 920,
    -955)), 4, 0, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0481 : BasePool := (.node gPool1p24_pool24Part0479
    gPool1p24_pool24Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0482 : BasePool := (.node gPool1p24_pool24Part0478
    gPool1p24_pool24Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0483 : BasePool := (.leaf ⟨((955, -2740, -3880), (-2060,
    -3805, 2180),
    (-4280, 1220, -1915)), 4, 0, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0484 : BasePool := (.leaf ⟨((2817, -3930, -306), (3006,
    2385, -2958), (2550,
    1530, 3825)), 0, 3, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0485 : BasePool := (.node gPool1p24_pool24Part0483
    gPool1p24_pool24Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0486 : BasePool := (.leaf ⟨((-4335, 1530, 1530), (-738,
    2175, -4266), (-2034,
    -4050, -1713)), 0, 3, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0487 : BasePool := (.leaf ⟨((3951, 2790, 282), (690,
    -495,
    -4770), (-2718, 3930,
    -801)), 0, 3, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0488 : BasePool := (.node gPool1p24_pool24Part0486
    gPool1p24_pool24Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0489 : BasePool := (.node gPool1p24_pool24Part0485
    gPool1p24_pool24Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0490 : BasePool := (.node gPool1p24_pool24Part0482
    gPool1p24_pool24Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0491 : BasePool := (.leaf ⟨((3375, -1470, -3150), (3402,
    495,
    3414), (-714, -4590, 1377)), 0, 3, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0492 : BasePool := (.leaf ⟨((-2817, 3006, 2550), (-3930,
    -2385,
    -1530), (306, -2958, 3825)), 0, 4, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0493 : BasePool := (.node gPool1p24_pool24Part0491
    gPool1p24_pool24Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0494 : BasePool := (.leaf ⟨((-81, -4842, -150), (-2658,
    -81,
    4050), (-4050, 150, -2655)), 0, 4, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0495 : BasePool := (.leaf ⟨((-4095, -2550, -450), (-1170,
    1071, 4578),
    (-2310, 3978, -1521)), 0, 5, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0496 : BasePool := (.node gPool1p24_pool24Part0494
    gPool1p24_pool24Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0497 : BasePool := (.node gPool1p24_pool24Part0493
    gPool1p24_pool24Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0498 : BasePool := (.leaf ⟨((255, -3978, -2754), (4770,
    -255, 810), (-810, -2754, 3903)), 0, 5, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0499 : BasePool := (.leaf ⟨((4545, -1530, -690), (-690,
    -3519,
    3258), (-1530, -2958, -3519)), 0, 5, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0500 : BasePool := (.node gPool1p24_pool24Part0498
    gPool1p24_pool24Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0501 : BasePool := (.leaf ⟨((3105, 2418, -2826), (2070,
    1935, 3930), (3090, -3726, 207)), 0, 5, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0502 : BasePool := (.leaf ⟨((945, -1770, -4410), (-3330,
    2961,
    -1902), (3390, 3402, -639)), 0, 5, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0503 : BasePool := (.node gPool1p24_pool24Part0501
    gPool1p24_pool24Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0504 : BasePool := (.node gPool1p24_pool24Part0500
    gPool1p24_pool24Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0505 : BasePool := (.node gPool1p24_pool24Part0497
    gPool1p24_pool24Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0506 : BasePool := (.node gPool1p24_pool24Part0490
    gPool1p24_pool24Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0507 : BasePool := (.node gPool1p24_pool24Part0475
    gPool1p24_pool24Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0508 : BasePool := (.node gPool1p24_pool24Part0444
    gPool1p24_pool24Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0509 : BasePool := (.node gPool1p24_pool24Part0381
    gPool1p24_pool24Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p24_pool24Part0510 : BasePool := (.node gPool1p24_pool24Part0254
    gPool1p24_pool24Part0509)

/-- Generated certificate root. -/
noncomputable def pool24 : BasePool := gPool1p24_pool24Part0510

theorem pool24_ok : poolValid 17 19 dirs17 dirs19 pool24 = true := by
  decide +kernel

end Sun273568.Quad.Geo1
