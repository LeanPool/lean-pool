/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable1

/-! # Quad Geo Pool1p35 -/

@[expose] public section

namespace Sun273568.Quad.Geo1
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool35` for the quad geo pool1p35 case. -/
noncomputable abbrev gPool1p35_pool35Part0000 : BasePool := (.leaf ⟨((-2075, -3280, 2900), (976,
    -3475, -3232), (4268, -800, 2149)), 4, 2, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0001 : BasePool := (.leaf ⟨((-763, -4760, 484), (-4600,
    595,
    -1400), (1316, -680, -4613)), 4, 3, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0002 : BasePool := (.node gPool1p35_pool35Part0000
    gPool1p35_pool35Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0003 : BasePool := (.leaf ⟨((-4435, 1720, -920), (-1816,
    -4475, 388), (-712, 700, 4741)), 4, 3, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0004 : BasePool := (.leaf ⟨((1157, 520, -4676), (-3560,
    3245,
    -520), (3076, 3560, 1157)), 4, 3, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0005 : BasePool := (.node gPool1p35_pool35Part0003
    gPool1p35_pool35Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0006 : BasePool := (.node gPool1p35_pool35Part0002
    gPool1p35_pool35Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0007 : BasePool := (.leaf ⟨((3365, 3280, 1180), (-3376,
    3475, -32), (-868, -800, 4699)), 4, 3, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0008 : BasePool := (.leaf ⟨((2555, 2980, -2840), (604,
    3035,
    3728), (4072, -2320, 1229)), 4, 3, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0009 : BasePool := (.node gPool1p35_pool35Part0007
    gPool1p35_pool35Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0010 : BasePool := (.leaf ⟨((2467, 3980, 1244), (2620,
    -355,
    -4060), (-3244, 2740, -2333)), 4, 3, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0011 : BasePool := (.leaf ⟨((-4027, -1460, -2264), (2060,
    955,
    -4280), (1736, -4520, -173)), 4, 3, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0012 : BasePool := (.node gPool1p35_pool35Part0010
    gPool1p35_pool35Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0013 : BasePool := (.node gPool1p35_pool35Part0009
    gPool1p35_pool35Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0014 : BasePool := (.node gPool1p35_pool35Part0006
    gPool1p35_pool35Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0015 : BasePool := (.leaf ⟨((-4667, -1300,
    56), (620, -2405, -4160), (1144, -4000, 2483)), 4, 3, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0016 : BasePool := (.leaf ⟨((-4259, 2300, 212),
    (-2188, -3875, -1916), (-740, -1780, 4445)), 4, 3, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0017 : BasePool := (.node gPool1p35_pool35Part0015
    gPool1p35_pool35Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0018 : BasePool := (.leaf ⟨((-355, 1540,
    -4580), (4532, 1699, 220), (1676, -4268, -1565)), 4, 4, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0019 : BasePool := (.leaf ⟨((731, 2992, -3740),
    (-4400, -1075, -1720), (-1892, 3656, 2555)), 4, 4, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0020 : BasePool := (.node gPool1p35_pool35Part0018
    gPool1p35_pool35Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0021 : BasePool := (.node gPool1p35_pool35Part0017
    gPool1p35_pool35Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0022 : BasePool := (.leaf ⟨((4741,
    -388, 920), (-700, -4475, 1720), (712, -1816, -4435)), 4, 4, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0023 : BasePool := (.leaf ⟨((-4667, 56,
    -1300), (-1144, -2483, 4000), (-620, 4160, 2405)), 4, 4, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0024 : BasePool := (.node gPool1p35_pool35Part0022
    gPool1p35_pool35Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0025 : BasePool := (.leaf ⟨((355, 3980,
    -2740), (-2620, 2467, 3244), (4060, 1244, 2333)), 4, 6, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0026 : BasePool := (.leaf ⟨((1925, 4312, 1084),
    (1400, -1709, 4312), (4220, -1400, -1925)), 4, 6, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0027 : BasePool := (.node gPool1p35_pool35Part0025
    gPool1p35_pool35Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0028 : BasePool := (.node gPool1p35_pool35Part0024
    gPool1p35_pool35Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0029 : BasePool := (.node gPool1p35_pool35Part0021
    gPool1p35_pool35Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0030 : BasePool := (.node gPool1p35_pool35Part0014
    gPool1p35_pool35Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0031 : BasePool := (.leaf ⟨((595, 4760, 680), (-4216,
    187,
    2380), (2312, -884, 4165)), 4, 1, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0032 : BasePool := (.leaf ⟨((-635, 4420, 1880), (2180,
    1955,
    -3860), (-4280, 340, -2245)), 2, 0, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0033 : BasePool := (.node gPool1p35_pool35Part0031
    gPool1p35_pool35Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0034 : BasePool := (.leaf ⟨((-605, 4660, -1180), (1460,
    -955, -4520), (-4580, -920, -1285)), 2, 0, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0035 : BasePool := (.leaf ⟨((-4525, -1720, 200), (-200,
    1075, 4720), (-1720, 4400, -1075)), 1, 0, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0036 : BasePool := (.node gPool1p35_pool35Part0034
    gPool1p35_pool35Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0037 : BasePool := (.node gPool1p35_pool35Part0033
    gPool1p35_pool35Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0038 : BasePool := (.leaf ⟨((-2555, -3740, -1720), (4060,
    -1955, -1780), (680, -2380, 4165)), 2, 0, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0039 : BasePool := (.leaf ⟨((3155, 920, -3560), (1880,
    -4435, 520), (-3160, -1720, -3245)), 2, 0, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0040 : BasePool := (.node gPool1p35_pool35Part0038
    gPool1p35_pool35Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0041 : BasePool := (.leaf ⟨((2385, -630, -4170), (4062,
    -945, 2466), (-1134, -4710, 63)), 0, 2, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0042 : BasePool := (.leaf ⟨((1713, -4266, -1530), (-4050,
    -2175, 1530), (-2034, 738, -4335)), 0, 1, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0043 : BasePool := (.node gPool1p35_pool35Part0041
    gPool1p35_pool35Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0044 : BasePool := (.node gPool1p35_pool35Part0040
    gPool1p35_pool35Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0045 : BasePool := (.node gPool1p35_pool35Part0037
    gPool1p35_pool35Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0046 : BasePool := (.leaf ⟨((81, -150, -4842), (-4050,
    2655,
    -150), (2658, 4050, -81)), 0,
    2, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0047 : BasePool := (.leaf ⟨((1215, 2970, -3630), (-1122,
    3825, 2754), (4554, 150, 1647)), 0, 2, 9,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0048 : BasePool := (.node gPool1p35_pool35Part0046
    gPool1p35_pool35Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0049 : BasePool := (.leaf ⟨((4095, 1170, 2310), (-282,
    -4095, 2574), (2574, -2310, -3393)), 0, 2, 9,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0050 : BasePool := (.leaf ⟨((417, -4806, 450), (-4590,
    -255,
    1530), (-1494, -558, -4575)), 0, 4, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0051 : BasePool := (.node gPool1p35_pool35Part0049
    gPool1p35_pool35Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0052 : BasePool := (.node gPool1p35_pool35Part0048
    gPool1p35_pool35Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0053 : BasePool := (.leaf ⟨((-1215, -4686, 198), (-2970,
    927, 3714), (-3630, 810, -3105)), 0, 6, 6,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0054 : BasePool := (.leaf ⟨((3101, 1868, -3220), (-1660,
    4445, 980), (3332, 476, 3485)), 1, 1, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0055 : BasePool := (.node gPool1p35_pool35Part0053
    gPool1p35_pool35Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0056 : BasePool := (.leaf ⟨((-1243, 4580, -976), (740,
    -805,
    -4720), (-4624, -1360, -493)), 1, 3, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0057 : BasePool := (.leaf ⟨((-1979, -3980, -1928),
    (-2828,
    -485, 3904), (-3400, 2720, -2125)), 1, 3, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0058 : BasePool := (.node gPool1p35_pool35Part0056
    gPool1p35_pool35Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0059 : BasePool := (.node gPool1p35_pool35Part0055
    gPool1p35_pool35Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0060 : BasePool := (.node gPool1p35_pool35Part0052
    gPool1p35_pool35Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0061 : BasePool := (.node gPool1p35_pool35Part0045
    gPool1p35_pool35Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0062 : BasePool := (.node gPool1p35_pool35Part0030
    gPool1p35_pool35Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0063 : BasePool := (.leaf ⟨((-3365, -2720, 2180), (2912,
    -3859, -320), (1916,
    1088, 4315)), 2, 1, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0064 : BasePool := (.leaf ⟨((109, 4720, 1088), (4112,
    485,
    -2516), (-2560, 980,
    -3995)), 2, 3, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0065 : BasePool := (.node gPool1p35_pool35Part0063
    gPool1p35_pool35Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0066 : BasePool := (.leaf ⟨((-3917, 2560, 1256), (-2720,
    -3995, -340), (856, -980,
    4667)), 2, 3, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0067 : BasePool := (.leaf ⟨((-901, 2180, -4232), (-3332,
    -3365, -1024), (-3400, 2720,
    2125)), 2, 3, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0068 : BasePool := (.node gPool1p35_pool35Part0066
    gPool1p35_pool35Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0069 : BasePool := (.node gPool1p35_pool35Part0065
    gPool1p35_pool35Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0070 : BasePool := (.leaf ⟨((4645, -1376, 68), (320, 845,
    -4760), (1340,
    4568, 901)), 2, 6, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0071 : BasePool := (.leaf ⟨((3355, 3440, -620), (3472,
    -3379, 40), (-404, -472,
    -4805)), 3, 1, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0072 : BasePool := (.node gPool1p35_pool35Part0070
    gPool1p35_pool35Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0073 : BasePool := (.leaf ⟨((955, -3880, 2740), (4216,
    -595,
    -2312), (2188, 2840,
    3259)), 3, 2, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0074 : BasePool := (.leaf ⟨((1811, 4000, 2048), (-352,
    -2075, 4364), (4480, -1780, -485)),
    3, 2, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0075 : BasePool := (.node gPool1p35_pool35Part0073
    gPool1p35_pool35Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0076 : BasePool := (.node gPool1p35_pool35Part0072
    gPool1p35_pool35Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0077 : BasePool := (.node gPool1p35_pool35Part0069
    gPool1p35_pool35Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0078 : BasePool := (.leaf ⟨((-4315, -320, 2180), (2144,
    -1715, 3992),
    (508, 4520, 1669)), 3, 2, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0079 : BasePool := (.leaf ⟨((485, -4652, -1264), (-980,
    -1339, 4552), (-4720,
    -200, -1075)), 3, 6, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0080 : BasePool := (.node gPool1p35_pool35Part0078
    gPool1p35_pool35Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0081 : BasePool := (.leaf ⟨((-3875, -772, -2804), (-2900,
    1379, 3628), (220,
    4580, -1565)), 3, 6, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0082 : BasePool := (.leaf ⟨((1253, -4496, 1300), (2704,
    -403, -4000), (3820, 1760,
    2405)), 4, 1, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0083 : BasePool := (.node gPool1p35_pool35Part0081
    gPool1p35_pool35Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0084 : BasePool := (.node gPool1p35_pool35Part0080
    gPool1p35_pool35Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0085 : BasePool := (.leaf ⟨((-571, 3160, 3628), (-2872,
    -3155, 2296),
    (3860, -1880, 2245)), 4, 3, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0086 : BasePool := (.leaf ⟨((-1377, -4590, 714), (1530,
    255,
    4590), (-4386,
    1530, 1377)), 0, 2, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0087 : BasePool := (.node gPool1p35_pool35Part0085
    gPool1p35_pool35Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0088 : BasePool := (.leaf ⟨((2845, 2180, -3260), (1180,
    3365, 3280), (3740,
    -2720, 1445)), 3, 0, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0089 : BasePool := (.leaf ⟨((1615, 646, 4522), (-3230,
    3553,
    646), (-3230, -3230,
    1615)), 1, 6, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0090 : BasePool := (.node gPool1p35_pool35Part0088
    gPool1p35_pool35Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0091 : BasePool := (.node gPool1p35_pool35Part0087
    gPool1p35_pool35Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0092 : BasePool := (.node gPool1p35_pool35Part0084
    gPool1p35_pool35Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0093 : BasePool := (.node gPool1p35_pool35Part0077
    gPool1p35_pool35Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0094 : BasePool := (.leaf ⟨((1121, 1330, -4522), (4522,
    -1615, 646), (-1330, -4370, -1615)), 3, 2, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0095 : BasePool := (.leaf ⟨((-2527, -1330, 3914), (-3610,
    2945,
    -1330), (-2014, -3610, -2527)), 1, 2, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0096 : BasePool := (.node gPool1p35_pool35Part0094
    gPool1p35_pool35Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0097 : BasePool := (.leaf ⟨((-255, 4590, -1530), (-3978,
    -1071, -2550), (-2754, 1122, 3825)), 0, 4, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0098 : BasePool := (.leaf ⟨((2641, 1330, -3838), (1862,
    -4465,
    -266), (-3610, -1330, -2945)), 2, 3, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0099 : BasePool := (.node gPool1p35_pool35Part0097
    gPool1p35_pool35Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0100 : BasePool := (.node gPool1p35_pool35Part0096
    gPool1p35_pool35Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0101 : BasePool := (.leaf ⟨((-2641, -3610, -1862),
    (-3838, 2945, -266), (1330, 1330, -4465)), 2, 3, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0102 : BasePool := (.leaf ⟨((2385, -4062, -1134), (-630,
    945, -4710), (4170, 2466, -63)), 0, 6, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0103 : BasePool := (.node gPool1p35_pool35Part0101
    gPool1p35_pool35Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0104 : BasePool := (.leaf ⟨((-4259, -2300, 212), (2188,
    -3875, 1916), (-740, 1780, 4445)), 2, 3, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0105 : BasePool := (.leaf ⟨((1757, -1300, 4324), (-3260,
    2845,
    2180), (-3124, -3700, 157)), 2, 3, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0106 : BasePool := (.node gPool1p35_pool35Part0104
    gPool1p35_pool35Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0107 : BasePool := (.node gPool1p35_pool35Part0103
    gPool1p35_pool35Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0108 : BasePool := (.node gPool1p35_pool35Part0100
    gPool1p35_pool35Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0109 : BasePool := (.leaf ⟨((-1115, 1564,
    4448), (-4580, -1445, -640), (1120, -4352, 1811)), 2, 6, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0110 : BasePool := (.leaf ⟨((4709, -1088, -340),
    (1120, 4685, 520), (212, -584, 4805)), 3, 1, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0111 : BasePool := (.node gPool1p35_pool35Part0109
    gPool1p35_pool35Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0112 : BasePool := (.leaf ⟨((805, 740, 4720), (2588,
    -4091, 200), (4016, 2488, -1075)), 3, 1, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0113 : BasePool := (.leaf ⟨((-3485, 3332, -476), (980,
    349,
    -4732), (-3220, -3500, -925)), 3, 6, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0114 : BasePool := (.node gPool1p35_pool35Part0112
    gPool1p35_pool35Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0115 : BasePool := (.node gPool1p35_pool35Part0111
    gPool1p35_pool35Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0116 : BasePool := (.leaf ⟨((605, 4540, 1580),
    (172, 1571, -4580), (-4804, 628, 35)), 3, 1, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0117 : BasePool := (.leaf ⟨((2203, 3920, 1804), (-3280,
    205,
    3560), (2804, -2840, 2747)), 3, 2, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0118 : BasePool := (.node gPool1p35_pool35Part0116
    gPool1p35_pool35Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0119 : BasePool := (.leaf ⟨((-1915, 3880, -2180), (1592,
    -1619, -4280), (-4156, -2408, -635)), 4, 1, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0120 : BasePool := (.leaf ⟨((-3155, -3160, -1880), (3560,
    -3245, -520), (-920, -1720, 4435)), 3, 0, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0121 : BasePool := (.node gPool1p35_pool35Part0119
    gPool1p35_pool35Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0122 : BasePool := (.node gPool1p35_pool35Part0118
    gPool1p35_pool35Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0123 : BasePool := (.node gPool1p35_pool35Part0115
    gPool1p35_pool35Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0124 : BasePool := (.node gPool1p35_pool35Part0108
    gPool1p35_pool35Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0125 : BasePool := (.node gPool1p35_pool35Part0093
    gPool1p35_pool35Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0126 : BasePool := (.node gPool1p35_pool35Part0062
    gPool1p35_pool35Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0127 : BasePool := (.leaf ⟨((-2971, -2740, -2672),
    (-1972,
    3995, -1904), (3280, -80, -3565)), 2, 3, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0128 : BasePool := (.leaf ⟨((-3077, 3740, 136), (1564,
    1445,
    -4352), (-3400, -2720, -2125)), 3, 3, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0129 : BasePool := (.node gPool1p35_pool35Part0127
    gPool1p35_pool35Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0130 : BasePool := (.leaf ⟨((1955, 340, -4420), (1564,
    -4573, 340), (-4148, -1564, -1955)), 3, 1, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0131 : BasePool := (.leaf ⟨((-5, -3740, 3080), (-3740,
    -1955, -2380), (3080, -2380, -2885)), 2, 0, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0132 : BasePool := (.node gPool1p35_pool35Part0130
    gPool1p35_pool35Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0133 : BasePool := (.node gPool1p35_pool35Part0129
    gPool1p35_pool35Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0134 : BasePool := (.leaf ⟨((-2915, -3820, 620), (-2420,
    2405, 3440), (-3020, 1760, -3355)), 4, 0,
    10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0135 : BasePool := (.leaf ⟨((35, 3220, -3620), (3820,
    -2245,
    -1960), (-2980, -2840, -2555)), 4, 0, 15,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0136 : BasePool := (.node gPool1p35_pool35Part0134
    gPool1p35_pool35Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0137 : BasePool := (.leaf ⟨((-1647, 2754, 3630), (-150,
    3825, -2970), (-4554, -1122, -1215)), 0, 1,
    2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0138 : BasePool := (.leaf ⟨((1473, -2214, 4050), (4590,
    255,
    -1530), (486, 4302, 2175)), 0, 4, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0139 : BasePool := (.node gPool1p35_pool35Part0137
    gPool1p35_pool35Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0140 : BasePool := (.node gPool1p35_pool35Part0136
    gPool1p35_pool35Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0141 : BasePool := (.node gPool1p35_pool35Part0133
    gPool1p35_pool35Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0142 : BasePool := (.leaf ⟨((3375, -3150, 1470), (-714,
    1377, 4590), (-3402, -3414, 495)),
    0, 4, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0143 : BasePool := (.leaf ⟨((-1427, 2464, 3920), (-2464,
    -3877, 1540), (3920, -1540, 2395)), 2, 1,
    13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0144 : BasePool := (.node gPool1p35_pool35Part0142
    gPool1p35_pool35Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0145 : BasePool := (.leaf ⟨((4627, 1360, 464), (880,
    -1445,
    -4540), (-1136, 4420, -1627)), 2, 3,
    2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0146 : BasePool := (.leaf ⟨((91, -2000, 4412), (4688,
    -1075,
    -584), (1220, 4280, 1915)), 2, 3, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0147 : BasePool := (.node gPool1p35_pool35Part0145
    gPool1p35_pool35Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0148 : BasePool := (.node gPool1p35_pool35Part0144
    gPool1p35_pool35Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0149 : BasePool := (.leaf ⟨((-3997, -2620, 796), (2060,
    -3805, -2180), (1804, -1460, 4253)), 2, 3,
    11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0150 : BasePool := (.leaf ⟨((2693, -3640, -1724), (2600,
    3155, -2600), (3076, 520, 3707)), 2, 3, 16,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0151 : BasePool := (.node gPool1p35_pool35Part0149
    gPool1p35_pool35Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0152 : BasePool := (.leaf ⟨((-1915, 1220, -4280), (-4412,
    91, 2000), (584, 4688, 1075)), 2, 4, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0153 : BasePool := (.leaf ⟨((4333, 2144, -320), (2144,
    -4133, 1340), (320, -1340, -4645)), 3, 1, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0154 : BasePool := (.node gPool1p35_pool35Part0152
    gPool1p35_pool35Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0155 : BasePool := (.node gPool1p35_pool35Part0151
    gPool1p35_pool35Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0156 : BasePool := (.node gPool1p35_pool35Part0148
    gPool1p35_pool35Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0157 : BasePool := (.node gPool1p35_pool35Part0141
    gPool1p35_pool35Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0158 : BasePool := (.leaf ⟨((-3259, -2312, 2740), (-2840,
    -595, -3880), (2188, -4216,
    -955)), 4, 1, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0159 : BasePool := (.leaf ⟨((845, -1640, 4480), (-3112,
    3259, 1780), (-3616, -3188, -485)),
    4, 1, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0160 : BasePool := (.node gPool1p35_pool35Part0158
    gPool1p35_pool35Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0161 : BasePool := (.leaf ⟨((-2083, 1060, -4244), (2420,
    4195, -140), (3644, -2180,
    -2333)), 4, 2, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0162 : BasePool := (.leaf ⟨((805, -4720, 740), (-4016,
    -1075, -2488), (2588, -200, -4091)),
    4, 2, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0163 : BasePool := (.node gPool1p35_pool35Part0161
    gPool1p35_pool35Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0164 : BasePool := (.node gPool1p35_pool35Part0160
    gPool1p35_pool35Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0165 : BasePool := (.leaf ⟨((2149, 800, 4268), (-3232,
    3475,
    976), (-2900, -3280,
    2075)), 4, 3, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0166 : BasePool := (.leaf ⟨((901, -68, 4760), (-3332,
    3451,
    680), (-3400, -3400, 595)), 2,
    4, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0167 : BasePool := (.node gPool1p35_pool35Part0165
    gPool1p35_pool35Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0168 : BasePool := (.leaf ⟨((2385, 3930, -1530), (-1998,
    -495, -4386), (-3714, 2790, 1377)), 0,
    3, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0169 : BasePool := (.leaf ⟨((-4667, -56, -1300), (1144,
    -2483, -4000), (-620, -4160, 2405)), 2, 1, 10,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0170 : BasePool := (.node gPool1p35_pool35Part0168
    gPool1p35_pool35Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0171 : BasePool := (.node gPool1p35_pool35Part0167
    gPool1p35_pool35Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0172 : BasePool := (.node gPool1p35_pool35Part0164
    gPool1p35_pool35Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0173 : BasePool := (.leaf ⟨((4189, -1580, -1852), (1948,
    -35, 4436), (-1460, -4580,
    605)), 2, 3, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0174 : BasePool := (.leaf ⟨((1157, -3560, 3076), (-520,
    -3245, -3560), (4676, 520, -1157)),
    4, 2, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0175 : BasePool := (.node gPool1p35_pool35Part0173
    gPool1p35_pool35Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0176 : BasePool := (.leaf ⟨((-4239, 1230, 1998), (810,
    -3105, 3630), (2202, 3510, 2511)),
    0, 2, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0177 : BasePool := (.leaf ⟨((3475, -3232, 976), (800,
    2149,
    4268), (-3280, -2900, 2075)), 3, 6,
    15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0178 : BasePool := (.node gPool1p35_pool35Part0176
    gPool1p35_pool35Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0179 : BasePool := (.node gPool1p35_pool35Part0175
    gPool1p35_pool35Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0180 : BasePool := (.leaf ⟨((-95, 3230, 3610), (-4294,
    1615,
    -1558), (-2242, -3230,
    2831)), 3, 3, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0181 : BasePool := (.leaf ⟨((2097, 3846, 2070), (-990,
    2655,
    -3930), (-4254, 1278, 1935)),
    0, 1, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0182 : BasePool := (.node gPool1p35_pool35Part0180
    gPool1p35_pool35Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0183 : BasePool := (.leaf ⟨((1229, -3728, 2840), (2320,
    3035, 2980), (-4072, 604, 2555)),
    3, 1, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0184 : BasePool := (.leaf ⟨((-2395, 1120, -4060), (-3584,
    -2995, 1288), (-2212, 3640, 2309)), 3,
    2, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0185 : BasePool := (.node gPool1p35_pool35Part0183
    gPool1p35_pool35Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0186 : BasePool := (.node gPool1p35_pool35Part0182
    gPool1p35_pool35Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0187 : BasePool := (.node gPool1p35_pool35Part0179
    gPool1p35_pool35Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0188 : BasePool := (.node gPool1p35_pool35Part0172
    gPool1p35_pool35Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0189 : BasePool := (.node gPool1p35_pool35Part0157
    gPool1p35_pool35Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0190 : BasePool := (.leaf ⟨((-805, -4016, 2588), (-4720,
    1075,
    200), (-740, -2488, -4091)), 3, 6, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0191 : BasePool := (.leaf ⟨((-4655, -190, 1330), (-1178,
    -1729, -4370),
    (646, -4522, 1615)), 3, 1, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0192 : BasePool := (.node gPool1p35_pool35Part0190
    gPool1p35_pool35Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0193 : BasePool := (.leaf ⟨((-221, 4828, -340), (1972,
    -221,
    -4420),
    (-4420, -340, -1955)), 2, 4, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0194 : BasePool := (.leaf ⟨((-703, -3154, 3610), (646,
    3553,
    3230), (-4750,
    950, -95)), 2, 1, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0195 : BasePool := (.node gPool1p35_pool35Part0193
    gPool1p35_pool35Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0196 : BasePool := (.node gPool1p35_pool35Part0192
    gPool1p35_pool35Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0197 : BasePool := (.leaf ⟨((-1551, 4482, -990), (1782,
    1551, 4230),
    (4230, 990, -2145)), 0, 1, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0198 : BasePool := (.leaf ⟨((205, -4760, 880), (2840,
    -595,
    -3880), (3920,
    680, 2765)), 1, 0, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0199 : BasePool := (.node gPool1p35_pool35Part0197
    gPool1p35_pool35Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0200 : BasePool := (.leaf ⟨((3995, 980, -2560), (-2380,
    3485, -2380), (1360,
    3220, 3355)), 1, 0, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0201 : BasePool := (.leaf ⟨((3035, 2320, -2980), (2720,
    -3995, -340), (-2620, -1460,
    -3805)), 3, 0, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0202 : BasePool := (.node gPool1p35_pool35Part0200
    gPool1p35_pool35Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0203 : BasePool := (.node gPool1p35_pool35Part0199
    gPool1p35_pool35Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0204 : BasePool := (.node gPool1p35_pool35Part0196
    gPool1p35_pool35Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0205 : BasePool := (.leaf ⟨((1473, 4590, -486), (2214,
    -255,
    4302), (4050, -1530, -2175)), 0, 2, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0206 : BasePool := (.leaf ⟨((-1377, 4590, 714), (-3414,
    -495, -3402),
    (-3150, -1470, 3375)), 0, 2, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0207 : BasePool := (.node gPool1p35_pool35Part0205
    gPool1p35_pool35Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0208 : BasePool := (.leaf ⟨((2385, 3006, -2958), (-3930,
    2817, -306),
    (1530, 2550, 3825)), 0, 6, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0209 : BasePool := (.leaf ⟨((-3105, 2826, -2418), (3090,
    207, -3726), (-2070,
    -3930, -1935)), 0, 6, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0210 : BasePool := (.node gPool1p35_pool35Part0208
    gPool1p35_pool35Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0211 : BasePool := (.node gPool1p35_pool35Part0207
    gPool1p35_pool35Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0212 : BasePool := (.leaf ⟨((1379, -3628, 2900), (-4580,
    -1565,
    220), (772, -2804, -3875)), 1, 1, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0213 : BasePool := (.leaf ⟨((3293, -3076, -1780), (3476,
    3293, 740),
    (740, -1780, 4445)), 1, 1, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0214 : BasePool := (.node gPool1p35_pool35Part0212
    gPool1p35_pool35Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0215 : BasePool := (.leaf ⟨((173, -4840, -136), (3080, 5,
    3740),
    (-3736, -220, 3077)), 1, 2, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0216 : BasePool := (.leaf ⟨((1565, -4420, 1220), (-2924,
    -1955, -3332),
    (3532, 340, -3299)), 1, 2, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0217 : BasePool := (.node gPool1p35_pool35Part0215
    gPool1p35_pool35Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0218 : BasePool := (.node gPool1p35_pool35Part0214
    gPool1p35_pool35Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0219 : BasePool := (.node gPool1p35_pool35Part0211
    gPool1p35_pool35Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0220 : BasePool := (.node gPool1p35_pool35Part0204
    gPool1p35_pool35Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0221 : BasePool := (.leaf ⟨((-3035, -2720,
    2620), (-3776, 2125, -2168), (68, -3400, -3451)), 1, 2, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0222 : BasePool := (.leaf ⟨((485, 4820, 80),
    (-4564, 485, -1552), (-1552, 80, 4589)), 1, 2, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0223 : BasePool := (.node gPool1p35_pool35Part0221
    gPool1p35_pool35Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0224 : BasePool := (.leaf ⟨((3995, 2720, -340),
    (-224, -275, -4832), (-2732, 4000, -101)), 1, 2, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0225 : BasePool := (.leaf ⟨((2555, -2980, 2840), (-604,
    3035, 3728), (-4072, -2320, 1229)), 1, 2, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0226 : BasePool := (.node gPool1p35_pool35Part0224
    gPool1p35_pool35Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0227 : BasePool := (.node gPool1p35_pool35Part0223
    gPool1p35_pool35Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0228 : BasePool := (.leaf ⟨((3077, -136,
    -3740), (-3736, 173, -3080), (220, 4840, 5)), 2, 4, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0229 : BasePool := (.leaf ⟨((1115, -2620, -3920),
    (-1852, 3461, -2840), (4336, 2152, -205)), 2, 4, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0230 : BasePool := (.node gPool1p35_pool35Part0228
    gPool1p35_pool35Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0231 : BasePool := (.leaf ⟨((-1075, 200, 4720),
    (4552, 1339, 980), (-1264, 4652, -485)), 2, 4, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0232 : BasePool := (.leaf ⟨((-355, 340, -4820), (-4828,
    -221, 340), (-196, 4828, 355)), 4, 4, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0233 : BasePool := (.node gPool1p35_pool35Part0231
    gPool1p35_pool35Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0234 : BasePool := (.node gPool1p35_pool35Part0230
    gPool1p35_pool35Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0235 : BasePool := (.node gPool1p35_pool35Part0227
    gPool1p35_pool35Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0236 : BasePool := (.leaf ⟨((-595, -3400,
    -3400), (4600, 595, -1400), (1400, -3400, 3155)), 1, 0, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0237 : BasePool := (.leaf ⟨((3355, 3220, -1360),
    (-2380, 3485, 2380), (2560, -980, 3995)), 2, 0, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0238 : BasePool := (.node gPool1p35_pool35Part0236
    gPool1p35_pool35Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0239 : BasePool := (.leaf ⟨((493, -976, 4720),
    (4624, -1243, -740), (1360, 4580, 805)), 3, 1, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0240 : BasePool := (.leaf ⟨((2145, -2790, 3330), (4230,
    495, -2310), (990, 3930, 2655)), 0, 0, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0241 : BasePool := (.node gPool1p35_pool35Part0239
    gPool1p35_pool35Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0242 : BasePool := (.node gPool1p35_pool35Part0238
    gPool1p35_pool35Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0243 : BasePool := (.leaf ⟨((805, 3332, 3424),
    (-1660, 3451, -2968), (-4480, -680, 1715)), 3, 6, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0244 : BasePool := (.leaf ⟨((2363, -4216, -340), (1816,
    1363, -4280), (3820, 1960, 2245)), 1, 1, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0245 : BasePool := (.node gPool1p35_pool35Part0243
    gPool1p35_pool35Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0246 : BasePool := (.leaf ⟨((-1811, -4352, -1120), (640,
    -1445, 4580), (-4448, 1564, 1115)), 2, 4, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0247 : BasePool := (.leaf ⟨((-3519, -1242, -3090),
    (-2958,
    3231, 2070), (1530, 3390, -3105)), 0, 1, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0248 : BasePool := (.node gPool1p35_pool35Part0246
    gPool1p35_pool35Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0249 : BasePool := (.node gPool1p35_pool35Part0245
    gPool1p35_pool35Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0250 : BasePool := (.node gPool1p35_pool35Part0242
    gPool1p35_pool35Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0251 : BasePool := (.node gPool1p35_pool35Part0235
    gPool1p35_pool35Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0252 : BasePool := (.node gPool1p35_pool35Part0220
    gPool1p35_pool35Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0253 : BasePool := (.node gPool1p35_pool35Part0189
    gPool1p35_pool35Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0254 : BasePool := (.node gPool1p35_pool35Part0126
    gPool1p35_pool35Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0255 : BasePool := (.leaf ⟨((-3035, -2620, -2720),
    (-2980,
    3805, -340), (2320, 1460, -3995)), 3, 0,
    4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0256 : BasePool := (.leaf ⟨((2725, -220, -4000), (-2300,
    3875, -1780), (3280, 2900, 2075)), 4, 0, 16,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0257 : BasePool := (.node gPool1p35_pool35Part0255
    gPool1p35_pool35Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0258 : BasePool := (.leaf ⟨((2529, -3930, -1278), (-4050,
    -2655, 150), (-822, 990, -4671)), 0, 2, 8,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0259 : BasePool := (.leaf ⟨((-2765, -3920, -680), (-3632,
    2149, 2380), (-1624, 1868, -4165)), 1, 1, 4,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0260 : BasePool := (.node gPool1p35_pool35Part0258
    gPool1p35_pool35Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0261 : BasePool := (.node gPool1p35_pool35Part0257
    gPool1p35_pool35Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0262 : BasePool := (.leaf ⟨((-4315, -2020, -880), (1052,
    -3589, 3080), (-1936, 2552, 3635)),
    1, 1, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0263 : BasePool := (.leaf ⟨((-4147, 80, 2504), (-1360,
    3995,
    -2380), (-2104, -2740, -3397)), 1, 2,
    6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0264 : BasePool := (.node gPool1p35_pool35Part0262
    gPool1p35_pool35Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0265 : BasePool := (.leaf ⟨((805, 3424, -3332), (-4480,
    1715, 680), (1660, 2968, 3451)), 1, 6, 4,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0266 : BasePool := (.leaf ⟨((4835, 44, 308), (-220, 3875,
    2900), (-220, -2908, 3869)), 1, 6, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0267 : BasePool := (.node gPool1p35_pool35Part0265
    gPool1p35_pool35Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0268 : BasePool := (.node gPool1p35_pool35Part0264
    gPool1p35_pool35Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0269 : BasePool := (.node gPool1p35_pool35Part0261
    gPool1p35_pool35Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0270 : BasePool := (.leaf ⟨((-4531, 1592, 640), (-1400,
    -4475, 1220), (992, 956, 4645)), 2,
    1, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0271 : BasePool := (.leaf ⟨((-4315, -2020, 880), (1052,
    -3589, -3080), (1936, -2552, 3635)), 2, 1, 11,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0272 : BasePool := (.node gPool1p35_pool35Part0270
    gPool1p35_pool35Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0273 : BasePool := (.leaf ⟨((-763, 4580, -1384), (-3740,
    -1445, -2720), (-2984, 640, 3763)), 1, 2,
    6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0274 : BasePool := (.leaf ⟨((2893, -920, 3776), (3880,
    955,
    -2740), (-224, 4660, 1307)), 2, 3, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0275 : BasePool := (.node gPool1p35_pool35Part0273
    gPool1p35_pool35Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0276 : BasePool := (.node gPool1p35_pool35Part0272
    gPool1p35_pool35Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0277 : BasePool := (.leaf ⟨((1309, -4660, -212), (2788,
    605,
    3916), (-3740, -1180, 2845)), 3, 3,
    18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0278 : BasePool := (.leaf ⟨((-1955, -4420, -340), (2180,
    -635, -4280), (3860, -1880, 2245)), 4, 0, 15,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0279 : BasePool := (.node gPool1p35_pool35Part0277
    gPool1p35_pool35Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0280 : BasePool := (.leaf ⟨((3969, -2142, -1770), (-2742,
    -3519, -1890), (-450, 2550, -4095)), 0, 4,
    3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0281 : BasePool := (.leaf ⟨((3635, -3080, -880), (3080,
    2995, 2240), (-880, -2240, 4205)), 3, 0, 11,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0282 : BasePool := (.node gPool1p35_pool35Part0280
    gPool1p35_pool35Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0283 : BasePool := (.node gPool1p35_pool35Part0279
    gPool1p35_pool35Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0284 : BasePool := (.node gPool1p35_pool35Part0276
    gPool1p35_pool35Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0285 : BasePool := (.node gPool1p35_pool35Part0269
    gPool1p35_pool35Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0286 : BasePool := (.leaf ⟨((-1075, 200, -4720), (2488,
    -4091, -740), (-4016,
    -2588, 805)), 1, 1, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0287 : BasePool := (.leaf ⟨((-763, 4600, 1316), (4760,
    595,
    680), (484, 1400,
    -4613)), 3, 2, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0288 : BasePool := (.node gPool1p35_pool35Part0286
    gPool1p35_pool35Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0289 : BasePool := (.leaf ⟨((3859, -1088, -2720), (320,
    -4315, 2180), (-2912,
    -1916, -3365)), 1, 1, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0290 : BasePool := (.leaf ⟨((4205, 2048, -1264), (-2240,
    4261, -548), (880, 1060,
    4645)), 1, 6, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0291 : BasePool := (.node gPool1p35_pool35Part0289
    gPool1p35_pool35Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0292 : BasePool := (.node gPool1p35_pool35Part0288
    gPool1p35_pool35Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0293 : BasePool := (.leaf ⟨((4845, 0, 0), (0, 741, 4788),
    (0, -4788,
    741)), 0, 5, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0294 : BasePool := (.leaf ⟨((-4165, 1972, 1496), (-2380,
    -3995, -1360), (680, -1904, 4403)),
    3, 5, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0295 : BasePool := (.node gPool1p35_pool35Part0293
    gPool1p35_pool35Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0296 : BasePool := (.leaf ⟨((2945, -3610, -1330), (3838,
    2641, 1330), (-266, -1862, 4465)),
    1, 4, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0297 : BasePool := (.leaf ⟨((1915, 520, 4420), (-520,
    4805,
    -340), (-4420, -340, 1955)), 1, 0, 4,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0298 : BasePool := (.node gPool1p35_pool35Part0296
    gPool1p35_pool35Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0299 : BasePool := (.node gPool1p35_pool35Part0295
    gPool1p35_pool35Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0300 : BasePool := (.node gPool1p35_pool35Part0292
    gPool1p35_pool35Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0301 : BasePool := (.leaf ⟨((1715, 320, 4520), (-4480,
    845,
    1640), (-680, -4760,
    595)), 1, 0, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0302 : BasePool := (.leaf ⟨((-1445, 3740, -2720), (4540,
    605, -1580), (-880, -3020, -3685)),
    3, 0, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0303 : BasePool := (.node gPool1p35_pool35Part0301
    gPool1p35_pool35Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0304 : BasePool := (.leaf ⟨((-1925, 4220, -1400), (-4100,
    -2275, -1220), (-1720, 700,
    4475)), 3, 0, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0305 : BasePool := (.leaf ⟨((-3995, 340, -2720), (2740,
    355,
    -3980), (-80, -4820, -485)),
    1, 0, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0306 : BasePool := (.node gPool1p35_pool35Part0304
    gPool1p35_pool35Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0307 : BasePool := (.node gPool1p35_pool35Part0303
    gPool1p35_pool35Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0308 : BasePool := (.leaf ⟨((4805, -520, 340), (520,
    1915,
    -4420), (340, 4420,
    1955)), 2, 0, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0309 : BasePool := (.leaf ⟨((-485, 4820, -80), (3980,
    355,
    -2740), (-2720, -340, -3995)), 3,
    0, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0310 : BasePool := (.node gPool1p35_pool35Part0308
    gPool1p35_pool35Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0311 : BasePool := (.leaf ⟨((-1445, 3260, -3280), (-3740,
    -2845, -1180), (-2720, 2180,
    3365)), 4, 0, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0312 : BasePool := (.leaf ⟨((3201, 3150, 1818), (-630,
    -1905, 4410), (3582, -3150, -849)),
    0, 2, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0313 : BasePool := (.node gPool1p35_pool35Part0311
    gPool1p35_pool35Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0314 : BasePool := (.node gPool1p35_pool35Part0310
    gPool1p35_pool35Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0315 : BasePool := (.node gPool1p35_pool35Part0307
    gPool1p35_pool35Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0316 : BasePool := (.node gPool1p35_pool35Part0300
    gPool1p35_pool35Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0317 : BasePool := (.node gPool1p35_pool35Part0285
    gPool1p35_pool35Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0318 : BasePool := (.leaf ⟨((1647, 1890, 4146), (-1146,
    -4095, 2322), (4410, -1770, -945)), 0, 2, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0319 : BasePool := (.leaf ⟨((-4767, -594, -630), (810,
    -4305,
    -2070), (-306, -2142, 4335)), 0, 4, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0320 : BasePool := (.node gPool1p35_pool35Part0318
    gPool1p35_pool35Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0321 : BasePool := (.leaf ⟨((-2079, 4122, -1470), (1122,
    -1071, -4590), (-4230, -2310, -495)), 0, 4, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0322 : BasePool := (.leaf ⟨((355, 340, 4820), (2740,
    -3995,
    80), (3980, 2720, -485)), 2, 0, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0323 : BasePool := (.node gPool1p35_pool35Part0321
    gPool1p35_pool35Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0324 : BasePool := (.node gPool1p35_pool35Part0320
    gPool1p35_pool35Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0325 : BasePool := (.leaf ⟨((1445, -1360, 4420), (-4160,
    -2405, 620), (2020, -3980, -1885)), 2, 0, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0326 : BasePool := (.leaf ⟨((1071, -4590, -1122), (4710,
    945,
    630), (-378, -1230, 4671)), 0, 2, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0327 : BasePool := (.node gPool1p35_pool35Part0325
    gPool1p35_pool35Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0328 : BasePool := (.leaf ⟨((255, -2754, 3978), (-3510,
    -2847,
    -1746), (3330, -2790, -2145)), 0, 5, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0329 : BasePool := (.leaf ⟨((3105, -3258, -1794), (-1230,
    -3105,
    3510), (-3510, -1794, -2817)), 0, 5, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0330 : BasePool := (.node gPool1p35_pool35Part0328
    gPool1p35_pool35Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0331 : BasePool := (.node gPool1p35_pool35Part0327
    gPool1p35_pool35Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0332 : BasePool := (.node gPool1p35_pool35Part0324
    gPool1p35_pool35Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0333 : BasePool := (.leaf ⟨((-4257, -126,
    2310), (2310, -495, 4230), (126, 4818, 495)), 0, 1, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0334 : BasePool := (.leaf ⟨((1215, -3630, 2970),
    (-198, -3105, -3714), (4686, 810, -927)), 0, 2, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0335 : BasePool := (.node gPool1p35_pool35Part0333
    gPool1p35_pool35Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0336 : BasePool := (.leaf ⟨((945, -1230, 4590),
    (4698, 945, -714), (-714, 4590, 1377)), 0, 3, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0337 : BasePool := (.leaf ⟨((-827, 364, -4760), (4564,
    1477,
    -680), (1400, -4600, -595)), 1, 1, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0338 : BasePool := (.node gPool1p35_pool35Part0336
    gPool1p35_pool35Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0339 : BasePool := (.node gPool1p35_pool35Part0335
    gPool1p35_pool35Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0340 : BasePool := (.leaf ⟨((485, -4720, 980), (4112,
    -109, -2560), (2516, 1088, 3995)), 1, 1, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0341 : BasePool := (.leaf ⟨((-1883, 1456, -4220), (-4144,
    1133,
    2240), (1660, 4480, 805)), 1, 1, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0342 : BasePool := (.node gPool1p35_pool35Part0340
    gPool1p35_pool35Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0343 : BasePool := (.leaf ⟨((3043, -3476, -1460), (476,
    -1507,
    4580), (-3740, -3020, -605)), 1, 1, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0344 : BasePool := (.leaf ⟨((2963, -1360, 3584), (3280,
    -1445,
    -3260), (1984, 4420, 37)), 1, 2, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0345 : BasePool := (.node gPool1p35_pool35Part0343
    gPool1p35_pool35Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0346 : BasePool := (.node gPool1p35_pool35Part0342
    gPool1p35_pool35Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0347 : BasePool := (.node gPool1p35_pool35Part0339
    gPool1p35_pool35Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0348 : BasePool := (.node gPool1p35_pool35Part0332
    gPool1p35_pool35Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0349 : BasePool := (.leaf ⟨((-1955,
    2380, -3740), (4316, 1955, -1012), (1012, -3740, -2909)), 1, 2, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0350 : BasePool := (.leaf ⟨((845, 320,
    4760), (-1376, 4645, -68), (-4568, -1340, 901)), 1, 2, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0351 : BasePool := (.node gPool1p35_pool35Part0349
    gPool1p35_pool35Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0352 : BasePool := (.leaf ⟨((4835, -220,
    -220), (-44, -3875, 2908), (-308, -2900, -3869)), 1, 2, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0353 : BasePool := (.leaf ⟨((-4573, -340, -1564),
    (-1540, -355, 4580), (-436, 4820, 227)), 1, 2, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0354 : BasePool := (.node gPool1p35_pool35Part0352
    gPool1p35_pool35Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0355 : BasePool := (.node gPool1p35_pool35Part0351
    gPool1p35_pool35Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0356 : BasePool := (.leaf ⟨((-3491, 1060,
    -3188), (812, -4195, -2284), (-3260, -2180, 2845)), 1, 2, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0357 : BasePool := (.leaf ⟨((-571, 3860,
    -2872), (-3628, -2245, -2296), (-3160, 1880, 3155)), 1, 3, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0358 : BasePool := (.node gPool1p35_pool35Part0356
    gPool1p35_pool35Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0359 : BasePool := (.leaf ⟨((3397,
    1720, -2996), (3160, -3245, 1720), (-1396, -3160, -3397)), 1, 3, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0360 : BasePool := (.leaf ⟨((1309,
    -3740, 2788), (-3988, 605, 2684), (-2420, -3020, -2915)), 1, 3, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0361 : BasePool := (.node gPool1p35_pool35Part0359
    gPool1p35_pool35Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0362 : BasePool := (.node gPool1p35_pool35Part0358
    gPool1p35_pool35Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0363 : BasePool := (.node gPool1p35_pool35Part0355
    gPool1p35_pool35Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0364 : BasePool := (.leaf ⟨((1363, -4280, 1816), (-1960,
    -2245, -3820), (4216, 340, -2363)), 1, 3, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0365 : BasePool := (.leaf ⟨((-4763, 880, -116), (80,
    -205,
    -4840), (-884, -4760, 187)), 1, 3, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0366 : BasePool := (.node gPool1p35_pool35Part0364
    gPool1p35_pool35Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0367 : BasePool := (.leaf ⟨((493, -3440, 3376), (1360,
    3355,
    3220), (-4624, 620, 1307)), 1, 3, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0368 : BasePool := (.leaf ⟨((-3043, 2924, -2380), (3076,
    157, -3740), (-2180, -3860, -1955)), 1, 4, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0369 : BasePool := (.node gPool1p35_pool35Part0367
    gPool1p35_pool35Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0370 : BasePool := (.node gPool1p35_pool35Part0366
    gPool1p35_pool35Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0371 : BasePool := (.leaf ⟨((1379, -772, 4580), (-2900,
    -3875, 220), (3628, -2804, -1565)), 1, 4, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0372 : BasePool := (.leaf ⟨((-4499, -368, -1760), (880,
    3685, -3020), (1568, -3124, -3355)), 1, 4, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0373 : BasePool := (.node gPool1p35_pool35Part0371
    gPool1p35_pool35Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0374 : BasePool := (.leaf ⟨((2725, -1244, 3808), (220,
    4645,
    1360), (-4000, -592, 2669)), 1, 5, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0375 : BasePool := (.leaf ⟨((-4475, 1816, 388), (-1720,
    -4435, 920), (700, 712, 4741)), 1, 5, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0376 : BasePool := (.node gPool1p35_pool35Part0374
    gPool1p35_pool35Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0377 : BasePool := (.node gPool1p35_pool35Part0373
    gPool1p35_pool35Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0378 : BasePool := (.node gPool1p35_pool35Part0370
    gPool1p35_pool35Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0379 : BasePool := (.node gPool1p35_pool35Part0363
    gPool1p35_pool35Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0380 : BasePool := (.node gPool1p35_pool35Part0348
    gPool1p35_pool35Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0381 : BasePool := (.node gPool1p35_pool35Part0317
    gPool1p35_pool35Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0382 : BasePool := (.leaf ⟨((2405, -2368, 3476), (-4160,
    -749, 2368),
    (-620, -4160, -2405)), 1, 5, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0383 : BasePool := (.leaf ⟨((-3805, 404, 2972), (-2980,
    35,
    -3820), (-340,
    -4828, 221)), 1, 5, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0384 : BasePool := (.node gPool1p35_pool35Part0382
    gPool1p35_pool35Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0385 : BasePool := (.leaf ⟨((-4195, 140, 2420), (-2180,
    -2333, -3644), (1060,
    -4244, 2083)), 1, 5, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0386 : BasePool := (.leaf ⟨((5, -4840, -220), (3080, 173,
    -3736), (3740, -136,
    3077)), 1, 5, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0387 : BasePool := (.node gPool1p35_pool35Part0385
    gPool1p35_pool35Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0388 : BasePool := (.node gPool1p35_pool35Part0384
    gPool1p35_pool35Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0389 : BasePool := (.leaf ⟨((2845, 1300, 3700), (3260,
    1757,
    -3124),
    (-2180, 4324, 157)), 1, 5, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0390 : BasePool := (.leaf ⟨((-4667, -1256, -340), (-856,
    3917, -2720), (980,
    -2560, -3995)), 2, 1, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0391 : BasePool := (.node gPool1p35_pool35Part0389
    gPool1p35_pool35Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0392 : BasePool := (.leaf ⟨((-1715, 4480, 680), (3808,
    1819,
    -2380),
    (-2456, -308, -4165)), 2, 1, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0393 : BasePool := (.leaf ⟨((-3475, 2000, -2720), (2608,
    4069, -340), (2144,
    -1708, -3995)), 2, 1, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0394 : BasePool := (.node gPool1p35_pool35Part0392
    gPool1p35_pool35Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0395 : BasePool := (.node gPool1p35_pool35Part0391
    gPool1p35_pool35Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0396 : BasePool := (.node gPool1p35_pool35Part0388
    gPool1p35_pool35Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0397 : BasePool := (.leaf ⟨((-2075, 4000, -1780), (-4288,
    -1459, 1720), (884, 2312, 4165)), 2, 1, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0398 : BasePool := (.leaf ⟨((-4573, -1564, 340), (436,
    -227,
    4820), (-1540, 4580, 355)), 2, 1, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0399 : BasePool := (.node gPool1p35_pool35Part0397
    gPool1p35_pool35Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0400 : BasePool := (.leaf ⟨((-4643, 1300, 476), (-1180,
    -2845,
    -3740), (-724, -3700, 3043)), 2, 2, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0401 : BasePool := (.leaf ⟨((2893, -2720, -2776), (-2240,
    -3995,
    1580), (-3176, 340, -3643)), 2, 2, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0402 : BasePool := (.node gPool1p35_pool35Part0400
    gPool1p35_pool35Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0403 : BasePool := (.node gPool1p35_pool35Part0399
    gPool1p35_pool35Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0404 : BasePool := (.leaf ⟨((2245, -4280, -340),
    (4216, 2125, 1088), (-812, -800, 4709)), 2, 2, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0405 : BasePool := (.leaf ⟨((-1307, 3220, -3376), (620,
    -3355, -3440), (-4624, -1360, 493)), 2, 2, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0406 : BasePool := (.node gPool1p35_pool35Part0404
    gPool1p35_pool35Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0407 : BasePool := (.leaf ⟨((3101, 3620, 868), (1268,
    35, -4676), (-3500, 3220, -925)), 2, 2, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0408 : BasePool := (.leaf ⟨((-4499, 880, 1568), (368,
    -3685,
    3124), (1760, 3020, 3355)), 2, 2, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0409 : BasePool := (.node gPool1p35_pool35Part0407
    gPool1p35_pool35Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0410 : BasePool := (.node gPool1p35_pool35Part0406
    gPool1p35_pool35Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0411 : BasePool := (.node gPool1p35_pool35Part0403
    gPool1p35_pool35Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0412 : BasePool := (.node gPool1p35_pool35Part0396
    gPool1p35_pool35Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0413 : BasePool := (.leaf ⟨((1445,
    -4420, 1360), (2236, 1915, 3848), (-4048, -520, 2611)), 2, 2, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0414 : BasePool := (.leaf ⟨((2221, -4280,
    -472), (-4072, -1915, -1796), (1400, 1220, -4475)), 2, 2, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0415 : BasePool := (.node gPool1p35_pool35Part0413
    gPool1p35_pool35Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0416 : BasePool := (.leaf ⟨((-2275,
    1220, -4100), (3796, -1565, -2572), (-1972, -4420, -221)), 2, 2, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0417 : BasePool := (.leaf ⟨((-3707,
    -2600, 1724), (520, -3155, -3640), (3076, -2600, 2693)), 2, 2, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0418 : BasePool := (.node gPool1p35_pool35Part0416
    gPool1p35_pool35Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0419 : BasePool := (.node gPool1p35_pool35Part0415
    gPool1p35_pool35Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0420 : BasePool := (.leaf ⟨((-4091, -2312, -1180),
    (-1640,
    595, 4520), (-2012, 4216, -1285)), 2, 4, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0421 : BasePool := (.leaf ⟨((-2053, -2296, -3740),
    (-3896,
    -947, 2720), (-2020, 4160, -1445)), 2, 4, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0422 : BasePool := (.node gPool1p35_pool35Part0420
    gPool1p35_pool35Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0423 : BasePool := (.leaf ⟨((3749, 3068, -80), (-2300,
    2725,
    -3280), (-2032, 2576, 3565)), 2, 4, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0424 : BasePool := (.leaf ⟨((4069, 1708, 2000), (-340,
    3995,
    -2720), (-2608, 2144, 3475)), 2, 4, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0425 : BasePool := (.node gPool1p35_pool35Part0423
    gPool1p35_pool35Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0426 : BasePool := (.node gPool1p35_pool35Part0422
    gPool1p35_pool35Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0427 : BasePool := (.node gPool1p35_pool35Part0419
    gPool1p35_pool35Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0428 : BasePool := (.leaf ⟨((901, -4568, 1340), (-4760,
    -845, 320), (-68, -1376, -4645)), 2, 4, 17,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0429 : BasePool := (.leaf ⟨((-2669, 2992, 2720), (-1360,
    2405, -3980), (-3808, -2956, -485)), 2, 4, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0430 : BasePool := (.node gPool1p35_pool35Part0428
    gPool1p35_pool35Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0431 : BasePool := (.leaf ⟨((2875, -3476, -1768), (3220,
    3355, -1360), (2200, -368, 4301)), 2, 5, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0432 : BasePool := (.leaf ⟨((485, -3808, 2956), (2720,
    2669,
    2992), (-3980, 1360, 2405)), 2, 5, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0433 : BasePool := (.node gPool1p35_pool35Part0431
    gPool1p35_pool35Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0434 : BasePool := (.node gPool1p35_pool35Part0430
    gPool1p35_pool35Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0435 : BasePool := (.leaf ⟨((4645, 1360, -220), (1360,
    -4403, 1496), (220, -1496, -4603)), 2, 5, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0436 : BasePool := (.leaf ⟨((-3875, -1916, -2188),
    (-1780,
    4445, -740), (2300, 212, -4259)), 2, 5, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0437 : BasePool := (.node gPool1p35_pool35Part0435
    gPool1p35_pool35Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0438 : BasePool := (.leaf ⟨((-3875, 2908, 44), (2900,
    3869,
    -308), (-220, -220, -4835)), 2, 5, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0439 : BasePool := (.leaf ⟨((-4195, -2284, -812), (-2180,
    2845, 3260), (-1060, 3188, -3491)), 2, 5, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0440 : BasePool := (.node gPool1p35_pool35Part0438
    gPool1p35_pool35Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0441 : BasePool := (.node gPool1p35_pool35Part0437
    gPool1p35_pool35Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0442 : BasePool := (.node gPool1p35_pool35Part0434
    gPool1p35_pool35Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0443 : BasePool := (.node gPool1p35_pool35Part0427
    gPool1p35_pool35Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0444 : BasePool := (.node gPool1p35_pool35Part0412
    gPool1p35_pool35Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0445 : BasePool := (.leaf ⟨((3995, 2732, -224), (340,
    -101,
    4832), (2720,
    -4000, -275)), 2, 5, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0446 : BasePool := (.leaf ⟨((-635, 4280, -2180), (-4664,
    -1075, -752), (-1148,
    2000, 4261)), 3, 2, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0447 : BasePool := (.node gPool1p35_pool35Part0445
    gPool1p35_pool35Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0448 : BasePool := (.leaf ⟨((4531, 1400, -992), (-1592,
    4475, -956), (640,
    1220, 4645)), 3, 2, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0449 : BasePool := (.leaf ⟨((2245, -3820, 1960), (4204,
    2405, -128), (-872, 1760,
    4429)), 3, 2, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0450 : BasePool := (.node gPool1p35_pool35Part0448
    gPool1p35_pool35Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0451 : BasePool := (.node gPool1p35_pool35Part0447
    gPool1p35_pool35Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0452 : BasePool := (.leaf ⟨((1573, -4480, 964), (-4000,
    -845, 2600), (-2236,
    -1640, -3973)), 3, 2, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0453 : BasePool := (.leaf ⟨((187, -2380, 4216), (-3020,
    -3355, -1760), (3784,
    -2560, -1613)), 3, 2, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0454 : BasePool := (.node gPool1p35_pool35Part0452
    gPool1p35_pool35Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0455 : BasePool := (.leaf ⟨((3859, 2720, -1088), (2912,
    -3365, 1916),
    (320, -2180, -4315)), 3, 2, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0456 : BasePool := (.leaf ⟨((2797, -640, 3904), (-640,
    4645,
    1220), (-3904,
    -1220, 2597)), 3, 3, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0457 : BasePool := (.node gPool1p35_pool35Part0455
    gPool1p35_pool35Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0458 : BasePool := (.node gPool1p35_pool35Part0454
    gPool1p35_pool35Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0459 : BasePool := (.node gPool1p35_pool35Part0451
    gPool1p35_pool35Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0460 : BasePool := (.leaf ⟨((4301, 1360, -1768), (-368,
    -3355, -3476), (-2200, 3220, -2875)), 3, 3, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0461 : BasePool := (.leaf ⟨((-805, 4480, -1660), (3424,
    1715, 2968), (3332, -680, -3451)), 3, 3, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0462 : BasePool := (.node gPool1p35_pool35Part0460
    gPool1p35_pool35Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0463 : BasePool := (.leaf ⟨((-3181, -3392, -1360),
    (2560, -3355, 2380), (-2608, 844, 3995)), 3, 4, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0464 : BasePool := (.leaf ⟨((-4603, -1496, -220), (-1496,
    4403, 1360), (-220, 1360, -4645)), 3, 4, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0465 : BasePool := (.node gPool1p35_pool35Part0463
    gPool1p35_pool35Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0466 : BasePool := (.node gPool1p35_pool35Part0462
    gPool1p35_pool35Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0467 : BasePool := (.leaf ⟨((251, 2632, -4060),
    (4760, 595, 680), (868, -4024, -2555)), 3, 4, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0468 : BasePool := (.leaf ⟨((-4667, -1144, -620), (-56,
    2483, -4160), (1300, -4000, -2405)), 3, 4, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0469 : BasePool := (.node gPool1p35_pool35Part0467
    gPool1p35_pool35Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0470 : BasePool := (.leaf ⟨((2077, -1636, 4060),
    (-4364, -1123, 1780), (340, -4420, -1955)), 3, 4, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0471 : BasePool := (.leaf ⟨((-3269, -3208, -1580),
    (-3400, 2125, 2720), (-1108, 2944, -3685)), 3, 4, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0472 : BasePool := (.node gPool1p35_pool35Part0470
    gPool1p35_pool35Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0473 : BasePool := (.node gPool1p35_pool35Part0469
    gPool1p35_pool35Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0474 : BasePool := (.node gPool1p35_pool35Part0466
    gPool1p35_pool35Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0475 : BasePool := (.node gPool1p35_pool35Part0459
    gPool1p35_pool35Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0476 : BasePool := (.leaf ⟨((-179, -2728, 4000), (-4840,
    -5,
    -220), (128, -4004, -2725)), 3, 4, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0477 : BasePool := (.leaf ⟨((2333, -3644, 2180), (-4244,
    -2083, 1060), (140, -2420, -4195)), 3, 4, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0478 : BasePool := (.node gPool1p35_pool35Part0476
    gPool1p35_pool35Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0479 : BasePool := (.leaf ⟨((1819, 308, 4480), (-2380,
    4165,
    680), (-3808, -2456, 1715)), 3, 4, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0480 : BasePool := (.leaf ⟨((4445, -1868, 476), (1660,
    3101,
    -3332), (980, 3220, 3485)), 3, 5, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0481 : BasePool := (.node gPool1p35_pool35Part0479
    gPool1p35_pool35Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0482 : BasePool := (.node gPool1p35_pool35Part0478
    gPool1p35_pool35Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0483 : BasePool := (.leaf ⟨((-2995, -56, -3808), (3080,
    -2885, -2380), (-2240, -3892, 1819)), 3, 5, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0484 : BasePool := (.leaf ⟨((-2915, -2788, -2684),
    (-2420,
    -1309, 3988), (-3020, 3740, -605)), 3, 5, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0485 : BasePool := (.node gPool1p35_pool35Part0483
    gPool1p35_pool35Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0486 : BasePool := (.leaf ⟨((4525, 1496, -872), (-1720,
    4165, -1780), (200, 1972, 4421)), 3, 5, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0487 : BasePool := (.leaf ⟨((3685, 2516, 1888), (1580,
    -3995, 2240), (2720, -1088, -3859)), 3, 5, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0488 : BasePool := (.node gPool1p35_pool35Part0486
    gPool1p35_pool35Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0489 : BasePool := (.node gPool1p35_pool35Part0485
    gPool1p35_pool35Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0490 : BasePool := (.node gPool1p35_pool35Part0482
    gPool1p35_pool35Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0491 : BasePool := (.leaf ⟨((4805, 520, -340), (40, 2387,
    4216), (620, -4184, 2363)), 3, 5,
    4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0492 : BasePool := (.leaf ⟨((-2275, -1484, -4012), (4220,
    -35, -2380), (700, -4612, 1309)), 3, 5, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0493 : BasePool := (.node gPool1p35_pool35Part0491
    gPool1p35_pool35Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0494 : BasePool := (.leaf ⟨((4645, -640, -1220), (-640,
    2797, -3904), (1220, 3904, 2597)), 3, 5, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0495 : BasePool := (.leaf ⟨((-3485, 476, -3332), (3220,
    -925, -3500), (-980, -4732, 349)), 3, 5, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0496 : BasePool := (.node gPool1p35_pool35Part0494
    gPool1p35_pool35Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0497 : BasePool := (.node gPool1p35_pool35Part0493
    gPool1p35_pool35Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0498 : BasePool := (.leaf ⟨((3995, -2732, 224), (-340,
    -101,
    4832), (-2720, -4000, -275)), 3, 5,
    18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0499 : BasePool := (.leaf ⟨((1925, -4100, 1720), (1412,
    2341, 4000), (-4216, -1088, 2125)), 4, 1, 6,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0500 : BasePool := (.node gPool1p35_pool35Part0498
    gPool1p35_pool35Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0501 : BasePool := (.leaf ⟨((1445, -3740, -2720), (3428,
    2779, -2000), (3104, -1328, 3475)), 4, 1,
    10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0502 : BasePool := (.leaf ⟨((4091, -2012, -1640), (-1180,
    1285, -4520), (2312, 4216, 595)), 4, 1, 12,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0503 : BasePool := (.node gPool1p35_pool35Part0501
    gPool1p35_pool35Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0504 : BasePool := (.node gPool1p35_pool35Part0500
    gPool1p35_pool35Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0505 : BasePool := (.node gPool1p35_pool35Part0497
    gPool1p35_pool35Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0506 : BasePool := (.node gPool1p35_pool35Part0490
    gPool1p35_pool35Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0507 : BasePool := (.node gPool1p35_pool35Part0475
    gPool1p35_pool35Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0508 : BasePool := (.node gPool1p35_pool35Part0444
    gPool1p35_pool35Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0509 : BasePool := (.node gPool1p35_pool35Part0381
    gPool1p35_pool35Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p35_pool35Part0510 : BasePool := (.node gPool1p35_pool35Part0254
    gPool1p35_pool35Part0509)

/-- Generated certificate root. -/
noncomputable def pool35 : BasePool := gPool1p35_pool35Part0510

theorem pool35_ok : poolValid 17 19 dirs17 dirs19 pool35 = true := by
  decide +kernel

end Sun273568.Quad.Geo1
