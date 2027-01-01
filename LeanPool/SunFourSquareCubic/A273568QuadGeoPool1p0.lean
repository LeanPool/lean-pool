/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable1

/-! # Quad Geo Pool1p0 -/

@[expose] public section

namespace Sun273568.Quad.Geo1
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool0` for the quad geo pool1p0 case. -/
noncomputable abbrev gPool1p0_pool0Part0000 : BasePool := (.leaf ⟨((-1615, -3230, -3230), (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0001 : BasePool := (.leaf ⟨((2907, 3876, 0), (3876, -2907,
    0),
    (0, 0, -4845)), 0, 1, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0002 : BasePool := (.node gPool1p0_pool0Part0000
    gPool1p0_pool0Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0003 : BasePool := (.leaf ⟨((-4845, 0, 0), (0, 2907, 3876),
    (0, 3876,
    -2907)), 0, 5, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0004 : BasePool := (.leaf ⟨((3825, 1530, -2550), (2550,
    -3825,
    1530), (-1530, -2550,
    -3825)), 0, 0, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0005 : BasePool := (.node gPool1p0_pool0Part0003
    gPool1p0_pool0Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0006 : BasePool := (.node gPool1p0_pool0Part0002
    gPool1p0_pool0Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0007 : BasePool := (.leaf ⟨((95, 2090, 4370), (-3610, 2945,
    -1330),
    (-3230, -3230, 1615)), 1, 0, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0008 : BasePool := (.leaf ⟨((4655, -1330, -190), (1330,
    4465,
    1330), (-190,
    -1330, 4655)), 1, 0, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0009 : BasePool := (.node gPool1p0_pool0Part0007
    gPool1p0_pool0Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0010 : BasePool := (.leaf ⟨((4655, 1330, -190), (-1330,
    4465,
    -1330), (-190,
    1330, 4655)), 3, 0, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0011 : BasePool := (.leaf ⟨((4655, 190, -1330), (190, 4655,
    1330), (1330, -1330,
    4465)), 3, 0, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0012 : BasePool := (.node gPool1p0_pool0Part0010
    gPool1p0_pool0Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0013 : BasePool := (.node gPool1p0_pool0Part0009
    gPool1p0_pool0Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0014 : BasePool := (.node gPool1p0_pool0Part0006
    gPool1p0_pool0Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0015 : BasePool := (.leaf ⟨((4165, 2380, -680), (-2380,
    3485,
    -2380), (-680, 2380, 4165)), 1, 0, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0016 : BasePool := (.leaf ⟨((-1955, 2380, -3740), (340,
    -3995,
    -2720),
    (-4420, -1360, 1445)), 1, 0, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0017 : BasePool := (.node gPool1p0_pool0Part0015
    gPool1p0_pool0Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0018 : BasePool := (.leaf ⟨((4165, -2380, -680), (2380,
    3485,
    2380),
    (-680, -2380, 4165)), 3, 0, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0019 : BasePool := (.leaf ⟨((-1955, -4420, 340), (3740,
    -1445,
    2720), (-2380,
    1360, 3995)), 3, 0, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0020 : BasePool := (.node gPool1p0_pool0Part0018
    gPool1p0_pool0Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0021 : BasePool := (.node gPool1p0_pool0Part0017
    gPool1p0_pool0Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0022 : BasePool := (.leaf ⟨((-3363, -3420, -684), (-684,
    -285,
    4788),
    (-3420, 3420, -285)), 0, 2, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0023 : BasePool := (.leaf ⟨((-4275, 2280, 0), (1368, 2565,
    3876), (1824,
    3420, -2907)), 0, 3, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0024 : BasePool := (.node gPool1p0_pool0Part0022
    gPool1p0_pool0Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0025 : BasePool := (.leaf ⟨((2565, 2280, -3420), (-1368,
    4275,
    1824), (3876,
    0, 2907)), 0, 3, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0026 : BasePool := (.leaf ⟨((2907, 3420, 1824), (-3876,
    2565,
    1368), (0, -2280, 4275)),
    0, 3, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0027 : BasePool := (.node gPool1p0_pool0Part0025
    gPool1p0_pool0Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0028 : BasePool := (.node gPool1p0_pool0Part0024
    gPool1p0_pool0Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0029 : BasePool := (.node gPool1p0_pool0Part0021
    gPool1p0_pool0Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0030 : BasePool := (.node gPool1p0_pool0Part0014
    gPool1p0_pool0Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0031 : BasePool := (.leaf ⟨((285, 3420, 3420), (684, 3363,
    -3420),
    (-4788, 684, -285)), 0, 4, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0032 : BasePool := (.leaf ⟨((2907, 1824, -3420), (0, 4275,
    2280), (3876, -1368,
    2565)), 0, 4, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0033 : BasePool := (.node gPool1p0_pool0Part0031
    gPool1p0_pool0Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0034 : BasePool := (.leaf ⟨((-255, -1530, -4590), (-2754,
    3825, -1122), (3978,
    2550, -1071)), 0, 2, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0035 : BasePool := (.leaf ⟨((4335, -1530, -1530), (306,
    3825,
    -2958), (2142, 2550,
    3519)), 0, 3, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0036 : BasePool := (.node gPool1p0_pool0Part0034
    gPool1p0_pool0Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0037 : BasePool := (.node gPool1p0_pool0Part0033
    gPool1p0_pool0Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0038 : BasePool := (.leaf ⟨((-1377, -4590, -714), (1530,
    255,
    -4590), (4386,
    -1530, 1377)), 0, 3, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0039 : BasePool := (.leaf ⟨((-2565, -2280, -3420), (4104,
    -1197, -2280), (228,
    -4104, 2565)), 0, 4, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0040 : BasePool := (.node gPool1p0_pool0Part0038
    gPool1p0_pool0Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0041 : BasePool := (.leaf ⟨((-4275, 1368, -1824), (-2280,
    -2565, 3420), (0,
    3876, 2907)), 0, 6, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0042 : BasePool := (.leaf ⟨((-2565, -3420, 2280), (228,
    2565,
    4104), (-4104, 2280,
    -1197)), 0, 2, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0043 : BasePool := (.node gPool1p0_pool0Part0041
    gPool1p0_pool0Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0044 : BasePool := (.node gPool1p0_pool0Part0040
    gPool1p0_pool0Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0045 : BasePool := (.node gPool1p0_pool0Part0037
    gPool1p0_pool0Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0046 : BasePool := (.leaf ⟨((3857, -2926, 190), (2774,
    3743,
    1330), (-950, -950, 4655)), 2, 4, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0047 : BasePool := (.leaf ⟨((3857, 2774, -950), (2926,
    -3743,
    950),
    (-190, -1330, -4655)), 2, 4, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0048 : BasePool := (.node gPool1p0_pool0Part0046
    gPool1p0_pool0Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0049 : BasePool := (.leaf ⟨((4655, -1330, 190), (-950,
    -3743,
    -2926), (950, 2774, -3857)), 2, 6, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0050 : BasePool := (.leaf ⟨((-1615, -2698, -3686), (3230,
    -3439,
    1102), (-3230, -2090, 2945)), 2, 6, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0051 : BasePool := (.node gPool1p0_pool0Part0049
    gPool1p0_pool0Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0052 : BasePool := (.node gPool1p0_pool0Part0048
    gPool1p0_pool0Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0053 : BasePool := (.leaf ⟨((3857, -190, 2926), (950,
    4655, -950), (-2774, 1330, 3743)), 2, 2, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0054 : BasePool := (.leaf ⟨((-1615, -646, -4522), (-4370,
    1615,
    1330), (1330, 4522, -1121)), 1, 6, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0055 : BasePool := (.node gPool1p0_pool0Part0053
    gPool1p0_pool0Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0056 : BasePool := (.leaf ⟨((-3743, -2926, -950), (-2774,
    3857,
    -950), (1330, -190, -4655)), 3, 4, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0057 : BasePool := (.leaf ⟨((2945, -3230, 2090), (-2090,
    -3553, -2546),
    (3230, 646, -3553)), 3, 6, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0058 : BasePool := (.node gPool1p0_pool0Part0056
    gPool1p0_pool0Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0059 : BasePool := (.node gPool1p0_pool0Part0055
    gPool1p0_pool0Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0060 : BasePool := (.node gPool1p0_pool0Part0052
    gPool1p0_pool0Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0061 : BasePool := (.node gPool1p0_pool0Part0045
    gPool1p0_pool0Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0062 : BasePool := (.node gPool1p0_pool0Part0030
    gPool1p0_pool0Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0063 : BasePool := (.leaf ⟨((1729,
    -190, 4522), (1178, -4655, -646), (4370, 1330, -1615)), 3, 2, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0064 : BasePool := (.leaf ⟨((-95, -4370,
    -2090), (-4826, -95, 418), (-418, 2090, -4351)), 1, 3, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0065 : BasePool := (.node gPool1p0_pool0Part0063
    gPool1p0_pool0Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0066 : BasePool := (.leaf ⟨((-3439, 2090,
    -2698), (-1102, 2945, 3686), (3230, 3230, -1615)), 1, 3, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0067 : BasePool := (.leaf ⟨((2945, 1330, -3610),
    (266, 4465, 1862), (3838, -1330, 2641)), 3, 3, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0068 : BasePool := (.node gPool1p0_pool0Part0066
    gPool1p0_pool0Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0069 : BasePool := (.node gPool1p0_pool0Part0065
    gPool1p0_pool0Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0070 : BasePool := (.leaf ⟨((-1615, -4370,
    -1330), (-646, 1615, -4522), (4522, -1330, -1121)), 3, 3, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0071 : BasePool := (.leaf ⟨((4403, 680, 1904),
    (1496, -4165, -1972), (1360, 2380, -3995)), 1, 2, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0072 : BasePool := (.node gPool1p0_pool0Part0070
    gPool1p0_pool0Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0073 : BasePool := (.leaf ⟨((3859, -2720,
    -1088), (-2720, -3995, 340), (-1088, 340, -4709)), 1, 2, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0074 : BasePool := (.leaf ⟨((-4709, 340, 1088),
    (-340, 3995, -2720), (-1088, -2720, -3859)), 2, 2, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0075 : BasePool := (.node gPool1p0_pool0Part0073
    gPool1p0_pool0Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0076 : BasePool := (.node gPool1p0_pool0Part0072
    gPool1p0_pool0Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0077 : BasePool := (.node gPool1p0_pool0Part0069
    gPool1p0_pool0Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0078 : BasePool := (.leaf ⟨((3995, -1972, -1904), (-2380,
    -4165, -680), (-1360, 1496, -4403)), 2, 6, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0079 : BasePool := (.leaf ⟨((-2125, -1088, -4216), (-2720,
    3995, 340), (3400, 2516, -2363)), 3, 6, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0080 : BasePool := (.node gPool1p0_pool0Part0078
    gPool1p0_pool0Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0081 : BasePool := (.leaf ⟨((-4165, 2312, 884), (680, -595,
    4760), (2380, 4216, 187)), 1, 6, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0082 : BasePool := (.leaf ⟨((3451, -68, 3400), (3332, -901,
    -3400), (680, 4760, -595)), 1, 4, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0083 : BasePool := (.node gPool1p0_pool0Part0081
    gPool1p0_pool0Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0084 : BasePool := (.node gPool1p0_pool0Part0080
    gPool1p0_pool0Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0085 : BasePool := (.leaf ⟨((3995, -1360, 2380), (1904,
    4403,
    -680), (-1972, 1496, 4165)), 2, 4, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0086 : BasePool := (.leaf ⟨((1819, 3808, -2380), (3808,
    -2669,
    -1360), (-2380, -1360, -3995)), 2, 4, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0087 : BasePool := (.node gPool1p0_pool0Part0085
    gPool1p0_pool0Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0088 : BasePool := (.leaf ⟨((3451, 680, -3332), (3400,
    -595,
    3400), (68, -4760, -901)), 3, 2, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0089 : BasePool := (.leaf ⟨((4403, -680, 1904), (-1496,
    -4165,
    1972), (1360, -2380, -3995)), 3, 2, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0090 : BasePool := (.node gPool1p0_pool0Part0088
    gPool1p0_pool0Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0091 : BasePool := (.node gPool1p0_pool0Part0087
    gPool1p0_pool0Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0092 : BasePool := (.node gPool1p0_pool0Part0084
    gPool1p0_pool0Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0093 : BasePool := (.node gPool1p0_pool0Part0077
    gPool1p0_pool0Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0094 : BasePool := (.leaf ⟨((1309, -2380, 4012), (-3740,
    1955,
    2380), (-2788, -3740,
    -1309)), 3, 2, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0095 : BasePool := (.leaf ⟨((-901, -3332, -3400), (68,
    3451,
    -3400), (4760, -680, -595)),
    3, 4, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0096 : BasePool := (.node gPool1p0_pool0Part0094
    gPool1p0_pool0Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0097 : BasePool := (.leaf ⟨((-3105, -3390, -1530), (1230,
    945,
    -4590), (3510, -3330, 255)),
    0, 0, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0098 : BasePool := (.leaf ⟨((-4335, 1530, -1530), (2070,
    1935,
    -3930), (-630, -4170, -2385)), 0, 0,
    8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0099 : BasePool := (.node gPool1p0_pool0Part0097
    gPool1p0_pool0Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0100 : BasePool := (.node gPool1p0_pool0Part0096
    gPool1p0_pool0Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0101 : BasePool := (.leaf ⟨((-2385, -4170, 630), (-3930,
    1935,
    -2070), (1530, -1530,
    -4335)), 0, 0, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0102 : BasePool := (.leaf ⟨((4575, 1530, -450), (-1530,
    3825,
    -2550), (-450, 2550, 4095)),
    0, 0, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0103 : BasePool := (.node gPool1p0_pool0Part0101
    gPool1p0_pool0Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0104 : BasePool := (.leaf ⟨((-4545, 1530, 690), (810, 255,
    4770), (1470, 4590, -495)), 0,
    0, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0105 : BasePool := (.leaf ⟨((-4305, 2070, 810), (810, 3105,
    -3630), (-2070, -3090, -3105)), 0, 0, 11,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0106 : BasePool := (.node gPool1p0_pool0Part0104
    gPool1p0_pool0Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0107 : BasePool := (.node gPool1p0_pool0Part0103
    gPool1p0_pool0Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0108 : BasePool := (.node gPool1p0_pool0Part0100
    gPool1p0_pool0Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0109 : BasePool := (.leaf ⟨((-4545, -690, 1530), (-1470,
    -495,
    -4590), (810, -4770,
    255)), 0, 0, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0110 : BasePool := (.leaf ⟨((-4575, 450, -1530), (450,
    -4095,
    -2550), (-1530, -2550, 3825)),
    0, 0, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0111 : BasePool := (.node gPool1p0_pool0Part0109
    gPool1p0_pool0Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0112 : BasePool := (.leaf ⟨((2655, -3330, 2310), (990,
    -2145,
    -4230), (3930, 2790, -495)),
    0, 0, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0113 : BasePool := (.leaf ⟨((-255, -4590, 1530), (-3330,
    -945,
    -3390), (3510, -1230, -3105)), 0, 0,
    6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0114 : BasePool := (.node gPool1p0_pool0Part0112
    gPool1p0_pool0Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0115 : BasePool := (.node gPool1p0_pool0Part0111
    gPool1p0_pool0Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0116 : BasePool := (.leaf ⟨((4305, -2070, 810), (-810,
    -3105,
    -3630), (2070, 3090,
    -3105)), 0, 0, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0117 : BasePool := (.leaf ⟨((-4335, 1530, -1530), (630,
    -2385,
    -4170), (-2070, -3930,
    1935)), 0, 0, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0118 : BasePool := (.node gPool1p0_pool0Part0116
    gPool1p0_pool0Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0119 : BasePool := (.leaf ⟨((-945, -630, -4710), (4410,
    -1905,
    -630), (-1770,
    -4410, 945)), 0, 0, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0120 : BasePool := (.leaf ⟨((-2175, -3150, -2970), (-4050,
    2655, 150), (1530, 2550,
    -3825)), 0, 0, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0121 : BasePool := (.node gPool1p0_pool0Part0119
    gPool1p0_pool0Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0122 : BasePool := (.node gPool1p0_pool0Part0118
    gPool1p0_pool0Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0123 : BasePool := (.node gPool1p0_pool0Part0115
    gPool1p0_pool0Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0124 : BasePool := (.node gPool1p0_pool0Part0108
    gPool1p0_pool0Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0125 : BasePool := (.node gPool1p0_pool0Part0093
    gPool1p0_pool0Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0126 : BasePool := (.node gPool1p0_pool0Part0062
    gPool1p0_pool0Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0127 : BasePool := (.leaf ⟨((255, 1530,
    4590), (-810, 4545, -1470), (-4770, -690, 495)), 0, 0, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0128 : BasePool := (.leaf ⟨((-255, 4590, 1530),
    (4770, 495, -690), (-810, 1470, -4545)), 0, 0, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0129 : BasePool := (.node gPool1p0_pool0Part0127
    gPool1p0_pool0Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0130 : BasePool := (.leaf ⟨((-3105, 2070, -3090),
    (-810, -4305, -2070), (-3630, -810, 3105)), 0, 0, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0131 : BasePool := (.leaf ⟨((2145, 3330, 2790), (990,
    2655, -3930), (-4230, 2310, 495)), 0, 0, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0132 : BasePool := (.node gPool1p0_pool0Part0130
    gPool1p0_pool0Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0133 : BasePool := (.node gPool1p0_pool0Part0129
    gPool1p0_pool0Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0134 : BasePool := (.leaf ⟨((-2385, 630, -4170),
    (1530, -4335, -1530), (-3930, -2070, 1935)), 0, 0, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0135 : BasePool := (.leaf ⟨((-4545, 810, -1470),
    (-1530, -255, 4590), (690, 4770, 495)), 0, 0, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0136 : BasePool := (.node gPool1p0_pool0Part0134
    gPool1p0_pool0Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0137 : BasePool := (.leaf ⟨((-1905, -630, -4410),
    (-4410, 945, 1770), (630, 4710, -945)), 0, 0, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0138 : BasePool := (.leaf ⟨((4301, 1360, -1768), (-1360,
    -1445, -4420), (-1768, 4420, -901)), 3, 3, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0139 : BasePool := (.node gPool1p0_pool0Part0137
    gPool1p0_pool0Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0140 : BasePool := (.node gPool1p0_pool0Part0136
    gPool1p0_pool0Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0141 : BasePool := (.node gPool1p0_pool0Part0133
    gPool1p0_pool0Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0142 : BasePool := (.leaf ⟨((-4095,
    450, -2550), (-450, 4575, 1530), (2550, 1530, -3825)), 0, 0, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0143 : BasePool := (.leaf ⟨((-3105, -3090,
    -2070), (-3630, 3105, 810), (810, 2070, -4305)), 0, 0, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0144 : BasePool := (.node gPool1p0_pool0Part0142
    gPool1p0_pool0Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0145 : BasePool := (.leaf ⟨((4305, -810,
    -2070), (-2070, -3105, -3090), (-810, 3630, -3105)), 0, 0, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0146 : BasePool := (.leaf ⟨((3105, 3630,
    -810), (-3090, 3105, 2070), (2070, -810, 4305)), 0, 0, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0147 : BasePool := (.node gPool1p0_pool0Part0145
    gPool1p0_pool0Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0148 : BasePool := (.node gPool1p0_pool0Part0144
    gPool1p0_pool0Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0149 : BasePool := (.leaf ⟨((-3105, -1530, -3390), (3510,
    255,
    -3330), (1230, -4590, 945)), 0, 0, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0150 : BasePool := (.leaf ⟨((-2385, -3930, 1530), (4170,
    -1935, 1530), (-630, 2070, 4335)), 0, 0, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0151 : BasePool := (.node gPool1p0_pool0Part0149
    gPool1p0_pool0Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0152 : BasePool := (.leaf ⟨((-3105, -3510, 1230), (-1530,
    -255, -4590), (3390, -3330, -945)), 0, 0, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0153 : BasePool := (.leaf ⟨((3375, 1470, 3150), (1470,
    3375,
    -3150), (-3150, 3150, 1905)), 0, 0, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0154 : BasePool := (.node gPool1p0_pool0Part0152
    gPool1p0_pool0Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0155 : BasePool := (.node gPool1p0_pool0Part0151
    gPool1p0_pool0Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0156 : BasePool := (.node gPool1p0_pool0Part0148
    gPool1p0_pool0Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0157 : BasePool := (.node gPool1p0_pool0Part0141
    gPool1p0_pool0Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0158 : BasePool := (.leaf ⟨((4095, 1890, -1770), (-1170,
    4305,
    1890), (2310, -1170, 4095)),
    0, 0, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0159 : BasePool := (.leaf ⟨((-3105, -3630, -810), (3090,
    -3105, 2070), (-2070, 810, 4305)), 0, 0,
    15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0160 : BasePool := (.node gPool1p0_pool0Part0158
    gPool1p0_pool0Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0161 : BasePool := (.leaf ⟨((1885, 4420, -620), (2020,
    -1445,
    -4160), (-3980, 1360, -2405)), 1,
    0, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0162 : BasePool := (.leaf ⟨((1075, 3400, 3280), (4280,
    -2125,
    800), (2000, 2720, -3475)), 1, 0, 3,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0163 : BasePool := (.node gPool1p0_pool0Part0161
    gPool1p0_pool0Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0164 : BasePool := (.node gPool1p0_pool0Part0160
    gPool1p0_pool0Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0165 : BasePool := (.leaf ⟨((4795, 520, 460), (-680, 4165,
    2380), (-140, -2420, 4195)), 1,
    0, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0166 : BasePool := (.leaf ⟨((-4205, 640, 2320), (640,
    -4205,
    2320), (2320, 2320, 3565)), 1, 0, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0167 : BasePool := (.node gPool1p0_pool0Part0165
    gPool1p0_pool0Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0168 : BasePool := (.leaf ⟨((-4195, 2180, -1060), (2020,
    4315,
    880), (1340, 320, -4645)), 1, 0, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0169 : BasePool := (.leaf ⟨((-3685, -880, 3020), (-2720,
    -1445, -3740), (1580, -4540, 605)), 1, 0, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0170 : BasePool := (.node gPool1p0_pool0Part0168
    gPool1p0_pool0Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0171 : BasePool := (.node gPool1p0_pool0Part0167
    gPool1p0_pool0Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0172 : BasePool := (.node gPool1p0_pool0Part0164
    gPool1p0_pool0Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0173 : BasePool := (.leaf ⟨((805, 1360, 4580), (2240, 3995,
    -1580), (-4220, 2380, 35)), 2,
    0, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0174 : BasePool := (.leaf ⟨((605, 1580, 4540), (3020,
    -3685,
    880), (3740, 2720, -1445)), 2, 0, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0175 : BasePool := (.node gPool1p0_pool0Part0173
    gPool1p0_pool0Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0176 : BasePool := (.leaf ⟨((-3355, 3020, -1760), (620,
    2915,
    3820), (3440, 2420, -2405)), 2, 0, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0177 : BasePool := (.leaf ⟨((-4645, 1220, 640), (220,
    -1565,
    4580), (1360, 4420, 1445)), 2, 0, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0178 : BasePool := (.node gPool1p0_pool0Part0176
    gPool1p0_pool0Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0179 : BasePool := (.node gPool1p0_pool0Part0175
    gPool1p0_pool0Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0180 : BasePool := (.leaf ⟨((-4165, -680, -2380), (1720,
    2555,
    -3740), (1780, -4060, -1955)), 3, 0, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0181 : BasePool := (.leaf ⟨((-3875, 2300, 1780), (-220,
    2725,
    -4000), (-2900, -3280, -2075)), 3, 0, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0182 : BasePool := (.node gPool1p0_pool0Part0180
    gPool1p0_pool0Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0183 : BasePool := (.leaf ⟨((1285, 4520, 1180), (920, 955,
    -4660), (-4580, 1460, -605)), 3, 0, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0184 : BasePool := (.leaf ⟨((-205, 3280, 3560), (-80,
    -3565,
    3280), (4840, 80, 205)), 3, 0, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0185 : BasePool := (.node gPool1p0_pool0Part0183
    gPool1p0_pool0Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0186 : BasePool := (.node gPool1p0_pool0Part0182
    gPool1p0_pool0Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0187 : BasePool := (.node gPool1p0_pool0Part0179
    gPool1p0_pool0Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0188 : BasePool := (.node gPool1p0_pool0Part0172
    gPool1p0_pool0Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0189 : BasePool := (.node gPool1p0_pool0Part0157
    gPool1p0_pool0Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0190 : BasePool := (.leaf ⟨((35, 3220, 3620), (3820, -2245,
    1960), (2980, 2840,
    -2555)), 3, 0, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0191 : BasePool := (.leaf ⟨((-3245, -1720, 3160), (-520,
    4435,
    1880), (-3560, 920,
    -3155)), 3, 0, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0192 : BasePool := (.node gPool1p0_pool0Part0190
    gPool1p0_pool0Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0193 : BasePool := (.leaf ⟨((-2145, -4230, 990), (2790,
    -495,
    3930), (-3330,
    2310, 2655)), 0, 0, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0194 : BasePool := (.leaf ⟨((-3825, -150, -2970), (2550,
    -2655, -3150), (-1530,
    -4050, 2175)), 0, 0, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0195 : BasePool := (.node gPool1p0_pool0Part0193
    gPool1p0_pool0Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0196 : BasePool := (.node gPool1p0_pool0Part0192
    gPool1p0_pool0Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0197 : BasePool := (.leaf ⟨((-485, -2720, -3980), (-80,
    -3995,
    2740), (-4820, 340, 355)), 1, 0, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0198 : BasePool := (.leaf ⟨((1915, 4420, 520), (-4420,
    1955,
    -340),
    (-520, -340, 4805)), 1, 0, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0199 : BasePool := (.node gPool1p0_pool0Part0197
    gPool1p0_pool0Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0200 : BasePool := (.leaf ⟨((4165, -680, 2380), (520, 4795,
    460),
    (-2420, -140, 4195)), 1, 0, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0201 : BasePool := (.leaf ⟨((-3155, -2600, -2600), (-2600,
    -845, 4000),
    (-2600, 4000, -845)), 1, 0, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0202 : BasePool := (.node gPool1p0_pool0Part0200
    gPool1p0_pool0Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0203 : BasePool := (.node gPool1p0_pool0Part0199
    gPool1p0_pool0Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0204 : BasePool := (.node gPool1p0_pool0Part0196
    gPool1p0_pool0Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0205 : BasePool := (.leaf ⟨((4195, -2420, -140),
    (2380, 4165, -680), (460, 520, 4795)), 1, 0, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0206 : BasePool := (.leaf ⟨((-2125, -4000, -1720), (2720,
    275, -4000), (3400, -2720, 2125)), 1, 0, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0207 : BasePool := (.node gPool1p0_pool0Part0205
    gPool1p0_pool0Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0208 : BasePool := (.leaf ⟨((-1565, -1220, -4420), (220,
    4645, -1360), (4580, -640, -1445)), 2, 0, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0209 : BasePool := (.leaf ⟨((3995, -1360, 2380), (-2240,
    805,
    4220), (-1580, -4580, 35)), 2, 0, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0210 : BasePool := (.node gPool1p0_pool0Part0208
    gPool1p0_pool0Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0211 : BasePool := (.node gPool1p0_pool0Part0207
    gPool1p0_pool0Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0212 : BasePool := (.leaf ⟨((4445, -1780, -740), (980,
    485, 4720), (-1660, -4480, 805)), 2, 0, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0213 : BasePool := (.leaf ⟨((3875, 2900, 220), (1780,
    -2075,
    -4000), (-2300, 3280, -2725)), 2, 0, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0214 : BasePool := (.node gPool1p0_pool0Part0212
    gPool1p0_pool0Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0215 : BasePool := (.leaf ⟨((-4685, 1120, -520), (1120,
    2995, -3640), (-520, -3640, -3155)), 2, 0, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0216 : BasePool := (.leaf ⟨((1915, -520, 4420), (520, 4805,
    340), (-4420, 340, 1955)), 3, 0, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0217 : BasePool := (.node gPool1p0_pool0Part0215
    gPool1p0_pool0Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0218 : BasePool := (.node gPool1p0_pool0Part0214
    gPool1p0_pool0Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0219 : BasePool := (.node gPool1p0_pool0Part0211
    gPool1p0_pool0Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0220 : BasePool := (.node gPool1p0_pool0Part0204
    gPool1p0_pool0Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0221 : BasePool := (.leaf ⟨((3355,
    -1360, 3220), (2560, 3995, -980), (-2380, 2380, 3485)), 3, 0, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0222 : BasePool := (.leaf ⟨((-2245, 1960,
    -3820), (2840, -2555, -2980), (-3220, -3620, 35)), 3, 0, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0223 : BasePool := (.node gPool1p0_pool0Part0221
    gPool1p0_pool0Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0224 : BasePool := (.leaf ⟨((-4445, 980,
    1660), (-1780, -485, -4480), (-740, -4720, 805)), 3, 0, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0225 : BasePool := (.leaf ⟨((-4685, -1120, 520),
    (-1120, 2995, -3640), (520, -3640, -3155)), 3, 0, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0226 : BasePool := (.node gPool1p0_pool0Part0224
    gPool1p0_pool0Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0227 : BasePool := (.node gPool1p0_pool0Part0223
    gPool1p0_pool0Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0228 : BasePool := (.leaf ⟨((4795,
    -520, 460), (680, 4165, -2380), (-140, 2420, 4195)), 3, 0, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0229 : BasePool := (.leaf ⟨((-2175, -1530,
    -4050), (4302, -255, -2214), (486, -4590, 1473)), 0, 2, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0230 : BasePool := (.node gPool1p0_pool0Part0228
    gPool1p0_pool0Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0231 : BasePool := (.leaf ⟨((2385, -1530,
    3930), (-2958, -3825, 306), (3006, -2550, -2817)), 0, 2, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0232 : BasePool := (.leaf ⟨((2817, 3510, -1794),
    (-1794, 3105, 3258), (3510, -1230, 3105)), 0, 2, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0233 : BasePool := (.node gPool1p0_pool0Part0231
    gPool1p0_pool0Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0234 : BasePool := (.node gPool1p0_pool0Part0230
    gPool1p0_pool0Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0235 : BasePool := (.node gPool1p0_pool0Part0227
    gPool1p0_pool0Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0236 : BasePool := (.leaf ⟨((2385, 4170, 630), (3582,
    -2385,
    2226), (2226, -630, -4257)), 0, 2, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0237 : BasePool := (.leaf ⟨((-3969,
    -450, -2742), (-1770, 4095, 1890), (2142, 2550, -3519)), 0, 2, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0238 : BasePool := (.node gPool1p0_pool0Part0236
    gPool1p0_pool0Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0239 : BasePool := (.leaf ⟨((-3825, -2970, 150), (-2958,
    3825,
    306), (-306, 150, -4833)), 0, 2, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0240 : BasePool := (.leaf ⟨((-3825,
    1530, 2550), (-1122, 3105, -3546), (-2754, -3390, -2097)), 0, 2, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0241 : BasePool := (.node gPool1p0_pool0Part0239
    gPool1p0_pool0Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0242 : BasePool := (.node gPool1p0_pool0Part0238
    gPool1p0_pool0Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0243 : BasePool := (.leaf ⟨((3519, 1890, 2742), (2550,
    -4095,
    -450), (2142, 1770, -3969)), 0, 2, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0244 : BasePool := (.leaf ⟨((-1071, -4710, -378), (4590,
    -945,
    -1230), (1122, -630, 4671)), 0, 2, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0245 : BasePool := (.node gPool1p0_pool0Part0243
    gPool1p0_pool0Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0246 : BasePool := (.leaf ⟨((4833, 150, 306), (-306, 3825,
    2958), (-150, -2970, 3825)), 0, 3, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0247 : BasePool := (.leaf ⟨((1713, -1530, 4266), (-2034,
    -4335, -738), (4050, -1530, -2175)), 0, 3, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0248 : BasePool := (.node gPool1p0_pool0Part0246
    gPool1p0_pool0Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0249 : BasePool := (.node gPool1p0_pool0Part0245
    gPool1p0_pool0Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0250 : BasePool := (.node gPool1p0_pool0Part0242
    gPool1p0_pool0Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0251 : BasePool := (.node gPool1p0_pool0Part0235
    gPool1p0_pool0Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0252 : BasePool := (.node gPool1p0_pool0Part0220
    gPool1p0_pool0Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0253 : BasePool := (.node gPool1p0_pool0Part0189
    gPool1p0_pool0Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0254 : BasePool := (.node gPool1p0_pool0Part0126
    gPool1p0_pool0Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0255 : BasePool := (.leaf ⟨((-4575, 1530, 450), (-558,
    -255,
    -4806), (-1494, -4590, 417)), 0, 3, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0256 : BasePool := (.leaf ⟨((-4335, -1530, 1530), (738,
    2175,
    4266),
    (-2034, 4050, -1713)), 0, 3, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0257 : BasePool := (.node gPool1p0_pool0Part0255
    gPool1p0_pool0Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0258 : BasePool := (.leaf ⟨((-4257, 2310, 126), (126, 495,
    -4818),
    (-2310, -4230, -495)), 0, 3, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0259 : BasePool := (.leaf ⟨((3681, 2142, 2310), (-42,
    -3519,
    3330), (3150,
    -2550, -2655)), 0, 4, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0260 : BasePool := (.node gPool1p0_pool0Part0258
    gPool1p0_pool0Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0261 : BasePool := (.node gPool1p0_pool0Part0257
    gPool1p0_pool0Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0262 : BasePool := (.leaf ⟨((4767, -306, -810), (-630,
    -4335,
    -2070), (-594, 2142, -4305)), 0, 4, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0263 : BasePool := (.leaf ⟨((4833, 306, 150), (-150, 3825,
    -2970),
    (-306, 2958, 3825)), 0, 4, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0264 : BasePool := (.node gPool1p0_pool0Part0262
    gPool1p0_pool0Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0265 : BasePool := (.leaf ⟨((-495, -4590, 1470), (-3414,
    1377,
    3150),
    (-3402, -714, -3375)), 0, 4, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0266 : BasePool := (.leaf ⟨((3681, 2142, -2310), (-42,
    -3519,
    -3330),
    (-3150, 2550, -2655)), 0, 4, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0267 : BasePool := (.node gPool1p0_pool0Part0265
    gPool1p0_pool0Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0268 : BasePool := (.node gPool1p0_pool0Part0264
    gPool1p0_pool0Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0269 : BasePool := (.node gPool1p0_pool0Part0261
    gPool1p0_pool0Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0270 : BasePool := (.leaf ⟨((1473, 486, 4590),
    (-4050, -2175, 1530), (2214, -4302, -255)), 0, 4, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0271 : BasePool := (.leaf ⟨((-4575, -450, 1530), (-954,
    4497, -1530), (-1278, -1746, -4335)), 0, 4, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0272 : BasePool := (.node gPool1p0_pool0Part0270
    gPool1p0_pool0Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0273 : BasePool := (.leaf ⟨((3519, -42, -3330),
    (2142, -3681, 2310), (-2550, -3150, -2655)), 0, 4, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0274 : BasePool := (.leaf ⟨((4545, -1662, -234),
    (-1530, -3825, -2550), (690, 2466, -4113)), 0, 6, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0275 : BasePool := (.node gPool1p0_pool0Part0273
    gPool1p0_pool0Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0276 : BasePool := (.node gPool1p0_pool0Part0272
    gPool1p0_pool0Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0277 : BasePool := (.leaf ⟨((-945,
    -2466, -4062), (4710, 63, -1134), (630, -4170, 2385)), 0, 6, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0278 : BasePool := (.leaf ⟨((-4305, -1890,
    1170), (810, 1041, 4662), (-2070, 4338, -609)), 0, 6, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0279 : BasePool := (.node gPool1p0_pool0Part0277
    gPool1p0_pool0Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0280 : BasePool := (.leaf ⟨((4335, -2142,
    306), (2070, 4305, 810), (-630, -594, 4767)), 0, 6, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0281 : BasePool := (.leaf ⟨((3825, -2958, -306),
    (-1530, -2385, 3930), (-2550, -3006, -2817)), 0, 6, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0282 : BasePool := (.node gPool1p0_pool0Part0280
    gPool1p0_pool0Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0283 : BasePool := (.node gPool1p0_pool0Part0279
    gPool1p0_pool0Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0284 : BasePool := (.node gPool1p0_pool0Part0276
    gPool1p0_pool0Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0285 : BasePool := (.node gPool1p0_pool0Part0269
    gPool1p0_pool0Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0286 : BasePool := (.leaf ⟨((3825, -306, 2958), (-2550,
    -2817,
    3006), (1530, -3930, -2385)), 0, 6, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0287 : BasePool := (.leaf ⟨((-255, -558, -4806), (1530,
    -4575,
    450), (-4590, -1494, 417)), 0, 6, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0288 : BasePool := (.node gPool1p0_pool0Part0286
    gPool1p0_pool0Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0289 : BasePool := (.leaf ⟨((845, 320, 4760), (4480, -1715,
    -680), (1640, 4520, -595)), 1, 0, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0290 : BasePool := (.leaf ⟨((3995,
    -2380, -1360), (-1580, -35, -4580), (2240, 4220, -805)), 1, 0, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0291 : BasePool := (.node gPool1p0_pool0Part0289
    gPool1p0_pool0Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0292 : BasePool := (.node gPool1p0_pool0Part0288
    gPool1p0_pool0Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0293 : BasePool := (.leaf ⟨((-2845, -3700, -1300), (1300,
    -2405, 4000), (-3700, 2000, 2405)), 1, 0, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0294 : BasePool := (.leaf ⟨((2555, -2980, 2840), (3620, 35,
    -3220), (1960, 3820, 2245)), 1, 0, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0295 : BasePool := (.node gPool1p0_pool0Part0293
    gPool1p0_pool0Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0296 : BasePool := (.leaf ⟨((4795, 460, -520), (-140, 4195,
    2420), (680, -2380, 4165)), 2, 0, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0297 : BasePool := (.leaf ⟨((1115,
    4580, 1120), (2620, 355, -4060), (-3920, 1540, -2395)), 2, 0, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0298 : BasePool := (.node gPool1p0_pool0Part0296
    gPool1p0_pool0Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0299 : BasePool := (.node gPool1p0_pool0Part0295
    gPool1p0_pool0Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0300 : BasePool := (.node gPool1p0_pool0Part0292
    gPool1p0_pool0Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0301 : BasePool := (.leaf ⟨((-2245, 1880, -3860), (4280,
    635,
    -2180), (-340, -4420, -1955)), 2, 0, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0302 : BasePool := (.leaf ⟨((3995, -340, -2720), (1460,
    -3805,
    2620), (-2320, -2980, -3035)), 2, 0, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0303 : BasePool := (.node gPool1p0_pool0Part0301
    gPool1p0_pool0Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0304 : BasePool := (.leaf ⟨((275, -2720, -4000), (4000,
    -2125,
    1720), (-2720, -3400, 2125)), 3, 0, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0305 : BasePool := (.leaf ⟨((595, 1400, 4600), (3400, 3155,
    -1400), (-3400, 3400, -595)), 3, 0, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0306 : BasePool := (.node gPool1p0_pool0Part0304
    gPool1p0_pool0Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0307 : BasePool := (.node gPool1p0_pool0Part0303
    gPool1p0_pool0Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0308 : BasePool := (.leaf ⟨((-4165, 520, 2420), (-680,
    -4795,
    -140), (2380, -460, 4195)), 3, 0, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0309 : BasePool := (.leaf ⟨((-4575, 1530, -450), (-558,
    -255,
    4806), (1494, 4590, 417)), 0, 2, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0310 : BasePool := (.node gPool1p0_pool0Part0308
    gPool1p0_pool0Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0311 : BasePool := (.leaf ⟨((2385, 3930, 1530), (-1998,
    -495,
    4386), (3714, -2790, 1377)), 0, 2, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0312 : BasePool := (.leaf ⟨((-2415,
    -2970, -2970), (-4158, 2175, 1206), (594, 3150, -3633)), 0, 2, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0313 : BasePool := (.node gPool1p0_pool0Part0311
    gPool1p0_pool0Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0314 : BasePool := (.node gPool1p0_pool0Part0310
    gPool1p0_pool0Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0315 : BasePool := (.node gPool1p0_pool0Part0307
    gPool1p0_pool0Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0316 : BasePool := (.node gPool1p0_pool0Part0300
    gPool1p0_pool0Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0317 : BasePool := (.node gPool1p0_pool0Part0285
    gPool1p0_pool0Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0318 : BasePool := (.leaf ⟨((1377, 4590, -714), (3414,
    -495,
    3402), (3150, -1470, -3375)),
    0, 2, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0319 : BasePool := (.leaf ⟨((-2655, -3330, 2310), (-3738,
    945,
    -2934), (1566, -3390, -3087)), 0, 2,
    7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0320 : BasePool := (.node gPool1p0_pool0Part0318
    gPool1p0_pool0Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0321 : BasePool := (.leaf ⟨((801, 3930, 2718), (4770, -495,
    -690), (-282, 2790, -3951)), 0, 2, 10,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0322 : BasePool := (.leaf ⟨((3873, -1890, 2214), (-2214,
    -4305, 198), (1890, -1170, -4305)), 0, 2, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0323 : BasePool := (.node gPool1p0_pool0Part0321
    gPool1p0_pool0Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0324 : BasePool := (.node gPool1p0_pool0Part0320
    gPool1p0_pool0Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0325 : BasePool := (.leaf ⟨((-4671, 990, 822), (150, -2655,
    4050), (1278, 3930, 2529)), 0, 2, 11,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0326 : BasePool := (.leaf ⟨((-63, 4170, 2466), (1134,
    -2385,
    4062), (4710, 630, -945)), 0, 2, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0327 : BasePool := (.node gPool1p0_pool0Part0325
    gPool1p0_pool0Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0328 : BasePool := (.leaf ⟨((-4497, -450, -1746), (954,
    -4575,
    -1278), (-1530, -1530, 4335)), 0, 2, 14,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0329 : BasePool := (.leaf ⟨((-1551, -4590, 18), (810, -255,
    4770), (-4518, 1530, 849)), 0, 3, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0330 : BasePool := (.node gPool1p0_pool0Part0328
    gPool1p0_pool0Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0331 : BasePool := (.node gPool1p0_pool0Part0327
    gPool1p0_pool0Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0332 : BasePool := (.node gPool1p0_pool0Part0324
    gPool1p0_pool0Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0333 : BasePool := (.leaf ⟨((-3519, -2550, 2142), (-1890,
    4095, 1770), (-2742, 450, -3969)),
    0, 3, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0334 : BasePool := (.leaf ⟨((1647, 4410, -1146), (-4146,
    945,
    -2322), (-1890, 1770, 4095)), 0, 3, 7,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0335 : BasePool := (.node gPool1p0_pool0Part0333
    gPool1p0_pool0Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0336 : BasePool := (.leaf ⟨((-4671, 1230, 378), (630, 945,
    4710), (1122, 4590, -1071)), 0, 3, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0337 : BasePool := (.leaf ⟨((1215, 2970, 3630), (-1122,
    3825,
    -2754), (-4554, -150, 1647)), 0, 3, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0338 : BasePool := (.node gPool1p0_pool0Part0336
    gPool1p0_pool0Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0339 : BasePool := (.node gPool1p0_pool0Part0335
    gPool1p0_pool0Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0340 : BasePool := (.leaf ⟨((3873, -1890, -2214), (-2214,
    -4305, -198), (-1890, 1170, -4305)), 0,
    3, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0341 : BasePool := (.leaf ⟨((4257, 2310, -126), (-126, 495,
    4818), (2310, -4230, 495)), 0, 3, 16,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0342 : BasePool := (.node gPool1p0_pool0Part0340
    gPool1p0_pool0Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0343 : BasePool := (.leaf ⟨((-4335, 2070, 630), (2142,
    4305,
    594), (-306, 810, -4767)), 0, 3, 18,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0344 : BasePool := (.leaf ⟨((3519, -3090, -1242), (-1530,
    -3105, 3390), (-2958, -2070, -3231)), 0, 3, 18,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0345 : BasePool := (.node gPool1p0_pool0Part0343
    gPool1p0_pool0Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0346 : BasePool := (.node gPool1p0_pool0Part0342
    gPool1p0_pool0Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0347 : BasePool := (.node gPool1p0_pool0Part0339
    gPool1p0_pool0Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0348 : BasePool := (.node gPool1p0_pool0Part0332
    gPool1p0_pool0Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0349 : BasePool := (.leaf ⟨((4671, 1122, 630), (378, 1071,
    -4710), (-1230,
    4590, 945)), 0, 4, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0350 : BasePool := (.leaf ⟨((4335, -1530, -1530), (1746,
    4497,
    450), (1278, -954,
    4575)), 0, 4, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0351 : BasePool := (.node gPool1p0_pool0Part0349
    gPool1p0_pool0Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0352 : BasePool := (.leaf ⟨((-2655, -2310, -3330), (1566,
    3087, -3390), (3738,
    -2934, -945)), 0, 4, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0353 : BasePool := (.leaf ⟨((4497, -1746, -450), (-1530,
    -4335, 1530), (-954, -1278,
    -4575)), 0, 4, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0354 : BasePool := (.node gPool1p0_pool0Part0352
    gPool1p0_pool0Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0355 : BasePool := (.node gPool1p0_pool0Part0351
    gPool1p0_pool0Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0356 : BasePool := (.leaf ⟨((-3825, 2550, 1530), (-306,
    -2817,
    3930),
    (2958, 3006, 2385)), 0, 4, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0357 : BasePool := (.leaf ⟨((-4095, -2550, -450), (-1890,
    3519, -2742),
    (1770, -2142, -3969)), 0, 6, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0358 : BasePool := (.node gPool1p0_pool0Part0356
    gPool1p0_pool0Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0359 : BasePool := (.leaf ⟨((-4545, 1530, -690), (690,
    3519,
    3258),
    (1530, 2958, -3519)), 0, 6, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0360 : BasePool := (.leaf ⟨((-4095, 282, 2574), (-1170,
    4095,
    -2310), (-2310,
    -2574, -3393)), 0, 6, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0361 : BasePool := (.node gPool1p0_pool0Part0359
    gPool1p0_pool0Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0362 : BasePool := (.node gPool1p0_pool0Part0358
    gPool1p0_pool0Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0363 : BasePool := (.node gPool1p0_pool0Part0355
    gPool1p0_pool0Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0364 : BasePool := (.leaf ⟨((4545, 234, -1662), (690, 4113,
    2466), (1530, -2550, 3825)), 0, 6, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0365 : BasePool := (.leaf ⟨((4335, 306, 2142), (630, -4767,
    -594),
    (2070, 810, -4305)), 0, 6, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0366 : BasePool := (.node gPool1p0_pool0Part0364
    gPool1p0_pool0Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0367 : BasePool := (.leaf ⟨((4575, 558, -1494), (-1530,
    255,
    -4590),
    (-450, 4806, 417)), 0, 6, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0368 : BasePool := (.leaf ⟨((4545, 1470, -810), (-810,
    3969,
    2658), (1470,
    -2358, 3969)), 0, 6, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0369 : BasePool := (.node gPool1p0_pool0Part0367
    gPool1p0_pool0Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0370 : BasePool := (.node gPool1p0_pool0Part0366
    gPool1p0_pool0Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0371 : BasePool := (.leaf ⟨((-3825, 2754, -1122), (-2550,
    -2097,
    3546), (1530, 3390, 3105)), 0, 6, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0372 : BasePool := (.leaf ⟨((-1955, 1780, -4060), (2380,
    4165,
    680),
    (3740, -1720, -2555)), 2, 0, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0373 : BasePool := (.node gPool1p0_pool0Part0371
    gPool1p0_pool0Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0374 : BasePool := (.leaf ⟨((-4575, 1530, 450), (-1278,
    -4335,
    1746), (954, 1530, 4497)), 0, 2, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0375 : BasePool := (.leaf ⟨((-3279, 1530, -3222), (3330,
    -255,
    -3510),
    (-1278, -4590, -879)), 0, 2, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0376 : BasePool := (.node gPool1p0_pool0Part0374
    gPool1p0_pool0Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0377 : BasePool := (.node gPool1p0_pool0Part0373
    gPool1p0_pool0Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0378 : BasePool := (.node gPool1p0_pool0Part0370
    gPool1p0_pool0Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0379 : BasePool := (.node gPool1p0_pool0Part0363
    gPool1p0_pool0Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0380 : BasePool := (.node gPool1p0_pool0Part0348
    gPool1p0_pool0Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0381 : BasePool := (.node gPool1p0_pool0Part0317
    gPool1p0_pool0Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0382 : BasePool := (.leaf ⟨((-2511, 3630, -1998), (3510,
    3105,
    1230), (2202, -810, -4239)), 0, 2, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0383 : BasePool := (.leaf ⟨((1473,
    4050, 2214), (486, 2175, -4302), (-4590, 1530, 255)), 0, 2, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0384 : BasePool := (.node gPool1p0_pool0Part0382
    gPool1p0_pool0Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0385 : BasePool := (.leaf ⟨((-4113,
    690, 2466), (234, -4545, 1662), (2550, 1530, 3825)), 0, 2, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0386 : BasePool := (.leaf ⟨((-927, -4170,
    -2286), (4014, -1935, 1902), (-2550, -1530, 3825)), 0, 2, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0387 : BasePool := (.node gPool1p0_pool0Part0385
    gPool1p0_pool0Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0388 : BasePool := (.node gPool1p0_pool0Part0384
    gPool1p0_pool0Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0389 : BasePool := (.leaf ⟨((-2175, -2970, -3150), (-4158,
    2415, 594), (1206, 2970, -3633)), 0, 3, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0390 : BasePool := (.leaf ⟨((-2847, -2754, -2790), (-3510,
    255, 3330), (-1746, 3978, -2145)), 0, 4, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0391 : BasePool := (.node gPool1p0_pool0Part0389
    gPool1p0_pool0Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0392 : BasePool := (.leaf ⟨((-3951, 2718, 690), (282, -801,
    4770), (2790, 3930, 495)), 0, 4, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0393 : BasePool := (.leaf ⟨((-4497, 1746, -450), (1530,
    4335,
    1530), (954, 1278, -4575)), 0, 4, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0394 : BasePool := (.node gPool1p0_pool0Part0392
    gPool1p0_pool0Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0395 : BasePool := (.node gPool1p0_pool0Part0391
    gPool1p0_pool0Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0396 : BasePool := (.node gPool1p0_pool0Part0388
    gPool1p0_pool0Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0397 : BasePool := (.leaf ⟨((4305, 810, -2070), (-594,
    4767,
    630), (2142, -306, 4335)), 0, 4, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0398 : BasePool := (.leaf ⟨((1935, 2070, 3930), (-4254,
    2097,
    990), (-1278, -3846, 2655)), 0, 4, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0399 : BasePool := (.node gPool1p0_pool0Part0397
    gPool1p0_pool0Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0400 : BasePool := (.leaf ⟨((1905, 4410, -630), (-3906,
    1983,
    2070), (2142, -306, 4335)), 0, 4, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0401 : BasePool := (.leaf ⟨((3519, -1242, 3090), (-2958,
    -3231, 2070), (1530, -3390, -3105)), 0, 4, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0402 : BasePool := (.node gPool1p0_pool0Part0400
    gPool1p0_pool0Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0403 : BasePool := (.node gPool1p0_pool0Part0399
    gPool1p0_pool0Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0404 : BasePool := (.leaf ⟨((3105, -1122, 3546), (1530,
    -3825,
    -2550), (3390, 2754, -2097)), 0, 6, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0405 : BasePool := (.leaf ⟨((4095, -1170, 2310), (-2550,
    -1071, 3978), (-450, -4578, -1521)), 0, 6, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0406 : BasePool := (.node gPool1p0_pool0Part0404
    gPool1p0_pool0Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0407 : BasePool := (.leaf ⟨((4335, 306, 2142), (2070,
    -1983,
    -3906), (630, 4410, -1905)), 0, 6, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0408 : BasePool := (.leaf ⟨((2125, -2720, 3400), (3776,
    3035,
    68), (-2168, 2620, 3451)), 1, 2, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0409 : BasePool := (.node gPool1p0_pool0Part0407
    gPool1p0_pool0Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0410 : BasePool := (.node gPool1p0_pool0Part0406
    gPool1p0_pool0Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0411 : BasePool := (.node gPool1p0_pool0Part0403
    gPool1p0_pool0Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0412 : BasePool := (.node gPool1p0_pool0Part0396
    gPool1p0_pool0Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0413 : BasePool := (.leaf ⟨((-4531, 1400, 992), (-1592,
    -4475,
    -956), (640, -1220, 4645)),
    1, 2, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0414 : BasePool := (.leaf ⟨((-3995, -2720, 340), (2144,
    -3475,
    -2608), (1708, -2000, 4069)), 1, 2,
    8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0415 : BasePool := (.node gPool1p0_pool0Part0413
    gPool1p0_pool0Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0416 : BasePool := (.leaf ⟨((1627, 4540, -464), (-4420,
    1445,
    -1360), (-1136, 880, 4627)), 1, 2,
    9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0417 : BasePool := (.leaf ⟨((-1715, -320, -4520), (-2144,
    4315, 508), (3992, 2180, -1669)), 1, 2, 9,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0418 : BasePool := (.node gPool1p0_pool0Part0416
    gPool1p0_pool0Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0419 : BasePool := (.node gPool1p0_pool0Part0415
    gPool1p0_pool0Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0420 : BasePool := (.leaf ⟨((2725, 3280, -2300), (-2576,
    3565,
    2032), (3068, 80, 3749)), 1,
    2, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0421 : BasePool := (.leaf ⟨((4333, 1120, -1856), (1120,
    2395,
    4060), (1856, -4060, 1883)), 1, 2, 11,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0422 : BasePool := (.node gPool1p0_pool0Part0420
    gPool1p0_pool0Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0423 : BasePool := (.leaf ⟨((-1715, -4520, -320), (3176,
    -955,
    -3532), (3232, -1460, 3301)), 1, 2,
    11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0424 : BasePool := (.leaf ⟨((-2333, -140, -4244), (2180,
    -4195, -1060), (-3644, -2420, 2083)), 1, 2, 12,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0425 : BasePool := (.node gPool1p0_pool0Part0423
    gPool1p0_pool0Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0426 : BasePool := (.node gPool1p0_pool0Part0422
    gPool1p0_pool0Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0427 : BasePool := (.node gPool1p0_pool0Part0419
    gPool1p0_pool0Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0428 : BasePool := (.leaf ⟨((-1819, 2240, -3892), (3808,
    2995,
    -56), (2380, -3080,
    -2885)), 1, 2, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0429 : BasePool := (.leaf ⟨((3365, 2720, 2180), (-1024,
    -2125,
    4232), (3332, -3400,
    -901)), 1, 3, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0430 : BasePool := (.node gPool1p0_pool0Part0428
    gPool1p0_pool0Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0431 : BasePool := (.leaf ⟨((1925, 4220, 1400), (-3836,
    805,
    2848), (2248, -2240,
    3661)), 1, 3, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0432 : BasePool := (.leaf ⟨((-3763, -640, 2984), (2720,
    1445,
    3740), (-1384, 4580, -763)),
    1, 3, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0433 : BasePool := (.node gPool1p0_pool0Part0431
    gPool1p0_pool0Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0434 : BasePool := (.node gPool1p0_pool0Part0430
    gPool1p0_pool0Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0435 : BasePool := (.leaf ⟨((-1309, 2420, -3988), (2788,
    -2915, -2684), (-3740,
    -3020, -605)), 1, 3, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0436 : BasePool := (.leaf ⟨((1627, -1136, 4420), (464,
    -4627,
    -1360), (4540, 880,
    -1445)), 1, 4, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0437 : BasePool := (.node gPool1p0_pool0Part0435
    gPool1p0_pool0Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0438 : BasePool := (.leaf ⟨((-4805, 340, 520), (212, 4709,
    -1120), (-584, -1088,
    -4685)), 1, 4, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0439 : BasePool := (.leaf ⟨((-3323, 1564, 3160), (3236,
    3077,
    1880), (-1400, 3400, -3155)),
    1, 4, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0440 : BasePool := (.node gPool1p0_pool0Part0438
    gPool1p0_pool0Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0441 : BasePool := (.node gPool1p0_pool0Part0437
    gPool1p0_pool0Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0442 : BasePool := (.node gPool1p0_pool0Part0434
    gPool1p0_pool0Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0443 : BasePool := (.node gPool1p0_pool0Part0427
    gPool1p0_pool0Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0444 : BasePool := (.node gPool1p0_pool0Part0412
    gPool1p0_pool0Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0445 : BasePool := (.leaf ⟨((-3101, -3332, 1660), (3220,
    -3485, -980), (1868, 476, 4445)), 1, 4, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0446 : BasePool := (.leaf ⟨((3917, -256, 2840), (-2144,
    2917,
    3220), (-1880, -3860, 2245)), 1, 4, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0447 : BasePool := (.node gPool1p0_pool0Part0445
    gPool1p0_pool0Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0448 : BasePool := (.leaf ⟨((2629, 1228, 3880), (-3020,
    3685,
    880), (-2728, -2896, 2765)), 1, 4, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0449 : BasePool := (.leaf ⟨((-4667, 856, -980), (-1256,
    -3917,
    2560),
    (-340, 2720, 3995)), 1, 4, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0450 : BasePool := (.node gPool1p0_pool0Part0448
    gPool1p0_pool0Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0451 : BasePool := (.node gPool1p0_pool0Part0447
    gPool1p0_pool0Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0452 : BasePool := (.leaf ⟨((-2387, -4184, 520), (4216,
    -2363,
    340), (-40, 620, 4805)), 1, 4, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0453 : BasePool := (.leaf ⟨((2405, 4160, 620), (2368, -749,
    -4160), (-3476,
    2368, -2405)), 1, 4, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0454 : BasePool := (.node gPool1p0_pool0Part0452
    gPool1p0_pool0Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0455 : BasePool := (.leaf ⟨((4333, -2144, -320), (-2144,
    -4133, -1340),
    (320, 1340, -4645)), 1, 4, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0456 : BasePool := (.leaf ⟨((4091, -2488, 740), (-200,
    1075,
    4720), (-2588,
    -4016, 805)), 1, 4, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0457 : BasePool := (.node gPool1p0_pool0Part0455
    gPool1p0_pool0Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0458 : BasePool := (.node gPool1p0_pool0Part0454
    gPool1p0_pool0Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0459 : BasePool := (.node gPool1p0_pool0Part0451
    gPool1p0_pool0Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0460 : BasePool := (.leaf ⟨((4261, -2048, 1060), (-2240,
    -4205, 880), (548, -1264, -4645)), 1, 4, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0461 : BasePool := (.leaf ⟨((-4403, -296, -2000), (1496,
    2747,
    -3700), (1360, -3980, -2405)), 1, 4, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0462 : BasePool := (.node gPool1p0_pool0Part0460
    gPool1p0_pool0Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0463 : BasePool := (.leaf ⟨((-2875, 3476, -1768), (-3220,
    -3355, -1360), (-2200, 368, 4301)), 1, 6, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0464 : BasePool := (.leaf ⟨((-3365, 1024, -3332), (2720,
    -2125,
    -3400), (-2180, -4232, 901)), 1, 6, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0465 : BasePool := (.node gPool1p0_pool0Part0463
    gPool1p0_pool0Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0466 : BasePool := (.node gPool1p0_pool0Part0462
    gPool1p0_pool0Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0467 : BasePool := (.leaf ⟨((-205, -1432, -4624),
    (-4760, 901, -68), (880, 4540, -1445)), 1, 6, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0468 : BasePool := (.leaf ⟨((1285, 3112, 3484), (-4520,
    1741, 112), (-1180, -3280, 3365)), 1, 6, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0469 : BasePool := (.node gPool1p0_pool0Part0467
    gPool1p0_pool0Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0470 : BasePool := (.leaf ⟨((4205, -880, 2240), (-2320,
    -283, 4244), (-640, -4756, -667)), 1, 6, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0471 : BasePool := (.leaf ⟨((4645, -320, -1340), (320,
    -4333,
    2144), (-1340, -2144, -4133)), 1, 6, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0472 : BasePool := (.node gPool1p0_pool0Part0470
    gPool1p0_pool0Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0473 : BasePool := (.node gPool1p0_pool0Part0469
    gPool1p0_pool0Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0474 : BasePool := (.node gPool1p0_pool0Part0466
    gPool1p0_pool0Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0475 : BasePool := (.node gPool1p0_pool0Part0459
    gPool1p0_pool0Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0476 : BasePool := (.leaf ⟨((-3485,
    -476, -3332), (-980, -4445, 1660), (-3220, 1868, 3101)), 1, 6, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0477 : BasePool := (.leaf ⟨((1955, 4148,
    -1564), (4060, -989, 2452), (1780, -2300, -3875)), 1, 6, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0478 : BasePool := (.node gPool1p0_pool0Part0476
    gPool1p0_pool0Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0479 : BasePool := (.leaf ⟨((4445,
    -1780, 740), (740, 3293, 3476), (-1780, -3076, 3293)), 1, 6, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0480 : BasePool := (.leaf ⟨((2125, -1928,
    3904), (-3400, 1979, 2828), (-2720, -3980, -485)), 1, 6, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0481 : BasePool := (.node gPool1p0_pool0Part0479
    gPool1p0_pool0Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0482 : BasePool := (.node gPool1p0_pool0Part0478
    gPool1p0_pool0Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0483 : BasePool := (.leaf ⟨((4165, -308, -2456), (-2380,
    -1819, -3808), (-680, 4480, -1715)), 1, 6, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0484 : BasePool := (.leaf ⟨((733, 4420, 1844), (-2380,
    1955,
    -3740), (-4156, -340, 2467)), 2, 2, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0485 : BasePool := (.node gPool1p0_pool0Part0483
    gPool1p0_pool0Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0486 : BasePool := (.leaf ⟨((-2387, 40, -4216), (520,
    -4805,
    -340), (-4184, -620, 2363)), 2, 2, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0487 : BasePool := (.leaf ⟨((-4379,
    640, -1972), (-1472, -4205, 1904), (-1460, 2320, 3995)), 2, 2, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0488 : BasePool := (.node gPool1p0_pool0Part0486
    gPool1p0_pool0Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0489 : BasePool := (.node gPool1p0_pool0Part0485
    gPool1p0_pool0Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0490 : BasePool := (.node gPool1p0_pool0Part0482
    gPool1p0_pool0Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0491 : BasePool := (.leaf ⟨((-4699, 800, 868), (32, -3475,
    3376), (1180, 3280, 3365)), 2, 2, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0492 : BasePool := (.leaf ⟨((-3491, -3260, 812), (3188,
    -2845,
    2284), (-1060, 2180, 4195)), 2, 2, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0493 : BasePool := (.node gPool1p0_pool0Part0491
    gPool1p0_pool0Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0494 : BasePool := (.leaf ⟨((2629, 3880, -1228), (-2728,
    2765,
    2896), (3020, -880, 3685)), 2, 2, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0495 : BasePool := (.leaf ⟨((4261,
    -2240, 548), (2048, 4205, 1264), (-1060, -880, 4645)), 2, 2, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0496 : BasePool := (.node gPool1p0_pool0Part0494
    gPool1p0_pool0Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0497 : BasePool := (.node gPool1p0_pool0Part0493
    gPool1p0_pool0Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0498 : BasePool := (.leaf ⟨((4091, 1640, -2012), (-2312,
    595,
    -4216), (-1180, 4520, 1285)), 2, 2, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0499 : BasePool := (.leaf ⟨((-2011, -4000, 1852), (-4352,
    2125, -136), (-700, -1720, -4475)), 2, 2, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0500 : BasePool := (.node gPool1p0_pool0Part0498
    gPool1p0_pool0Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0501 : BasePool := (.leaf ⟨((-3635, -3080, -880), (-1144,
    5,
    4708), (-2992, 3740, -731)), 2, 2, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0502 : BasePool := (.leaf ⟨((1565, 4580, 220), (-1676, 355,
    4532), (4268, -1540, 1699)), 2, 2, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0503 : BasePool := (.node gPool1p0_pool0Part0501
    gPool1p0_pool0Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0504 : BasePool := (.node gPool1p0_pool0Part0500
    gPool1p0_pool0Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0505 : BasePool := (.node gPool1p0_pool0Part0497
    gPool1p0_pool0Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0506 : BasePool := (.node gPool1p0_pool0Part0490
    gPool1p0_pool0Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0507 : BasePool := (.node gPool1p0_pool0Part0475
    gPool1p0_pool0Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0508 : BasePool := (.node gPool1p0_pool0Part0444
    gPool1p0_pool0Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0509 : BasePool := (.node gPool1p0_pool0Part0381
    gPool1p0_pool0Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p0_pool0Part0510 : BasePool := (.node gPool1p0_pool0Part0254
    gPool1p0_pool0Part0509)

/-- Generated certificate root. -/
noncomputable def pool0 : BasePool := gPool1p0_pool0Part0510

theorem pool0_ok : poolValid 17 19 dirs17 dirs19 pool0 = true := by
  decide +kernel

end Sun273568.Quad.Geo1
