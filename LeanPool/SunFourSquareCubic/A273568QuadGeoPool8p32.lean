/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable8

/-! # Quad Geo Pool8p32 -/

@[expose] public section

namespace Sun273568.Quad.Geo8
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool32` for the quad geo pool8p32 case. -/
noncomputable abbrev gPool8p32_pool32Part0000 : BasePool := (.leaf ⟨((5607, 8274, 450), (-8250,
    5625, -630), (-774, -18, 9975)), 0, 4, 8, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0001 : BasePool := (.leaf ⟨((-6489, 7602, -450), (-2202,
    -2439,
    -9450), (-7290, -6030, 3255)), 0, 4, 10, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0002 : BasePool := (.node gPool8p32_pool32Part0000
    gPool8p32_pool32Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0003 : BasePool := (.leaf ⟨((5655, 2610, -7830), (1674,
    -9657, -2010), (-8082, -174, -5895)), 0, 4, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0004 : BasePool := (.leaf ⟨((2439, -9702, -150), (-9198,
    -2361, 3150), (-3090, -630, -9495)), 0, 4, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0005 : BasePool := (.node gPool8p32_pool32Part0003
    gPool8p32_pool32Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0006 : BasePool := (.node gPool8p32_pool32Part0002
    gPool8p32_pool32Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0007 : BasePool := (.leaf ⟨((8505, 3510,
    -3930), (-4914, 7977, -3510), (1902, 4914, 8505)), 0, 4, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0008 : BasePool := (.leaf ⟨((-5145, 3510,
    -7830), (-7506, 2583, 6090), (4158, 9006, 1305)), 0, 4, 19, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0009 : BasePool := (.node gPool8p32_pool32Part0007
    gPool8p32_pool32Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0010 : BasePool := (.leaf ⟨((5751, -7818,
    2430), (-5118, -5751, -6390), (6390, 2430, -7305)), 0, 4, 19, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0011 : BasePool := (.leaf ⟨((-4089, -4698,
    7830), (1998, 7911, 5790), (-8910, 3930, -2295)), 0, 4, 23, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0012 : BasePool := (.node gPool8p32_pool32Part0010
    gPool8p32_pool32Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0013 : BasePool := (.node gPool8p32_pool32Part0009
    gPool8p32_pool32Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0014 : BasePool := (.node gPool8p32_pool32Part0006
    gPool8p32_pool32Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0015 : BasePool := (.leaf ⟨((-1305, 9570, 2610), (8490,
    2439, -4698), (-5130, 1602, -8439)), 0, 5, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0016 : BasePool := (.leaf ⟨((-825, -9918, 1026), (5130,
    -1305, -8490), (8550, -174, 5193)), 0, 5, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0017 : BasePool := (.node gPool8p32_pool32Part0015
    gPool8p32_pool32Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0018 : BasePool := (.leaf ⟨((-1305, -7830, -6090), (990,
    6009, -7938), (9870, -1638, -9)), 0, 5, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0019 : BasePool := (.leaf ⟨((9975,
    774, -18), (-450, 5607, -8274), (-630, 8250, 5625)), 0, 5, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0020 : BasePool := (.node gPool8p32_pool32Part0018
    gPool8p32_pool32Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0021 : BasePool := (.node gPool8p32_pool32Part0017
    gPool8p32_pool32Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0022 : BasePool := (.leaf ⟨((1305, 7062, 6966), (-9570,
    2745, -990), (-2610, -6534, 7113)), 0, 5, 10, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0023 : BasePool := (.leaf ⟨((-8775, -4698, -1014),
    (-3870,
    5655, 7290), (-2850, 6786, -6777)), 0, 5, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0024 : BasePool := (.node gPool8p32_pool32Part0022
    gPool8p32_pool32Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0025 : BasePool := (.leaf ⟨((3255, -4050, 8550), (9270,
    -441, -3738), (1890, 9138, 3609)), 0, 5, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0026 : BasePool := (.leaf ⟨((-2985, -1602, 9414), (-8730,
    4455, -2010), (-3870, -8814, -2727)), 0, 5, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0027 : BasePool := (.node gPool8p32_pool32Part0025
    gPool8p32_pool32Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0028 : BasePool := (.node gPool8p32_pool32Part0024
    gPool8p32_pool32Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0029 : BasePool := (.node gPool8p32_pool32Part0021
    gPool8p32_pool32Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0030 : BasePool := (.node gPool8p32_pool32Part0014
    gPool8p32_pool32Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0031 : BasePool := (.leaf ⟨((-855, 7302, 6786), (9570,
    -1305, 2610), (2790, 6714,
    -6873)), 0, 5, 24, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0032 : BasePool := (.leaf ⟨((2295, -9654, -1278), (-5790,
    -297, -8154), (7830, 2610,
    -5655)), 0, 6, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0033 : BasePool := (.node gPool8p32_pool32Part0031
    gPool8p32_pool32Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0034 : BasePool := (.leaf ⟨((1575, 7626, 6282), (-5250,
    -4743, 7074), (8370, -4410,
    3255)), 0, 6, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0035 : BasePool := (.leaf ⟨((-5655, 7830, 2610), (3870,
    -279, 9222), (7290, 6222, -2871)),
    0, 6, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0036 : BasePool := (.node gPool8p32_pool32Part0034
    gPool8p32_pool32Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0037 : BasePool := (.node gPool8p32_pool32Part0033
    gPool8p32_pool32Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0038 : BasePool := (.leaf ⟨((-1065, 9918, -774), (-8730,
    -1305, -4710), (-4770, 174,
    8793)), 0, 6, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0039 : BasePool := (.leaf ⟨((-1575, -822, 9846), (9870,
    -585, 1530), (450, 9954, 903)), 0,
    6, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0040 : BasePool := (.node gPool8p32_pool32Part0038
    gPool8p32_pool32Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0041 : BasePool := (.leaf ⟨((585, -9954, 822), (-1530,
    -903,
    -9846), (9870, 450, -1575)), 0,
    6, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0042 : BasePool := (.leaf ⟨((-7545, -5202, -4014),
    (-1530,
    7335, -6630), (6390, -4386, -6327)), 0, 6,
    13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0043 : BasePool := (.node gPool8p32_pool32Part0041
    gPool8p32_pool32Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0044 : BasePool := (.node gPool8p32_pool32Part0040
    gPool8p32_pool32Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0045 : BasePool := (.node gPool8p32_pool32Part0037
    gPool8p32_pool32Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0046 : BasePool := (.leaf ⟨((-1305, -9222, -3654),
    (-1470,
    -3465, 9270), (-9810,
    1746, -903)), 0, 6, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0047 : BasePool := (.leaf ⟨((-8775, -4698, 1014), (-3870,
    5655, -7290), (2850,
    -6786, -6777)), 0, 6, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0048 : BasePool := (.node gPool8p32_pool32Part0046
    gPool8p32_pool32Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0049 : BasePool := (.leaf ⟨((-4455, 6846, -5778), (6090,
    7047, 3654),
    (6570, -1890, -7305)), 0, 6, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0050 : BasePool := (.leaf ⟨((855, -9570, -2790), (-4470,
    -2871, 8478),
    (-8910, 522, -4521)), 0, 6, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0051 : BasePool := (.node gPool8p32_pool32Part0049
    gPool8p32_pool32Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0052 : BasePool := (.node gPool8p32_pool32Part0048
    gPool8p32_pool32Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0053 : BasePool := (.leaf ⟨((-4455, -6846, 5778), (-6090,
    7047, 3654), (-6570, -1890, -7305)), 0, 6, 15, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0054 : BasePool := (.leaf ⟨((-2985, 2142, -9306), (-6570,
    6615, 3630), (6930, 7194, -567)), 0, 6, 16, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0055 : BasePool := (.node gPool8p32_pool32Part0053
    gPool8p32_pool32Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0056 : BasePool := (.leaf ⟨((9495, 2358, -2094), (-2430,
    9705, -90), (2010, 594, 9783)), 0, 6, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0057 : BasePool := (.leaf ⟨((4599, 2982, -8370), (2418,
    8649,
    4410), (8550, -4050, 3255)), 0, 1, 1, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0058 : BasePool := (.node gPool8p32_pool32Part0056
    gPool8p32_pool32Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0059 : BasePool := (.node gPool8p32_pool32Part0055
    gPool8p32_pool32Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0060 : BasePool := (.node gPool8p32_pool32Part0052
    gPool8p32_pool32Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0061 : BasePool := (.node gPool8p32_pool32Part0045
    gPool8p32_pool32Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0062 : BasePool := (.node gPool8p32_pool32Part0030
    gPool8p32_pool32Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0063 : BasePool := (.leaf ⟨((5655, 7290, 3870), (6786,
    -6777, 2850), (4698, 1014, -8775)), 0, 1, 1, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0064 : BasePool := (.leaf ⟨((3879,
    9222, 90), (6978, -2871, -6570), (-6030, 2610, -7545)), 0, 1, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0065 : BasePool := (.node gPool8p32_pool32Part0063
    gPool8p32_pool32Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0066 : BasePool := (.leaf ⟨((-5415,
    -4770, -6930), (1386, 7623, -6330), (8298, -4386, -3465)), 0, 1, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0067 : BasePool := (.leaf ⟨((7545, 5310,
    -3870), (5706, -8217, -150), (-3258, -2094, -9225)), 0, 1, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0068 : BasePool := (.node gPool8p32_pool32Part0066
    gPool8p32_pool32Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0069 : BasePool := (.node gPool8p32_pool32Part0065
    gPool8p32_pool32Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0070 : BasePool := (.leaf ⟨((4311, -7302, 5310), (-8898,
    -2439, 3870), (-1530, -6390, -7545)), 0, 1, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0071 : BasePool := (.leaf ⟨((3609, 162, -9330), (-9162,
    1959, -3510), (1770, 9810, 855)), 0, 1, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0072 : BasePool := (.node gPool8p32_pool32Part0070
    gPool8p32_pool32Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0073 : BasePool := (.leaf ⟨((-8775, -2850, -3870), (1014,
    6777, -7290), (4698, -6786, -5655)), 0, 1, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0074 : BasePool := (.leaf ⟨((-6489, -7602, -450), (2202,
    -2439, 9450), (-7290, 6030, 3255)), 0, 1, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0075 : BasePool := (.node gPool8p32_pool32Part0073
    gPool8p32_pool32Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0076 : BasePool := (.node gPool8p32_pool32Part0072
    gPool8p32_pool32Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0077 : BasePool := (.node gPool8p32_pool32Part0069
    gPool8p32_pool32Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0078 : BasePool := (.leaf ⟨((5817, 4806, -6570), (-3150,
    8775, 3630), (7506, -42, 6615)), 0, 1, 14,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0079 : BasePool := (.leaf ⟨((-2295, -8910, -3930),
    (-3366,
    -3063, 8910), (-9138, 3366, -2295)), 0, 1, 14,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0080 : BasePool := (.node gPool8p32_pool32Part0078
    gPool8p32_pool32Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0081 : BasePool := (.leaf ⟨((-7785, -6030, 1770), (-1926,
    -393, -9810), (5982, -7974, -855)), 0, 1,
    18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0082 : BasePool := (.leaf ⟨((-8649, -2982, 4050), (-2418,
    -4599, -8550), (4410, -8370, 3255)), 0, 1, 18,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0083 : BasePool := (.node gPool8p32_pool32Part0081
    gPool8p32_pool32Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0084 : BasePool := (.node gPool8p32_pool32Part0080
    gPool8p32_pool32Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0085 : BasePool := (.leaf ⟨((6873, 3114, -6570), (2610,
    -9495, -1770), (-6786, -498,
    -7335)), 0, 1, 18, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0086 : BasePool := (.leaf ⟨((8439, 5202, -1350), (4698,
    -8361, -2850), (-2610, 1770,
    -9495)), 0, 1, 22, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0087 : BasePool := (.node gPool8p32_pool32Part0085
    gPool8p32_pool32Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0088 : BasePool := (.leaf ⟨((-3465, 9270, -1470), (9342,
    3255, -1494), (-906,
    -1890, -9783)), 0, 2, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0089 : BasePool := (.leaf ⟨((6777, 7290, -1014), (6786,
    -5655, 4698), (2850, -3870,
    -8775)), 0, 2, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0090 : BasePool := (.node gPool8p32_pool32Part0088
    gPool8p32_pool32Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0091 : BasePool := (.node gPool8p32_pool32Part0087
    gPool8p32_pool32Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0092 : BasePool := (.node gPool8p32_pool32Part0084
    gPool8p32_pool32Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0093 : BasePool := (.node gPool8p32_pool32Part0077
    gPool8p32_pool32Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0094 : BasePool := (.leaf ⟨((-8793, -4050, 2526), (-1674,
    7575, 6318), (-4470, 5130, -7335)), 0, 2, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0095 : BasePool := (.leaf ⟨((5145, 8370, -1890), (-5562,
    1575,
    -8166), (-6534, 5250, 5463)), 0, 2, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0096 : BasePool := (.node gPool8p32_pool32Part0094
    gPool8p32_pool32Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0097 : BasePool := (.leaf ⟨((-8775, -3630, 3150), (4602,
    -4455, 7686), (-1386, 8190, 5577)), 0, 2, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0098 : BasePool := (.leaf ⟨((4953, -7470, -4446), (-7146,
    -585,
    -6978), (4950, 6630, -5625)), 0, 2, 8, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0099 : BasePool := (.node gPool8p32_pool32Part0097
    gPool8p32_pool32Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0100 : BasePool := (.node gPool8p32_pool32Part0096
    gPool8p32_pool32Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0101 : BasePool := (.leaf ⟨((-297, -7290, -6846),
    (-8946, 3255, -3078), (4470, 6030, -6615)), 0, 2, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0102 : BasePool := (.leaf ⟨((-855, -9570, -2790),
    (7302, 1305, -6714), (6786, -2610, 6873)), 0, 2, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0103 : BasePool := (.node gPool8p32_pool32Part0101
    gPool8p32_pool32Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0104 : BasePool := (.leaf ⟨((585, -7470, 6630),
    (4698, -5655, -6786), (8814, 3510, 3177)), 0, 2, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0105 : BasePool := (.leaf ⟨((-8631, -1470, 4842), (150,
    9495, 3150), (-5058, 2790, -8169)), 0, 2, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0106 : BasePool := (.node gPool8p32_pool32Part0104
    gPool8p32_pool32Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0107 : BasePool := (.node gPool8p32_pool32Part0103
    gPool8p32_pool32Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0108 : BasePool := (.node gPool8p32_pool32Part0100
    gPool8p32_pool32Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0109 : BasePool := (.leaf ⟨((-1719,
    9570, 2358), (-4710, 1305, -8730), (-8658, -2610, 4281)), 0, 2, 23, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0110 : BasePool := (.leaf ⟨((-9783,
    -1470, 1494), (906, 3465, 9342), (-1890, 9270, -3255)), 0, 3, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0111 : BasePool := (.node gPool8p32_pool32Part0109
    gPool8p32_pool32Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0112 : BasePool := (.leaf ⟨((6009,
    5130, 6138), (7470, -6345, -2010), (2862, 5790, -7641)), 0, 3, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0113 : BasePool := (.leaf ⟨((-3255, 8370,
    -4410), (-6282, 1575, 7626), (7074, 5250, 4743)), 0, 3, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0114 : BasePool := (.node gPool8p32_pool32Part0112
    gPool8p32_pool32Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0115 : BasePool := (.node gPool8p32_pool32Part0111
    gPool8p32_pool32Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0116 : BasePool := (.leaf ⟨((-855, 9570, 2790), (-7302,
    1305, -6714), (-6786, -2610, 6873)), 0, 3, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0117 : BasePool := (.leaf ⟨((1431, -9450, -2958), (5310,
    3255, -7830), (8358, -450, 5481)), 0, 3, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0118 : BasePool := (.node gPool8p32_pool32Part0116
    gPool8p32_pool32Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0119 : BasePool := (.leaf ⟨((4599, 1890, -8682), (6570,
    -7305, 1890), (-5982, -6570, -4599)), 0, 3, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0120 : BasePool := (.leaf ⟨((-1959, -3510, 9162), (-9810,
    855, -1770), (-162, -9330, -3609)), 0, 3, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0121 : BasePool := (.node gPool8p32_pool32Part0119
    gPool8p32_pool32Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0122 : BasePool := (.node gPool8p32_pool32Part0118
    gPool8p32_pool32Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0123 : BasePool := (.node gPool8p32_pool32Part0115
    gPool8p32_pool32Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0124 : BasePool := (.node gPool8p32_pool32Part0108
    gPool8p32_pool32Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0125 : BasePool := (.node gPool8p32_pool32Part0093
    gPool8p32_pool32Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0126 : BasePool := (.node gPool8p32_pool32Part0062
    gPool8p32_pool32Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0127 : BasePool := (.leaf ⟨((6777, -6786, 2850), (-7290,
    -5655, 3870),
    (-1014, -4698, -8775)), 0, 4, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0128 : BasePool := (.leaf ⟨((-2871, -6222, 7290), (-9222,
    -279, -3870),
    (2610, -7830, -5655)), 0, 4, 7, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0129 : BasePool := (.node gPool8p32_pool32Part0127
    gPool8p32_pool32Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0130 : BasePool := (.leaf ⟨((-393, 7974, -6030), (-9810,
    855, 1770),
    (1926, 5982, 7785)), 0, 4, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0131 : BasePool := (.leaf ⟨((-3225, 9450, 630), (-6174,
    -1593, -7710), (-7182,
    -2874, 6345)), 0, 4, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0132 : BasePool := (.node gPool8p32_pool32Part0130
    gPool8p32_pool32Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0133 : BasePool := (.node gPool8p32_pool32Part0129
    gPool8p32_pool32Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0134 : BasePool := (.leaf ⟨((-3609, 9162, 1770), (162,
    1959,
    -9810), (-9330, -3510, -855)), 0, 4, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0135 : BasePool := (.leaf ⟨((2439, -9702, 150), (-9198,
    -2361,
    -3150), (3090, 630, -9495)), 0, 4, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0136 : BasePool := (.node gPool8p32_pool32Part0134
    gPool8p32_pool32Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0137 : BasePool := (.leaf ⟨((3879, 8478, 3630), (-4122,
    -1929, 8910), (8250, -4950, 2745)), 0, 4, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0138 : BasePool := (.leaf ⟨((2295, 8490, 4770), (-66,
    -4887,
    8730), (9738, -2034, -1065)), 0, 4, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0139 : BasePool := (.node gPool8p32_pool32Part0137
    gPool8p32_pool32Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0140 : BasePool := (.node gPool8p32_pool32Part0136
    gPool8p32_pool32Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0141 : BasePool := (.node gPool8p32_pool32Part0133
    gPool8p32_pool32Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0142 : BasePool := (.leaf ⟨((-2295, 8910,
    3930), (3366, -3063, 8910), (9138, 3366, -2295)), 0, 4, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0143 : BasePool := (.leaf ⟨((8169, 5058, -2790),
    (-4842, 8631, 1470), (3150, 150, 9495)), 0, 4, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0144 : BasePool := (.node gPool8p32_pool32Part0142
    gPool8p32_pool32Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0145 : BasePool := (.leaf ⟨((2439, -7602, 6030),
    (2202, 6489, 7290), (-9450, -450, 3255)), 0, 4, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0146 : BasePool := (.leaf ⟨((4455, -6090, 6570), (-6846,
    -7047, -1890), (5778, -3654, -7305)), 0, 4, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0147 : BasePool := (.node gPool8p32_pool32Part0145
    gPool8p32_pool32Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0148 : BasePool := (.node gPool8p32_pool32Part0144
    gPool8p32_pool32Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0149 : BasePool := (.leaf ⟨((-567, 9306,
    3630), (-6930, -2985, 6570), (7194, -2142, 6615)), 0, 4, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0150 : BasePool := (.leaf ⟨((-7545, -6390,
    1530), (-4014, 6327, 6630), (-5202, 4386, -7335)), 0, 4, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0151 : BasePool := (.node gPool8p32_pool32Part0149
    gPool8p32_pool32Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0152 : BasePool := (.leaf ⟨((7047,
    3654, -6090), (1890, 7305, 6570), (6846, -5778, 4455)), 0, 4, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0153 : BasePool := (.leaf ⟨((825, -8550,
    -5130), (-9234, 1287, -3630), (3762, 5034, -7785)), 0, 4, 22, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0154 : BasePool := (.node gPool8p32_pool32Part0152
    gPool8p32_pool32Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0155 : BasePool := (.node gPool8p32_pool32Part0151
    gPool8p32_pool32Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0156 : BasePool := (.node gPool8p32_pool32Part0148
    gPool8p32_pool32Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0157 : BasePool := (.node gPool8p32_pool32Part0141
    gPool8p32_pool32Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0158 : BasePool := (.leaf ⟨((3465, 9222, 1746), (1470,
    1305,
    -9810), (-9270, 3654, -903)), 0, 5, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0159 : BasePool := (.leaf ⟨((-2295, 9330, 2790), (8490,
    3321, -4122), (-4770, 1422, -8679)), 0, 5, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0160 : BasePool := (.node gPool8p32_pool32Part0158
    gPool8p32_pool32Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0161 : BasePool := (.leaf ⟨((-1305, 7830, 6090), (-990,
    6009, -7938), (-9870, -1638, -9)), 0, 5, 3, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0162 : BasePool := (.leaf ⟨((-7785, -5034, -3762),
    (-3630,
    -1287, 9234), (-5130, 8550, -825)), 0, 5, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0163 : BasePool := (.node gPool8p32_pool32Part0161
    gPool8p32_pool32Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0164 : BasePool := (.node gPool8p32_pool32Part0160
    gPool8p32_pool32Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0165 : BasePool := (.leaf ⟨((-1305, -9570, -2610),
    (-8490,
    2439, -4698), (5130, 1602, -8439)), 0,
    5, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0166 : BasePool := (.leaf ⟨((7785, 5982, 1926), (-1770,
    -855, 9810), (6030, -7974, 393)), 0, 5, 10,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0167 : BasePool := (.node gPool8p32_pool32Part0165
    gPool8p32_pool32Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0168 : BasePool := (.leaf ⟨((-2295, -9738, 66), (4770,
    -1065, 8730), (-8490, 2034, 4887)), 0, 5, 12,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0169 : BasePool := (.leaf ⟨((-1575, 9846, -822), (-450,
    -903, -9954), (-9870, -1530, 585)), 0, 5, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0170 : BasePool := (.node gPool8p32_pool32Part0168
    gPool8p32_pool32Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0171 : BasePool := (.node gPool8p32_pool32Part0167
    gPool8p32_pool32Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0172 : BasePool := (.node gPool8p32_pool32Part0164
    gPool8p32_pool32Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0173 : BasePool := (.leaf ⟨((-5895, -4122, 6954), (2430,
    7305, 6390), (-7710, 5454, -3303)),
    0, 5, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0174 : BasePool := (.leaf ⟨((-9495, -2790, -1470),
    (-3150,
    8169, 4842), (-150, 5058, -8631)), 0, 5,
    13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0175 : BasePool := (.node gPool8p32_pool32Part0173
    gPool8p32_pool32Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0176 : BasePool := (.leaf ⟨((3255, -8370, -4410), (8550,
    4599, -2418), (4050, -2982, 8649)), 0,
    5, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0177 : BasePool := (.leaf ⟨((-3225, 7938, -5166), (-630,
    -5625, -8250), (-9450, -2334, 2313)), 0, 5,
    13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0178 : BasePool := (.node gPool8p32_pool32Part0176
    gPool8p32_pool32Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0179 : BasePool := (.node gPool8p32_pool32Part0175
    gPool8p32_pool32Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0180 : BasePool := (.leaf ⟨((3255, 4050, -8550), (-9270,
    -441, -3738), (-1890, 9138,
    3609)), 0, 5, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0181 : BasePool := (.leaf ⟨((1305, -9870, 990), (-6090,
    -9,
    7938), (-7830, -1638, -6009)),
    0, 5, 14, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0182 : BasePool := (.node gPool8p32_pool32Part0180
    gPool8p32_pool32Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0183 : BasePool := (.leaf ⟨((5625, -18, -8274), (630,
    -9975,
    450), (-8250, -774, -5607)),
    0, 5, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0184 : BasePool := (.leaf ⟨((3255, 8370, 4410), (-8550,
    4599, -2418), (-4050, -2982, 8649)), 0, 5,
    16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0185 : BasePool := (.node gPool8p32_pool32Part0183
    gPool8p32_pool32Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0186 : BasePool := (.node gPool8p32_pool32Part0182
    gPool8p32_pool32Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0187 : BasePool := (.node gPool8p32_pool32Part0179
    gPool8p32_pool32Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0188 : BasePool := (.node gPool8p32_pool32Part0172
    gPool8p32_pool32Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0189 : BasePool := (.node gPool8p32_pool32Part0157
    gPool8p32_pool32Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0190 : BasePool := (.leaf ⟨((-5895, 4122, -6954), (-2430,
    7305,
    6390), (7710, 5454, -3303)), 0, 5, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0191 : BasePool := (.leaf ⟨((-4455, -930, 8910), (2010,
    -9801, -18),
    (8730, 1782, 4551)), 0, 5, 18, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0192 : BasePool := (.node gPool8p32_pool32Part0190
    gPool8p32_pool32Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0193 : BasePool := (.leaf ⟨((-7545, -5706, -3258), (5310,
    -8217,
    2094), (-3870, -150, 9225)), 0, 5, 19, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0194 : BasePool := (.leaf ⟨((-1305, -6714, -7302),
    (-2610,
    -6873,
    6786), (-9570, 2790, -855)), 0, 5, 23, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0195 : BasePool := (.node gPool8p32_pool32Part0193
    gPool8p32_pool32Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0196 : BasePool := (.node gPool8p32_pool32Part0192
    gPool8p32_pool32Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0197 : BasePool := (.leaf ⟨((1575, -7626, 6282),
    (5250, -4743, -7074), (8370, 4410, 3255)), 0, 5, 24, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0198 : BasePool := (.leaf ⟨((-855, 3510, -9330),
    (-9810, -1959, 162), (-1770, 9162, 3609)), 0, 6, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0199 : BasePool := (.node gPool8p32_pool32Part0197
    gPool8p32_pool32Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0200 : BasePool := (.leaf ⟨((7545, 6282, -1926),
    (6030, -7785, -1770), (-2610, 174, -9657)), 0, 6, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0201 : BasePool := (.leaf ⟨((-5655, -7830, -2610),
    (-7470, 6201, -2418), (3510, 582, -9351)), 0, 6, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0202 : BasePool := (.node gPool8p32_pool32Part0200
    gPool8p32_pool32Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0203 : BasePool := (.node gPool8p32_pool32Part0199
    gPool8p32_pool32Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0204 : BasePool := (.node gPool8p32_pool32Part0196
    gPool8p32_pool32Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0205 : BasePool := (.leaf ⟨((-5895, -6570, 4710), (7470,
    -2199, 6282), (-3090, 7218, 6201)), 0, 6, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0206 : BasePool := (.leaf ⟨((-1305, 8490, 5130), (9570,
    2439, -1602), (-2610, 4698, -8439)), 0, 6, 12, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0207 : BasePool := (.node gPool8p32_pool32Part0205
    gPool8p32_pool32Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0208 : BasePool := (.leaf ⟨((-2985, -2142, 9306), (6570,
    6615, 3630), (-6930, 7194, -567)), 0, 6, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0209 : BasePool := (.leaf ⟨((-5771, -6728, -4640),
    (-5240,
    7405, -4220), (6272, -4, -7795)), 1, 1, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0210 : BasePool := (.node gPool8p32_pool32Part0208
    gPool8p32_pool32Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0211 : BasePool := (.node gPool8p32_pool32Part0207
    gPool8p32_pool32Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0212 : BasePool := (.leaf ⟨((-5555, -7340, -3920),
    (-6572,
    979, 7480), (-5104, 6728, -5365)), 1, 1, 6,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0213 : BasePool := (.leaf ⟨((-725, 5800, -8120), (4808,
    -6931, -5380), (-8744, -4292, -2285)), 1, 1, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0214 : BasePool := (.node gPool8p32_pool32Part0212
    gPool8p32_pool32Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0215 : BasePool := (.leaf ⟨((-2797, 9404, -1960), (-6404,
    -3347, -6920), (-7160, -680, 6955)), 1, 1, 8,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0216 : BasePool := (.leaf ⟨((3629, 9272, 980), (-7160,
    3445,
    -6080), (-5972, 1504, 7885)), 1, 1, 11, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0217 : BasePool := (.node gPool8p32_pool32Part0215
    gPool8p32_pool32Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0218 : BasePool := (.node gPool8p32_pool32Part0214
    gPool8p32_pool32Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0219 : BasePool := (.node gPool8p32_pool32Part0211
    gPool8p32_pool32Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0220 : BasePool := (.node gPool8p32_pool32Part0204
    gPool8p32_pool32Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0221 : BasePool := (.leaf ⟨((3443, -9376, -580), (-8224,
    -3307, 4640), (-4540, -1120,
    -8845)), 1, 1, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0222 : BasePool := (.leaf ⟨((2605, 9640, -620), (-5048,
    811,
    -8600), (-8236, 2552, 5075)),
    1, 1, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0223 : BasePool := (.node gPool8p32_pool32Part0221
    gPool8p32_pool32Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0224 : BasePool := (.leaf ⟨((-371, -6128, 7900), (5680,
    -6635, -4880), (8228, 4304, 3725)),
    1, 1, 15, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0225 : BasePool := (.leaf ⟨((-4885, -2080, 8480), (6752,
    5261, 5180), (-5536, 8252, -1165)), 1, 1,
    16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0226 : BasePool := (.node gPool8p32_pool32Part0224
    gPool8p32_pool32Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0227 : BasePool := (.node gPool8p32_pool32Part0223
    gPool8p32_pool32Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0228 : BasePool := (.leaf ⟨((2699, -5368, 8000), (200,
    -8275, -5620), (9632, 1676,
    -2125)), 1, 1, 16, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0229 : BasePool := (.leaf ⟨((8339, 3752, -4060), (1400,
    5675, 8120), (5348, -7336,
    4205)), 1, 1, 19, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0230 : BasePool := (.node gPool8p32_pool32Part0228
    gPool8p32_pool32Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0231 : BasePool := (.leaf ⟨((-3781, 8492, -3700), (-9220,
    -3835, 620), (-892, 3644,
    9275)), 1, 1, 19, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0232 : BasePool := (.leaf ⟨((2419, -9008, -3620), (560,
    -3595, 9320), (-9692, -2456,
    -365)), 1, 1, 19, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0233 : BasePool := (.node gPool8p32_pool32Part0231
    gPool8p32_pool32Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0234 : BasePool := (.node gPool8p32_pool32Part0230
    gPool8p32_pool32Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0235 : BasePool := (.node gPool8p32_pool32Part0227
    gPool8p32_pool32Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0236 : BasePool := (.leaf ⟨((-8075, -5600, -1880),
    (-3968,
    7501,
    -5300), (4376, -3532, -8275)), 1, 1, 21, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0237 : BasePool := (.leaf ⟨((7163, 5684, -4060), (-6916,
    6587,
    -2980), (980, 4940, 8645)), 1, 1, 22, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0238 : BasePool := (.node gPool8p32_pool32Part0236
    gPool8p32_pool32Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0239 : BasePool := (.leaf ⟨((-4205, 4060, -8120), (5348,
    8339,
    1400), (7336, -3752, -5675)), 1, 1, 24, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0240 : BasePool := (.leaf ⟨((-3947, -6896, -6080),
    (-9104,
    3853,
    1540), (1280, 6140, -7795)), 1, 1, 24, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0241 : BasePool := (.node gPool8p32_pool32Part0239
    gPool8p32_pool32Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0242 : BasePool := (.node gPool8p32_pool32Part0238
    gPool8p32_pool32Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0243 : BasePool := (.leaf ⟨((-517, -7540, -6556),
    (9820, -1595, 1060), (-1844, -6380, 7483)), 1, 2, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0244 : BasePool := (.leaf ⟨((-307, -10000, -76), (9040,
    -245, -4280), (4276, -200, 9043)), 1, 2, 1, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0245 : BasePool := (.node gPool8p32_pool32Part0243
    gPool8p32_pool32Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0246 : BasePool := (.leaf ⟨((3475, -8120, -4700), (7384,
    -725, 6712), (-5788, -5800, 5741)), 1, 2, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0247 : BasePool := (.leaf ⟨((1915, -3380, 9220), (7844,
    -5125,
    -3508), (5908, 7900, 1669)), 1, 2, 11, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0248 : BasePool := (.node gPool8p32_pool32Part0246
    gPool8p32_pool32Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0249 : BasePool := (.node gPool8p32_pool32Part0245
    gPool8p32_pool32Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0250 : BasePool := (.node gPool8p32_pool32Part0242
    gPool8p32_pool32Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0251 : BasePool := (.node gPool8p32_pool32Part0235
    gPool8p32_pool32Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0252 : BasePool := (.node gPool8p32_pool32Part0220
    gPool8p32_pool32Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0253 : BasePool := (.node gPool8p32_pool32Part0189
    gPool8p32_pool32Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0254 : BasePool := (.node gPool8p32_pool32Part0126
    gPool8p32_pool32Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0255 : BasePool := (.leaf ⟨((6931, 5800, -4292), (-4808,
    -725, -8744), (-5380, 8120, 2285)), 1, 2, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0256 : BasePool := (.leaf ⟨((3731, -8680, -3292), (8792,
    2165, 4256), (-2980, -4480, 8435)), 1, 2, 12, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0257 : BasePool := (.node gPool8p32_pool32Part0255
    gPool8p32_pool32Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0258 : BasePool := (.leaf ⟨((8845, 580, -4640), (-196,
    9965,
    872), (4672, -680, 8821)), 1, 2, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0259 : BasePool := (.leaf ⟨((6805, 7120, -1760), (304,
    2125,
    9772), (7328, -6700, 1229)), 1, 2, 15, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0260 : BasePool := (.node gPool8p32_pool32Part0258
    gPool8p32_pool32Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0261 : BasePool := (.node gPool8p32_pool32Part0257
    gPool8p32_pool32Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0262 : BasePool := (.leaf ⟨((-3725, -4880, 7900), (-9104,
    3595, -2072), (-1828, -7960, -5779)), 1, 2, 16,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0263 : BasePool := (.leaf ⟨((1901, -9820, -232), (668,
    365,
    -9976), (9800, 1880, 725)), 1, 2, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0264 : BasePool := (.node gPool8p32_pool32Part0262
    gPool8p32_pool32Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0265 : BasePool := (.leaf ⟨((-2933, -9440, -1544), (-640,
    1805, -9820), (9544, -2780, -1133)), 1, 2, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0266 : BasePool := (.leaf ⟨((-6835, 7280, 620), (5104,
    5365,
    -6728), (-5228, -4280, -7379)), 1, 2, 17, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0267 : BasePool := (.node gPool8p32_pool32Part0265
    gPool8p32_pool32Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0268 : BasePool := (.node gPool8p32_pool32Part0264
    gPool8p32_pool32Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0269 : BasePool := (.node gPool8p32_pool32Part0261
    gPool8p32_pool32Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0270 : BasePool := (.leaf ⟨((-1525, -9880, -400), (1256,
    -595, 9908), (-9808, 1460, 1331)),
    1, 2, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0271 : BasePool := (.leaf ⟨((3653, 9260, 1004), (-6140,
    3205, -7220), (-7004, 2020, 6853)), 1, 2,
    23, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0272 : BasePool := (.node gPool8p32_pool32Part0270
    gPool8p32_pool32Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0273 : BasePool := (.leaf ⟨((-6131, -1760, 7708), (-1408,
    -9355, -3256), (7780, -3080, 5485)),
    1, 3, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0274 : BasePool := (.leaf ⟨((5381, 6020, -5908), (1708,
    6085, 7756), (8260, -5180, 2245)), 1, 3, 6,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0275 : BasePool := (.node gPool8p32_pool32Part0273
    gPool8p32_pool32Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0276 : BasePool := (.node gPool8p32_pool32Part0272
    gPool8p32_pool32Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0277 : BasePool := (.leaf ⟨((5075, 8120, 2900), (-5656,
    5675, -5992), (-6508, 1400, 7469)),
    1, 3, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0278 : BasePool := (.leaf ⟨((-595, -9880, 1460), (-1256,
    1525, 9808), (-9908, 400, -1331)), 1, 3,
    9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0279 : BasePool := (.node gPool8p32_pool32Part0277
    gPool8p32_pool32Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0280 : BasePool := (.leaf ⟨((-1331, -1460, 9808), (-9908,
    595, -1256), (-400, -9880, -1525)), 1,
    3, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0281 : BasePool := (.leaf ⟨((-133, -9100, -4156), (8260,
    2245, -5180), (5644, -3500, 7483)), 1, 3,
    17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0282 : BasePool := (.node gPool8p32_pool32Part0280
    gPool8p32_pool32Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0283 : BasePool := (.node gPool8p32_pool32Part0279
    gPool8p32_pool32Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0284 : BasePool := (.node gPool8p32_pool32Part0276
    gPool8p32_pool32Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0285 : BasePool := (.node gPool8p32_pool32Part0269
    gPool8p32_pool32Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0286 : BasePool := (.leaf ⟨((-6989, -6380, -3248), (7148,
    -5965, -3664),
    (400, -4880, 8725)), 1, 3, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0287 : BasePool := (.leaf ⟨((-4235, -5120, 7480), (-3616,
    8525, 3788),
    (-8312, -1100, -5459)), 1, 3, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0288 : BasePool := (.node gPool8p32_pool32Part0286
    gPool8p32_pool32Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0289 : BasePool := (.leaf ⟨((-4597, 4760, -7504), (-8680,
    -595,
    4940), (1904, 8780, 4403)), 1, 3, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0290 : BasePool := (.leaf ⟨((-2677, -9640, -64), (9320,
    -2605, 2540),
    (-2464, 620, 9677)), 1, 3, 23, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0291 : BasePool := (.node gPool8p32_pool32Part0289
    gPool8p32_pool32Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0292 : BasePool := (.node gPool8p32_pool32Part0288
    gPool8p32_pool32Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0293 : BasePool := (.leaf ⟨((-7483, 5180, -4156), (3500,
    -2245, -9100), (-5644, -8260, -133)), 1, 3, 23, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0294 : BasePool := (.leaf ⟨((-1709, -7220, 6712), (-8588,
    4435, 2584), (-4840, -5320, -6955)), 1, 3, 24, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0295 : BasePool := (.node gPool8p32_pool32Part0293
    gPool8p32_pool32Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0296 : BasePool := (.leaf ⟨((-1235, -4820, 8680),
    (8492, 4019, 3440), (-5144, 7792, 3595)), 1, 4, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0297 : BasePool := (.leaf ⟨((-8243, -3476, 4480), (-5524,
    6707, -4960), (-1280, -6560, -7445)), 1, 4, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0298 : BasePool := (.node gPool8p32_pool32Part0296
    gPool8p32_pool32Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0299 : BasePool := (.node gPool8p32_pool32Part0295
    gPool8p32_pool32Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0300 : BasePool := (.node gPool8p32_pool32Part0292
    gPool8p32_pool32Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0301 : BasePool := (.leaf ⟨((-9083,
    -356, 4180), (-3244, 6917, -6460), (-2660, -7220, -6395)), 1, 4, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0302 : BasePool := (.leaf ⟨((-979, 6572,
    -7480), (7340, 5555, 3920), (6728, -5104, -5365)), 1, 4, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0303 : BasePool := (.node gPool8p32_pool32Part0301
    gPool8p32_pool32Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0304 : BasePool := (.leaf ⟨((-2995,
    9260, -2320), (-4652, -3539, -8120), (-8336, -1352, 5365)), 1, 4, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0305 : BasePool := (.leaf ⟨((-1613,
    -9716, -1760), (-8716, 563, 4880), (-4640, 2320, -8555)), 1, 4, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0306 : BasePool := (.node gPool8p32_pool32Part0304
    gPool8p32_pool32Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0307 : BasePool := (.node gPool8p32_pool32Part0303
    gPool8p32_pool32Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0308 : BasePool := (.leaf ⟨((-4843, 7424, 4640), (2176,
    6157, -7580), (-8480, -2660, -4595)), 1, 4, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0309 : BasePool := (.leaf ⟨((8627, -1036, -4960), (-2036,
    -9677, -1520), (-4640, 2320, -8555)), 1, 4, 15, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0310 : BasePool := (.node gPool8p32_pool32Part0308
    gPool8p32_pool32Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0311 : BasePool := (.leaf ⟨((6443, 6776, 3560), (-4376,
    -557, 8980), (6280, -7340, 2605)), 1, 4, 17, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0312 : BasePool := (.leaf ⟨((2765, -8320, 4820), (-4672,
    3221, 8240), (-8404, -4528, -2995)), 1, 4, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0313 : BasePool := (.node gPool8p32_pool32Part0311
    gPool8p32_pool32Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0314 : BasePool := (.node gPool8p32_pool32Part0310
    gPool8p32_pool32Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0315 : BasePool := (.node gPool8p32_pool32Part0307
    gPool8p32_pool32Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0316 : BasePool := (.node gPool8p32_pool32Part0300
    gPool8p32_pool32Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0317 : BasePool := (.node gPool8p32_pool32Part0285
    gPool8p32_pool32Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0318 : BasePool := (.leaf ⟨((-9275, -2900, 2380), (-3332,
    3451, -8780), (1724,
    -8932, -4165)), 1, 4, 23, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0319 : BasePool := (.leaf ⟨((-9395, -3308, -944), (2540,
    -4819, -8392), (2320,
    -8120, 5365)), 1, 5, 1, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0320 : BasePool := (.node gPool8p32_pool32Part0318
    gPool8p32_pool32Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0321 : BasePool := (.leaf ⟨((-1595, 9724, 1732), (-6380,
    325, -7700),
    (-7540, -2332, 6149)), 1, 5, 8, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0322 : BasePool := (.leaf ⟨((5995, -8000, 400), (5120,
    3443,
    -7876), (6160,
    4924, 6157)), 1, 5, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0323 : BasePool := (.node gPool8p32_pool32Part0321
    gPool8p32_pool32Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0324 : BasePool := (.node gPool8p32_pool32Part0320
    gPool8p32_pool32Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0325 : BasePool := (.leaf ⟨((7675, 4684, -4388), (-5380,
    965, -8380),
    (-3500, 8788, 3259)), 1, 5, 9, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0326 : BasePool := (.leaf ⟨((9355, 3520, -440), (1760,
    -5683, -8044), (-3080,
    7444, -5933)), 1, 5, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0327 : BasePool := (.node gPool8p32_pool32Part0325
    gPool8p32_pool32Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0328 : BasePool := (.leaf ⟨((-1595, 7540, -6380), (9820,
    517, -1844),
    (-1060, -6556, -7483)), 1, 5, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0329 : BasePool := (.leaf ⟨((1925, 4076, -8932), (-9380,
    -1925, -2900),
    (-2900, 8932, 3451)), 1, 5, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0330 : BasePool := (.node gPool8p32_pool32Part0328
    gPool8p32_pool32Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0331 : BasePool := (.node gPool8p32_pool32Part0327
    gPool8p32_pool32Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0332 : BasePool := (.node gPool8p32_pool32Part0324
    gPool8p32_pool32Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0333 : BasePool := (.leaf ⟨((6835, 4864, 5452),
    (-1120, 8075, -5800), (-7220, 3352, 6061)), 1, 5, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0334 : BasePool := (.leaf ⟨((-2995, 6800, -6700),
    (2320, -6293, -7424), (-9260, -3776, 307)), 1, 5, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0335 : BasePool := (.node gPool8p32_pool32Part0333
    gPool8p32_pool32Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0336 : BasePool := (.leaf ⟨((1555, 9412,
    3016), (-260, 3091, -9512), (-9880, 1400, 725)), 1, 5, 19, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0337 : BasePool := (.leaf ⟨((-9275, -2588, 2716),
    (-2900, 9541, -812), (-2380, -1540, -9595)), 1, 5, 19, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0338 : BasePool := (.node gPool8p32_pool32Part0336
    gPool8p32_pool32Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0339 : BasePool := (.node gPool8p32_pool32Part0335
    gPool8p32_pool32Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0340 : BasePool := (.leaf ⟨((4795,
    7108, -5156), (7340, -6469, -2092), (-4820, -2780, -8315)), 1, 5, 22, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0341 : BasePool := (.leaf ⟨((-4165,
    -8452, -3364), (-8180, 1861, 5452), (-3980, 5020, -7685)), 1, 6, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0342 : BasePool := (.node gPool8p32_pool32Part0340
    gPool8p32_pool32Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0343 : BasePool := (.leaf ⟨((-245, -4280, 9040), (-200,
    9043, 4276), (-10000, -76, -307)), 1, 6, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0344 : BasePool := (.leaf ⟨((-1925,
    -3308, 9244), (-4700, 8581, 2092), (-8620, -3940, -3205)), 1, 6, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0345 : BasePool := (.node gPool8p32_pool32Part0343
    gPool8p32_pool32Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0346 : BasePool := (.node gPool8p32_pool32Part0342
    gPool8p32_pool32Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0347 : BasePool := (.node gPool8p32_pool32Part0339
    gPool8p32_pool32Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0348 : BasePool := (.node gPool8p32_pool32Part0332
    gPool8p32_pool32Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0349 : BasePool := (.leaf ⟨((8555, 4640, -2320), (4960,
    -8627, 1036), (-1520, -2036, -9677)), 1, 6,
    6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0350 : BasePool := (.leaf ⟨((5965, 7888, 1516), (-4880,
    2059, 8488), (6380, -5800, 5075)), 1, 6, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0351 : BasePool := (.node gPool8p32_pool32Part0349
    gPool8p32_pool32Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0352 : BasePool := (.leaf ⟨((395, -8680, -4960), (1240,
    -4883, 8644), (-9920, -956, 883)), 1, 6, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0353 : BasePool := (.leaf ⟨((5365, 7888, 3016), (-3920,
    5491, -7388), (-7480, 2780, 6035)), 1, 6, 10, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0354 : BasePool := (.node gPool8p32_pool32Part0352
    gPool8p32_pool32Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0355 : BasePool := (.node gPool8p32_pool32Part0351
    gPool8p32_pool32Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0356 : BasePool := (.leaf ⟨((-4045, 1760, -8980), (-6560,
    -7403, 1504), (-6380, 6496, 4147)), 1, 6,
    13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0357 : BasePool := (.leaf ⟨((-1595, -6380, 7540), (1060,
    7483, 6556), (-9820, 1844, -517)), 1, 6, 13,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0358 : BasePool := (.node gPool8p32_pool32Part0356
    gPool8p32_pool32Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0359 : BasePool := (.leaf ⟨((6035, 7652, 2264), (2020,
    -4211, 8848), (7720, -4880, -4085)), 1, 6,
    14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0360 : BasePool := (.leaf ⟨((3115, 9496, 472), (6920,
    -2605,
    6740), (6520, -1772, -7379)), 1, 6, 19,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0361 : BasePool := (.node gPool8p32_pool32Part0359
    gPool8p32_pool32Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0362 : BasePool := (.node gPool8p32_pool32Part0358
    gPool8p32_pool32Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0363 : BasePool := (.node gPool8p32_pool32Part0355
    gPool8p32_pool32Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0364 : BasePool := (.leaf ⟨((9395, 3380, -640), (2740,
    -6227, 7336), (2080, -7064,
    -6773)), 1, 6, 19, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0365 : BasePool := (.leaf ⟨((-2605, -4756, 8408), (-8620,
    5075, 200), (-4360, -7192,
    -5419)), 1, 6, 24, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0366 : BasePool := (.node gPool8p32_pool32Part0364
    gPool8p32_pool32Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0367 : BasePool := (.leaf ⟨((-7405, -6460, 1880), (4220,
    -6637, -6184), (5240,
    -3784, 7637)), 1, 6, 24, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0368 : BasePool := (.leaf ⟨((-8203, -4904, -2960), (4696,
    -2797, -8380), (3280,
    -8260, 4595)), 4, 1, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0369 : BasePool := (.node gPool8p32_pool32Part0367
    gPool8p32_pool32Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0370 : BasePool := (.node gPool8p32_pool32Part0366
    gPool8p32_pool32Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0371 : BasePool := (.leaf ⟨((-365, -9820, 1880), (668,
    -1901,
    -9800), (9976, -232, 725)), 4, 1, 1, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0372 : BasePool := (.leaf ⟨((-7405, -4040, 5380), (232,
    -8149, -5800),
    (6724, -4168, 6125)), 4, 1, 1, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0373 : BasePool := (.node gPool8p32_pool32Part0371
    gPool8p32_pool32Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0374 : BasePool := (.leaf ⟨((4909, 812, -8680), (-7700,
    5075, -3880),
    (4088, 8584, 3115)), 4, 1, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0375 : BasePool := (.leaf ⟨((1427, 8536, 5020), (-7064,
    -2677, 6560), (6940,
    -4480, 5645)), 4, 1, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0376 : BasePool := (.node gPool8p32_pool32Part0374
    gPool8p32_pool32Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0377 : BasePool := (.node gPool8p32_pool32Part0373
    gPool8p32_pool32Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0378 : BasePool := (.node gPool8p32_pool32Part0370
    gPool8p32_pool32Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0379 : BasePool := (.node gPool8p32_pool32Part0363
    gPool8p32_pool32Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0380 : BasePool := (.node gPool8p32_pool32Part0348
    gPool8p32_pool32Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0381 : BasePool := (.node gPool8p32_pool32Part0317
    gPool8p32_pool32Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0382 : BasePool := (.leaf ⟨((-2803,
    8896, -3620), (8704, 3947, 2960), (4060, -2320, -8845)), 4, 1, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0383 : BasePool := (.leaf ⟨((-1235, 4820,
    -8680), (-8492, 4019, 3440), (5144, 7792, 3595)), 4, 1, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0384 : BasePool := (.node gPool8p32_pool32Part0382
    gPool8p32_pool32Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0385 : BasePool := (.leaf ⟨((-3451, 8932,
    -2900), (8780, 4165, 2380), (3332, -1724, -9275)), 4, 1, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0386 : BasePool := (.leaf ⟨((6355, 1940, -7480),
    (5972, -7379, 3160), (-4904, -6472, -5845)), 4, 1, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0387 : BasePool := (.node gPool8p32_pool32Part0385
    gPool8p32_pool32Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0388 : BasePool := (.node gPool8p32_pool32Part0384
    gPool8p32_pool32Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0389 : BasePool := (.leaf ⟨((2773,
    -6136, 7400), (7064, -3923, -5900), (6520, 6860, 3245)), 4, 1, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0390 : BasePool := (.leaf ⟨((1133, 9544,
    -2780), (1544, -2933, -9440), (-9820, 640, -1805)), 4, 1, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0391 : BasePool := (.node gPool8p32_pool32Part0389
    gPool8p32_pool32Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0392 : BasePool := (.leaf ⟨((7501,
    3968, 5300), (5600, -8075, -1880), (3532, 4376, -8275)), 4, 1, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0393 : BasePool := (.leaf ⟨((-4499, -2632,
    8540), (-280, -9515, -3080), (8932, -1624, 4205)), 4, 1, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0394 : BasePool := (.node gPool8p32_pool32Part0392
    gPool8p32_pool32Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0395 : BasePool := (.node gPool8p32_pool32Part0391
    gPool8p32_pool32Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0396 : BasePool := (.node gPool8p32_pool32Part0388
    gPool8p32_pool32Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0397 : BasePool := (.leaf ⟨((-3629, 9128, -1900), (-7720,
    -4085, -4880), (-5228, -304, 8525)), 4, 1, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0398 : BasePool := (.leaf ⟨((4595, 8260, 3280), (5188,
    -5491, 6560), (7216, -1312, -6805)), 4, 1, 11, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0399 : BasePool := (.node gPool8p32_pool32Part0397
    gPool8p32_pool32Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0400 : BasePool := (.leaf ⟨((3851, 4168, -8240), (-9160,
    595, -3980), (-1168, 9076, 4045)), 4, 1, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0401 : BasePool := (.leaf ⟨((5645, -8240, 580), (-7952,
    -5611, -2320), (2236, 848, -9715)), 4, 1, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0402 : BasePool := (.node gPool8p32_pool32Part0400
    gPool8p32_pool32Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0403 : BasePool := (.node gPool8p32_pool32Part0399
    gPool8p32_pool32Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0404 : BasePool := (.leaf ⟨((4973, -6236, 6040), (-164,
    -7027, -7120), (8680, 3440, -3595)), 4, 1,
    13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0405 : BasePool := (.leaf ⟨((4085, -5720, 7120), (728,
    -7571, -6500), (9104, 3172, -2675)), 4, 1, 14,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0406 : BasePool := (.node gPool8p32_pool32Part0404
    gPool8p32_pool32Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0407 : BasePool := (.leaf ⟨((-9139, -4052, 400), (980,
    -1235, 9880), (-3952, 9064, 1525)), 4, 1, 14,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0408 : BasePool := (.leaf ⟨((-1331, -9808, 1460), (400,
    -1525, -9880), (9908, -1256, 595)), 4, 1, 14,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0409 : BasePool := (.node gPool8p32_pool32Part0407
    gPool8p32_pool32Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0410 : BasePool := (.node gPool8p32_pool32Part0406
    gPool8p32_pool32Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0411 : BasePool := (.node gPool8p32_pool32Part0403
    gPool8p32_pool32Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0412 : BasePool := (.node gPool8p32_pool32Part0396
    gPool8p32_pool32Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0413 : BasePool := (.leaf ⟨((-1141, 3112, -9440), (9880,
    -685, -1420),
    (-1088, -9484, -2995)), 4, 1, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0414 : BasePool := (.leaf ⟨((-1925, 4700, -8620), (7948,
    -4411, -4180),
    (-5764, -7652, -2885)), 4, 1, 15, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0415 : BasePool := (.node gPool8p32_pool32Part0413
    gPool8p32_pool32Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0416 : BasePool := (.leaf ⟨((-7405, 6460, -1880), (6212,
    5491,
    -5600), (-2584, -5312, -8075)), 4, 1, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0417 : BasePool := (.leaf ⟨((-685, -8180, -5720), (-7052,
    -3661,
    6080), (-7064, 4448, -5515)), 4, 1, 17, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0418 : BasePool := (.node gPool8p32_pool32Part0416
    gPool8p32_pool32Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0419 : BasePool := (.node gPool8p32_pool32Part0415
    gPool8p32_pool32Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0420 : BasePool := (.leaf ⟨((-1165, -9920, 580),
    (-8768, 1301, 4640), (-4676, 32, -8845)), 4, 1, 19, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0421 : BasePool := (.leaf ⟨((6379, 6272, -4480), (-4480,
    -1715, -8780), (-6272, 7604, 1715)), 4, 1, 19, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0422 : BasePool := (.node gPool8p32_pool32Part0420
    gPool8p32_pool32Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0423 : BasePool := (.leaf ⟨((-6931, 7192, 580),
    (-1240, -395, -9920), (-7108, -6944, 1165)), 4, 1, 22, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0424 : BasePool := (.leaf ⟨((395, 8680, 4960), (-9176,
    2285, -3268), (-3968, -4420, 8051)), 4, 2, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0425 : BasePool := (.node gPool8p32_pool32Part0423
    gPool8p32_pool32Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0426 : BasePool := (.node gPool8p32_pool32Part0422
    gPool8p32_pool32Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0427 : BasePool := (.node gPool8p32_pool32Part0419
    gPool8p32_pool32Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0428 : BasePool := (.leaf ⟨((-4589,
    -4360, 7748), (-3752, -6955, -6136), (8060, -5720, 1555)), 4, 2, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0429 : BasePool := (.leaf ⟨((-7379,
    6740, -472), (1772, 2605, 9496), (6520, 6920, -3115)), 4, 2, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0430 : BasePool := (.node gPool8p32_pool32Part0428
    gPool8p32_pool32Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0431 : BasePool := (.leaf ⟨((6971,
    6940, 1828), (-2572, 4795, -8396), (-6700, 5380, 5125)), 4, 2, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0432 : BasePool := (.leaf ⟨((-7685, 6380,
    -580), (-484, 325, 9988), (6388, 7700, 59)), 4, 2, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0433 : BasePool := (.node gPool8p32_pool32Part0431
    gPool8p32_pool32Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0434 : BasePool := (.node gPool8p32_pool32Part0430
    gPool8p32_pool32Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0435 : BasePool := (.leaf ⟨((2797,
    -9220, 2696), (-9020, -1555, 4040), (-3304, -3560, -8747)), 4, 2, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0436 : BasePool := (.leaf ⟨((-9365,
    -3280, 1280), (-944, -1165, -9892), (3392, -9380, 781)), 4, 2, 8, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0437 : BasePool := (.node gPool8p32_pool32Part0435
    gPool8p32_pool32Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0438 : BasePool := (.leaf ⟨((-5075, -8620, 200), (-4756,
    2605, -8408), (7192, -4360, -5419)), 4, 2, 8, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0439 : BasePool := (.leaf ⟨((6835, 7220, -1120), (6196,
    -4915, 6128), (3872, -4880, -7829)), 4, 2, 9, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0440 : BasePool := (.node gPool8p32_pool32Part0438
    gPool8p32_pool32Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0441 : BasePool := (.node gPool8p32_pool32Part0437
    gPool8p32_pool32Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0442 : BasePool := (.node gPool8p32_pool32Part0434
    gPool8p32_pool32Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0443 : BasePool := (.node gPool8p32_pool32Part0427
    gPool8p32_pool32Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0444 : BasePool := (.node gPool8p32_pool32Part0412
    gPool8p32_pool32Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0445 : BasePool := (.leaf ⟨((-9019, -2540, 3508), (-1508,
    -5755, -8044), (4060,
    -7780, 4805)), 4, 2, 9, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0446 : BasePool := (.leaf ⟨((9797, 2020, 196), (1940,
    -9605,
    2020), (596, -1940,
    -9797)), 4, 2, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0447 : BasePool := (.node gPool8p32_pool32Part0445
    gPool8p32_pool32Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0448 : BasePool := (.leaf ⟨((-7181, -6460, -2608), (2108,
    1555, -9656), (6640,
    -7480, 245)), 4, 2, 11, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0449 : BasePool := (.leaf ⟨((7795, 6080, -1540), (5536,
    -5515, 6248), (2948, -5720,
    -7661)), 4, 2, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0450 : BasePool := (.node gPool8p32_pool32Part0448
    gPool8p32_pool32Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0451 : BasePool := (.node gPool8p32_pool32Part0447
    gPool8p32_pool32Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0452 : BasePool := (.leaf ⟨((-8315, -5380, -1420), (5524,
    -7675, -3268),
    (668, -3500, 9349)), 4, 2, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0453 : BasePool := (.leaf ⟨((2773, 7400, -6136), (6520,
    3245, 6860), (7064,
    -5900, -3923)), 4, 2, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0454 : BasePool := (.node gPool8p32_pool32Part0452
    gPool8p32_pool32Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0455 : BasePool := (.leaf ⟨((4781, -8780, -392), (3892,
    1715, 9056),
    (-7880, -4480, 4235)), 4, 2, 22, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0456 : BasePool := (.leaf ⟨((725, -8120, 5800), (-7384,
    3475, 5788),
    (-6712, -4700, -5741)), 4, 2, 22, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0457 : BasePool := (.node gPool8p32_pool32Part0455
    gPool8p32_pool32Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0458 : BasePool := (.node gPool8p32_pool32Part0454
    gPool8p32_pool32Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0459 : BasePool := (.node gPool8p32_pool32Part0451
    gPool8p32_pool32Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0460 : BasePool := (.leaf ⟨((-4085, 4880, -7720),
    (-304, -8525, -5228), (-9128, -1900, 3629)), 4, 3, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0461 : BasePool := (.leaf ⟨((1675, 8120, 5600),
    (-6776, 5075, -5332), (-7168, -2900, 6349)), 4, 3, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0462 : BasePool := (.node gPool8p32_pool32Part0460
    gPool8p32_pool32Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0463 : BasePool := (.leaf ⟨((4997, -7580,
    4204), (-7220, -955, 6860), (-4796, -6460, -5947)), 4, 3, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0464 : BasePool := (.leaf ⟨((4805, 7780, 4060),
    (-8044, 5755, -1508), (-3508, -2540, 9019)), 4, 3, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0465 : BasePool := (.node gPool8p32_pool32Part0463
    gPool8p32_pool32Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0466 : BasePool := (.node gPool8p32_pool32Part0462
    gPool8p32_pool32Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0467 : BasePool := (.leaf ⟨((5621,
    6160, -5528), (8272, -3955, 4004), (280, -6820, -7315)), 4, 3, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0468 : BasePool := (.leaf ⟨((-1267, -8540,
    5056), (-4060, -4205, -8120), (9056, -3080, -2933)), 4, 3, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0469 : BasePool := (.node gPool8p32_pool32Part0467
    gPool8p32_pool32Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0470 : BasePool := (.leaf ⟨((6931,
    -5800, 4292), (4808, -725, -8744), (5380, 8120, 2285)), 4, 3, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0471 : BasePool := (.leaf ⟨((-59, 7700,
    -6388), (-9988, 325, 484), (580, 6380, 7685)), 4, 3, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0472 : BasePool := (.node gPool8p32_pool32Part0470
    gPool8p32_pool32Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0473 : BasePool := (.node gPool8p32_pool32Part0469
    gPool8p32_pool32Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0474 : BasePool := (.node gPool8p32_pool32Part0466
    gPool8p32_pool32Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0475 : BasePool := (.node gPool8p32_pool32Part0459
    gPool8p32_pool32Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0476 : BasePool := (.leaf ⟨((-3781, -2540, 8908), (2108,
    -9605, -1844), (9020, 1180, 4165)), 4, 3, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0477 : BasePool := (.leaf ⟨((-9491, -3160, 188), (3112,
    -9205, 2384), (-580, 2320, 9715)), 4, 3, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0478 : BasePool := (.node gPool8p32_pool32Part0476
    gPool8p32_pool32Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0479 : BasePool := (.leaf ⟨((9845, 280, -1760), (-1576,
    -3245, -9332), (-832, 9460, -3149)), 4, 3, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0480 : BasePool := (.leaf ⟨((7379, 6700, -872), (-3028,
    2125, -9296), (-6040, 7120, 3595)), 4, 3, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0481 : BasePool := (.node gPool8p32_pool32Part0479
    gPool8p32_pool32Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0482 : BasePool := (.node gPool8p32_pool32Part0478
    gPool8p32_pool32Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0483 : BasePool := (.leaf ⟨((965, -9020, -4220), (724,
    -4165, 9068), (-9932, -1180, 251)), 4, 3,
    11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0484 : BasePool := (.leaf ⟨((-2261, -7480, 6248), (6248,
    -6035, -4964), (7480, 2780, 6035)), 4, 3, 11,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0485 : BasePool := (.node gPool8p32_pool32Part0483
    gPool8p32_pool32Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0486 : BasePool := (.leaf ⟨((-1715, 8780, -4480), (7604,
    -1715, -6272), (-6272, -4480, -6379)), 4,
    3, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0487 : BasePool := (.leaf ⟨((8813, 3880, 2716), (3880,
    -9205, 560), (2716, 560, -9613)), 4, 3, 13,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0488 : BasePool := (.node gPool8p32_pool32Part0486
    gPool8p32_pool32Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0489 : BasePool := (.node gPool8p32_pool32Part0485
    gPool8p32_pool32Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0490 : BasePool := (.node gPool8p32_pool32Part0482
    gPool8p32_pool32Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0491 : BasePool := (.leaf ⟨((-9325, -1880, 3100), (-3016,
    -725, -9512), (2012,
    -9800, 109)), 4, 3, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0492 : BasePool := (.leaf ⟨((6355, -7720, -340), (-2936,
    -2005, -9352), (7148, 6040,
    -3539)), 4, 3, 15, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0493 : BasePool := (.node gPool8p32_pool32Part0491
    gPool8p32_pool32Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0494 : BasePool := (.leaf ⟨((4147, 1940, -8896), (6380,
    6355, 4360), (6496,
    -7480, 1397)), 4, 3, 15, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0495 : BasePool := (.leaf ⟨((-9293, -3700, 224), (-1420,
    2995, -9440), (3424,
    -8800, -3307)), 4, 3, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0496 : BasePool := (.node gPool8p32_pool32Part0494
    gPool8p32_pool32Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0497 : BasePool := (.node gPool8p32_pool32Part0493
    gPool8p32_pool32Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0498 : BasePool := (.leaf ⟨((3245, -5720, 7540), (9464,
    2005,
    -2552), (-52, 7960, 6061)), 4, 3, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0499 : BasePool := (.leaf ⟨((-7379, -3160, 5972), (-6472,
    5845, -4904),
    (-1940, -7480, -6355)), 4, 3, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0500 : BasePool := (.node gPool8p32_pool32Part0498
    gPool8p32_pool32Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0501 : BasePool := (.leaf ⟨((3653, -9260, -1004), (6140,
    3205,
    -7220), (7004, 2020, 6853)), 4, 3, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0502 : BasePool := (.leaf ⟨((6667, 4760, 5744), (-7400,
    3245, 5900),
    (944, -8180, 5683)), 4, 3, 23, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0503 : BasePool := (.node gPool8p32_pool32Part0501
    gPool8p32_pool32Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0504 : BasePool := (.node gPool8p32_pool32Part0500
    gPool8p32_pool32Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0505 : BasePool := (.node gPool8p32_pool32Part0497
    gPool8p32_pool32Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0506 : BasePool := (.node gPool8p32_pool32Part0490
    gPool8p32_pool32Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0507 : BasePool := (.node gPool8p32_pool32Part0475
    gPool8p32_pool32Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0508 : BasePool := (.node gPool8p32_pool32Part0444
    gPool8p32_pool32Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0509 : BasePool := (.node gPool8p32_pool32Part0381
    gPool8p32_pool32Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p32_pool32Part0510 : BasePool := (.node gPool8p32_pool32Part0254
    gPool8p32_pool32Part0509)

/-- Generated certificate root. -/
noncomputable def pool32 : BasePool := gPool8p32_pool32Part0510

theorem pool32_ok : poolValid 23 29 dirs23 dirs29 pool32 = true := by
  decide +kernel

end Sun273568.Quad.Geo8
