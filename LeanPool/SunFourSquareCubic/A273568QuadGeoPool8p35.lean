/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable8

/-! # Quad Geo Pool8p35 -/

@[expose] public section

namespace Sun273568.Quad.Geo8
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool35` for the quad geo pool8p35 case. -/
noncomputable abbrev gPool8p35_pool35Part0000 : BasePool := (.leaf ⟨((2871, -9570, -522), (8250,
    2745, -4950), (4878, 990, 8679)), 0, 2, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0001 : BasePool := (.leaf ⟨((-3063, 6930, -6534), (6534,
    -3465,
    -6738), (-6930, -6330, -3465)), 0, 2, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0002 : BasePool := (.node gPool8p35_pool35Part0000
    gPool8p35_pool35Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0003 : BasePool := (.leaf ⟨((-1593, -9450, 2874), (6174,
    -3225, -7182), (7710, 630, 6345)), 0, 3, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0004 : BasePool := (.leaf ⟨((6201, -4710, 6282), (-3090,
    5895,
    7470), (-7218, -6570, 2199)), 0, 3, 19, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0005 : BasePool := (.node gPool8p35_pool35Part0003
    gPool8p35_pool35Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0006 : BasePool := (.node gPool8p35_pool35Part0002
    gPool8p35_pool35Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0007 : BasePool := (.leaf ⟨((5607, 450, 8274), (-774,
    9975, -18), (-8250, -630, 5625)), 0, 3, 19, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0008 : BasePool := (.leaf ⟨((-9303, 3654, 450), (990,
    1305,
    9870), (3546, 9222, -1575)), 0, 4, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0009 : BasePool := (.node gPool8p35_pool35Part0007
    gPool8p35_pool35Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0010 : BasePool := (.leaf ⟨((3177, -6786, 6630), (-3510,
    5655,
    7470), (-8814, -4698, -585)), 0, 4, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0011 : BasePool := (.leaf ⟨((6951, 7182, -450), (-6282,
    5751, -5250),
    (-3510, 3930, 8505)), 0, 4, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0012 : BasePool := (.node gPool8p35_pool35Part0010
    gPool8p35_pool35Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0013 : BasePool := (.node gPool8p35_pool35Part0009
    gPool8p35_pool35Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0014 : BasePool := (.node gPool8p35_pool35Part0006
    gPool8p35_pool35Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0015 : BasePool := (.leaf ⟨((8217, -5706, 150),
    (-5310, -7545, 3870), (-2094, -3258, -9225)), 0, 4, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0016 : BasePool := (.leaf ⟨((5751, -5118, 6390),
    (-7818, -5751, 2430), (2430, -6390, -7305)), 0, 4, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0017 : BasePool := (.node gPool8p35_pool35Part0015
    gPool8p35_pool35Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0018 : BasePool := (.leaf ⟨((4311, -4698,
    -7710), (-8802, -4089, -2430), (-2010, 7830, -5895)), 0, 4, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0019 : BasePool := (.leaf ⟨((-279, 6222,
    -7830), (-9222, 2871, 2610), (3870, 7290, 5655)), 0, 4, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0020 : BasePool := (.node gPool8p35_pool35Part0018
    gPool8p35_pool35Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0021 : BasePool := (.node gPool8p35_pool35Part0017
    gPool8p35_pool35Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0022 : BasePool := (.leaf ⟨((-903, 9954, -450), (1530,
    585,
    9870), (9846, 822, -1575)), 0, 4, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0023 : BasePool := (.leaf ⟨((3753,
    -9054, -2010), (-6570, -1065, -7470), (6546, 4122, -6345)), 0, 4, 19, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0024 : BasePool := (.node gPool8p35_pool35Part0022
    gPool8p35_pool35Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0025 : BasePool := (.leaf ⟨((-825, 9918, -1026), (-5130,
    -1305, -8490), (-8550, -174, 5193)), 0, 5, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0026 : BasePool := (.leaf ⟨((1305, -7062, -6966), (9570,
    2745, -990), (2610, -6534, 7113)), 0, 5, 11, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0027 : BasePool := (.node gPool8p35_pool35Part0025
    gPool8p35_pool35Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0028 : BasePool := (.node gPool8p35_pool35Part0024
    gPool8p35_pool35Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0029 : BasePool := (.node gPool8p35_pool35Part0021
    gPool8p35_pool35Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0030 : BasePool := (.node gPool8p35_pool35Part0014
    gPool8p35_pool35Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0031 : BasePool := (.leaf ⟨((9975, -774, 18), (450, 5607,
    -8274), (630, 8250, 5625)), 0, 5,
    12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0032 : BasePool := (.leaf ⟨((1575, -7626, -6282), (5250,
    -4743, 7074), (-8370, -4410, 3255)), 0, 6, 2,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0033 : BasePool := (.node gPool8p35_pool35Part0031
    gPool8p35_pool35Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0034 : BasePool := (.leaf ⟨((2295, 9654, 1278), (5790,
    -297,
    -8154), (-7830, 2610, -5655)), 0, 6, 8,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0035 : BasePool := (.leaf ⟨((-1065, -9918, 774), (8730,
    -1305, -4710), (4770, 174, 8793)), 0, 6, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0036 : BasePool := (.node gPool8p35_pool35Part0034
    gPool8p35_pool35Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0037 : BasePool := (.node gPool8p35_pool35Part0033
    gPool8p35_pool35Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0038 : BasePool := (.leaf ⟨((-5655, -7830, -2610),
    (-3870,
    -279, 9222), (-7290, 6222, -2871)), 0,
    6, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0039 : BasePool := (.leaf ⟨((-8775, 4698, -1014), (3870,
    5655, -7290), (-2850, -6786, -6777)), 0, 6,
    15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0040 : BasePool := (.node gPool8p35_pool35Part0038
    gPool8p35_pool35Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0041 : BasePool := (.leaf ⟨((-1305, 9222, 3654), (1470,
    -3465, 9270), (9810, 1746, -903)), 0, 6,
    16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0042 : BasePool := (.leaf ⟨((9495, -2358, 2094), (2430,
    9705, -90), (-2010, 594, 9783)), 0, 6, 24,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0043 : BasePool := (.node gPool8p35_pool35Part0041
    gPool8p35_pool35Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0044 : BasePool := (.node gPool8p35_pool35Part0040
    gPool8p35_pool35Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0045 : BasePool := (.node gPool8p35_pool35Part0037
    gPool8p35_pool35Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0046 : BasePool := (.leaf ⟨((-393, -7974, 6030), (9810,
    855,
    1770), (-1926, 5982,
    7785)), 0, 1, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0047 : BasePool := (.leaf ⟨((-2871, 6222, -7290), (9222,
    -279, -3870), (-2610, -7830,
    -5655)), 0, 1, 2, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0048 : BasePool := (.node gPool8p35_pool35Part0046
    gPool8p35_pool35Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0049 : BasePool := (.leaf ⟨((6777, 6786, -2850), (7290,
    -5655, 3870), (1014,
    -4698, -8775)), 0, 1, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0050 : BasePool := (.leaf ⟨((-3609, -9162, -1770), (-162,
    1959, -9810), (9330,
    -3510, -855)), 0, 1, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0051 : BasePool := (.node gPool8p35_pool35Part0049
    gPool8p35_pool35Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0052 : BasePool := (.node gPool8p35_pool35Part0048
    gPool8p35_pool35Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0053 : BasePool := (.leaf ⟨((-3225, -9450, -630), (6174,
    -1593,
    -7710), (7182, -2874, 6345)), 0, 1, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0054 : BasePool := (.leaf ⟨((4455, 6090, -6570), (6846,
    -7047,
    -1890), (-5778, -3654, -7305)), 0, 1, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0055 : BasePool := (.node gPool8p35_pool35Part0053
    gPool8p35_pool35Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0056 : BasePool := (.leaf ⟨((-7545, 6390, -1530), (4014,
    6327, 6630), (5202, 4386, -7335)), 0, 1, 13, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0057 : BasePool := (.leaf ⟨((8169, -5058, 2790), (4842,
    8631,
    1470), (-3150, 150, 9495)), 0, 1, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0058 : BasePool := (.node gPool8p35_pool35Part0056
    gPool8p35_pool35Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0059 : BasePool := (.node gPool8p35_pool35Part0055
    gPool8p35_pool35Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0060 : BasePool := (.node gPool8p35_pool35Part0052
    gPool8p35_pool35Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0061 : BasePool := (.node gPool8p35_pool35Part0045
    gPool8p35_pool35Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0062 : BasePool := (.node gPool8p35_pool35Part0030
    gPool8p35_pool35Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0063 : BasePool := (.leaf ⟨((2439, 9702, -150), (9198,
    -2361, -3150), (-3090, 630, -9495)), 0, 1, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0064 : BasePool := (.leaf ⟨((2295, -8490, -4770), (66,
    -4887, 8730), (-9738, -2034, -1065)), 0, 1, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0065 : BasePool := (.node gPool8p35_pool35Part0063
    gPool8p35_pool35Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0066 : BasePool := (.leaf ⟨((3879, -8478, -3630), (4122,
    -1929, 8910), (-8250, -4950, 2745)), 0, 1, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0067 : BasePool := (.leaf ⟨((7047, -3654, 6090), (-1890,
    7305, 6570), (-6846, -5778, 4455)), 0, 1, 23, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0068 : BasePool := (.node gPool8p35_pool35Part0066
    gPool8p35_pool35Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0069 : BasePool := (.node gPool8p35_pool35Part0065
    gPool8p35_pool35Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0070 : BasePool := (.leaf ⟨((-9783, 1470, -1494), (-906,
    3465, 9342), (1890, 9270, -3255)), 0, 2,
    6, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0071 : BasePool := (.leaf ⟨((1431, 9450, 2958), (-5310,
    3255, -7830), (-8358, -450, 5481)), 0, 2, 13,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0072 : BasePool := (.node gPool8p35_pool35Part0070
    gPool8p35_pool35Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0073 : BasePool := (.leaf ⟨((4599, -1890, 8682), (-6570,
    -7305, 1890), (5982, -6570, -4599)), 0, 2,
    13, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0074 : BasePool := (.leaf ⟨((4953, 7470, 4446), (7146,
    -585,
    -6978), (-4950, 6630, -5625)), 0, 3, 1,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0075 : BasePool := (.node gPool8p35_pool35Part0073
    gPool8p35_pool35Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0076 : BasePool := (.node gPool8p35_pool35Part0072
    gPool8p35_pool35Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0077 : BasePool := (.node gPool8p35_pool35Part0069
    gPool8p35_pool35Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0078 : BasePool := (.leaf ⟨((-8775, 3630, -3150), (-4602,
    -4455, 7686), (1386, 8190,
    5577)), 0, 3, 1, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0079 : BasePool := (.leaf ⟨((-8793, 4050, -2526), (1674,
    7575, 6318), (4470, 5130, -7335)),
    0, 3, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0080 : BasePool := (.node gPool8p35_pool35Part0078
    gPool8p35_pool35Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0081 : BasePool := (.leaf ⟨((5145, -8370, 1890), (5562,
    1575, -8166), (6534, 5250, 5463)),
    0, 3, 2, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0082 : BasePool := (.leaf ⟨((6777, -7290, 1014), (-6786,
    -5655, 4698), (-2850, -3870, -8775)), 0,
    3, 7, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0083 : BasePool := (.node gPool8p35_pool35Part0081
    gPool8p35_pool35Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0084 : BasePool := (.node gPool8p35_pool35Part0080
    gPool8p35_pool35Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0085 : BasePool := (.leaf ⟨((585, 7470, -6630), (-4698,
    -5655, -6786), (-8814, 3510,
    3177)), 0, 3, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0086 : BasePool := (.leaf ⟨((4311, 7302, -5310), (8898,
    -2439, 3870), (1530, -6390,
    -7545)), 0, 4, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0087 : BasePool := (.node gPool8p35_pool35Part0085
    gPool8p35_pool35Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0088 : BasePool := (.leaf ⟨((7545, -5310, 3870), (-5706,
    -8217, -150), (3258,
    -2094, -9225)), 0, 4, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0089 : BasePool := (.leaf ⟨((-5415, 4770, 6930), (-1386,
    7623, -6330), (-8298,
    -4386, -3465)), 0, 4, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0090 : BasePool := (.node gPool8p35_pool35Part0088
    gPool8p35_pool35Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0091 : BasePool := (.node gPool8p35_pool35Part0087
    gPool8p35_pool35Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0092 : BasePool := (.node gPool8p35_pool35Part0084
    gPool8p35_pool35Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0093 : BasePool := (.node gPool8p35_pool35Part0077
    gPool8p35_pool35Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0094 : BasePool := (.leaf ⟨((3879, -9222, -90),
    (-6978, -2871, -6570), (6030, 2610, -7545)), 0, 4, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0095 : BasePool := (.leaf ⟨((5655, -7290, -3870),
    (-6786, -6777, 2850), (-4698, 1014, -8775)), 0, 4, 8, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0096 : BasePool := (.node gPool8p35_pool35Part0094
    gPool8p35_pool35Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0097 : BasePool := (.leaf ⟨((-8775, 2850,
    3870), (-1014, 6777, -7290), (-4698, -6786, -5655)), 0, 4, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0098 : BasePool := (.leaf ⟨((3609, -162,
    9330), (9162, 1959, -3510), (-1770, 9810, 855)), 0, 4, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0099 : BasePool := (.node gPool8p35_pool35Part0097
    gPool8p35_pool35Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0100 : BasePool := (.node gPool8p35_pool35Part0096
    gPool8p35_pool35Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0101 : BasePool := (.leaf ⟨((5817, -4806, 6570), (3150,
    8775, 3630), (-7506, -42, 6615)), 0, 4, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0102 : BasePool := (.leaf ⟨((-6489, 7602, 450), (-2202,
    -2439, 9450), (7290, 6030, 3255)), 0, 4, 16, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0103 : BasePool := (.node gPool8p35_pool35Part0101
    gPool8p35_pool35Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0104 : BasePool := (.leaf ⟨((8439, -5202, 1350), (-4698,
    -8361, -2850), (2610, 1770, -9495)), 0, 4, 19, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0105 : BasePool := (.leaf ⟨((-8649, 2982, -4050), (2418,
    -4599, -8550), (-4410, -8370, 3255)), 0, 4, 23, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0106 : BasePool := (.node gPool8p35_pool35Part0104
    gPool8p35_pool35Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0107 : BasePool := (.node gPool8p35_pool35Part0103
    gPool8p35_pool35Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0108 : BasePool := (.node gPool8p35_pool35Part0100
    gPool8p35_pool35Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0109 : BasePool := (.leaf ⟨((-7785, 6030, -1770), (1926,
    -393, -9810), (-5982, -7974, -855)), 0, 4,
    23, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0110 : BasePool := (.leaf ⟨((6873, -3114, 6570), (-2610,
    -9495, -1770), (6786, -498, -7335)), 0, 4, 23,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0111 : BasePool := (.node gPool8p35_pool35Part0109
    gPool8p35_pool35Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0112 : BasePool := (.leaf ⟨((-7785, 5034, 3762), (3630,
    -1287, 9234), (5130, 8550, -825)), 0, 5, 3,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0113 : BasePool := (.leaf ⟨((3465, -9222, -1746), (-1470,
    1305, -9810), (9270, 3654, -903)), 0, 5, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0114 : BasePool := (.node gPool8p35_pool35Part0112
    gPool8p35_pool35Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0115 : BasePool := (.node gPool8p35_pool35Part0111
    gPool8p35_pool35Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0116 : BasePool := (.leaf ⟨((-2295, -9330, -2790),
    (-8490,
    3321, -4122), (4770, 1422, -8679)), 0,
    5, 7, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0117 : BasePool := (.leaf ⟨((-2295, 9738, -66), (-4770,
    -1065, 8730), (8490, 2034, 4887)), 0, 5, 9,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0118 : BasePool := (.node gPool8p35_pool35Part0116
    gPool8p35_pool35Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0119 : BasePool := (.leaf ⟨((7785, -5982, -1926), (1770,
    -855, 9810), (-6030, -7974, 393)), 0, 5,
    11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0120 : BasePool := (.leaf ⟨((5625, 18, 8274), (-630,
    -9975,
    450), (8250, -774, -5607)), 0, 5, 14,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0121 : BasePool := (.node gPool8p35_pool35Part0119
    gPool8p35_pool35Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0122 : BasePool := (.node gPool8p35_pool35Part0118
    gPool8p35_pool35Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0123 : BasePool := (.node gPool8p35_pool35Part0115
    gPool8p35_pool35Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0124 : BasePool := (.node gPool8p35_pool35Part0108
    gPool8p35_pool35Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0125 : BasePool := (.node gPool8p35_pool35Part0093
    gPool8p35_pool35Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0126 : BasePool := (.node gPool8p35_pool35Part0062
    gPool8p35_pool35Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0127 : BasePool := (.leaf ⟨((1305, 9870, -990), (6090,
    -9,
    7938), (7830, -1638, -6009)), 0, 5, 15, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0128 : BasePool := (.leaf ⟨((-9495, 2790, 1470), (3150,
    8169, 4842),
    (150, 5058, -8631)), 0, 5, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0129 : BasePool := (.node gPool8p35_pool35Part0127
    gPool8p35_pool35Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0130 : BasePool := (.leaf ⟨((-1575, -9846, 822), (450,
    -903,
    -9954),
    (9870, -1530, 585)), 0, 5, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0131 : BasePool := (.leaf ⟨((-3225, -7938, 5166), (630,
    -5625, -8250), (9450,
    -2334, 2313)), 0, 5, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0132 : BasePool := (.node gPool8p35_pool35Part0130
    gPool8p35_pool35Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0133 : BasePool := (.node gPool8p35_pool35Part0129
    gPool8p35_pool35Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0134 : BasePool := (.leaf ⟨((-1305, 6714, 7302), (2610,
    -6873,
    6786), (9570, 2790, -855)), 0, 5, 18, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0135 : BasePool := (.leaf ⟨((-7545, 5706, 3258), (-5310,
    -8217, 2094),
    (3870, -150, 9225)), 0, 5, 22, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0136 : BasePool := (.node gPool8p35_pool35Part0134
    gPool8p35_pool35Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0137 : BasePool := (.leaf ⟨((7545, -6282, 1926), (-6030,
    -7785,
    -1770), (2610, 174, -9657)), 0, 6, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0138 : BasePool := (.leaf ⟨((-855, -3510, 9330), (9810,
    -1959, 162),
    (1770, 9162, 3609)), 0, 6, 8, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0139 : BasePool := (.node gPool8p35_pool35Part0137
    gPool8p35_pool35Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0140 : BasePool := (.node gPool8p35_pool35Part0136
    gPool8p35_pool35Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0141 : BasePool := (.node gPool8p35_pool35Part0133
    gPool8p35_pool35Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0142 : BasePool := (.leaf ⟨((-5895, 6570, -4710),
    (-7470, -2199, 6282), (3090, 7218, 6201)), 0, 6, 9, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0143 : BasePool := (.leaf ⟨((-5655, 7830, 2610), (7470,
    6201, -2418), (-3510, 582, -9351)), 0, 6, 9, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0144 : BasePool := (.node gPool8p35_pool35Part0142
    gPool8p35_pool35Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0145 : BasePool := (.leaf ⟨((-1305, -8490, -5130),
    (-9570, 2439, -1602), (2610, 4698, -8439)), 0, 6, 9, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0146 : BasePool := (.leaf ⟨((-571, -9628, 2660),
    (-6740, -1595, -7220), (7372, -2204, -6395)), 1, 1, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0147 : BasePool := (.node gPool8p35_pool35Part0145
    gPool8p35_pool35Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0148 : BasePool := (.node gPool8p35_pool35Part0144
    gPool8p35_pool35Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0149 : BasePool := (.leaf ⟨((-7157,
    1624, -6800), (6824, -493, -7300), (-1520, -9860, -755)), 1, 1, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0150 : BasePool := (.leaf ⟨((6805, -6560,
    3280), (-1312, -5491, -8260), (7216, 5188, -4595)), 1, 1, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0151 : BasePool := (.node gPool8p35_pool35Part0149
    gPool8p35_pool35Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0152 : BasePool := (.leaf ⟨((-4469,
    8008, 4000), (8840, 3245, 3380), (1408, 5044, -8525)), 1, 1, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0153 : BasePool := (.leaf ⟨((3763, 4684,
    -8000), (-8116, 5837, -400), (4480, 6640, 5995)), 1, 1, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0154 : BasePool := (.node gPool8p35_pool35Part0152
    gPool8p35_pool35Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0155 : BasePool := (.node gPool8p35_pool35Part0151
    gPool8p35_pool35Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0156 : BasePool := (.node gPool8p35_pool35Part0148
    gPool8p35_pool35Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0157 : BasePool := (.node gPool8p35_pool35Part0141
    gPool8p35_pool35Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0158 : BasePool := (.leaf ⟨((-8149, -232, -5800), (4360,
    6355, -6380), (3832, -7724, -5075)), 1, 1, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0159 : BasePool := (.leaf ⟨((-773, -9164, 3940), (3164,
    -3973, -8620), (9460, 580, 3205)), 1, 1, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0160 : BasePool := (.node gPool8p35_pool35Part0158
    gPool8p35_pool35Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0161 : BasePool := (.leaf ⟨((-3563, -2384, 9040), (-6416,
    -6413, -4220), (6800, -7300, 755)), 1, 1, 13, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0162 : BasePool := (.leaf ⟨((-6005, -4640, 6520), (-2048,
    -6989, -6860), (7736, -5452, 3245)), 1, 1, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0163 : BasePool := (.node gPool8p35_pool35Part0161
    gPool8p35_pool35Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0164 : BasePool := (.node gPool8p35_pool35Part0160
    gPool8p35_pool35Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0165 : BasePool := (.leaf ⟨((-3341, 8512, 4060), (5600,
    -1675, 8120), (7588, 4984, -4205)), 1, 1,
    18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0166 : BasePool := (.leaf ⟨((-2989, 6248, 7220), (8600,
    -1525, 4880), (4148, 7664, -4915)), 1, 1, 18,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0167 : BasePool := (.node gPool8p35_pool35Part0165
    gPool8p35_pool35Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0168 : BasePool := (.leaf ⟨((7867, -3044, 5380), (1844,
    9467, 2660), (-5900, -1100, 8005)), 1, 1, 18,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0169 : BasePool := (.leaf ⟨((-685, -9880, -1420), (-3112,
    -1141, 9440), (-9484, 1088, -2995)), 1, 1, 19,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0170 : BasePool := (.node gPool8p35_pool35Part0168
    gPool8p35_pool35Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0171 : BasePool := (.node gPool8p35_pool35Part0167
    gPool8p35_pool35Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0172 : BasePool := (.node gPool8p35_pool35Part0164
    gPool8p35_pool35Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0173 : BasePool := (.leaf ⟨((4147, 6496, -6380), (-8896,
    1397, -4360), (-1940, 7480,
    6355)), 1, 1, 23, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0174 : BasePool := (.leaf ⟨((-1267, 8540, -5056), (4060,
    -4205, -8120), (-9056, -3080,
    -2933)), 1, 2, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0175 : BasePool := (.node gPool8p35_pool35Part0173
    gPool8p35_pool35Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0176 : BasePool := (.leaf ⟨((4805, -7780, -4060), (8044,
    5755, -1508), (3508,
    -2540, 9019)), 1, 2, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0177 : BasePool := (.leaf ⟨((5621, -6160, 5528), (-8272,
    -3955, 4004), (-280, -6820,
    -7315)), 1, 2, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0178 : BasePool := (.node gPool8p35_pool35Part0176
    gPool8p35_pool35Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0179 : BasePool := (.node gPool8p35_pool35Part0175
    gPool8p35_pool35Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0180 : BasePool := (.leaf ⟨((1675, -8120, -5600), (6776,
    5075, -5332),
    (7168, -2900, 6349)), 1, 2, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0181 : BasePool := (.leaf ⟨((4997, 7580, -4204), (7220,
    -955, 6860), (4796,
    -6460, -5947)), 1, 2, 6, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0182 : BasePool := (.node gPool8p35_pool35Part0180
    gPool8p35_pool35Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0183 : BasePool := (.leaf ⟨((-4085, -4880, 7720), (304,
    -8525, -5228),
    (9128, -1900, 3629)), 1, 2, 7, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0184 : BasePool := (.leaf ⟨((965, 9020, 4220), (-724,
    -4165,
    9068), (9932,
    -1180, 251)), 1, 2, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0185 : BasePool := (.node gPool8p35_pool35Part0183
    gPool8p35_pool35Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0186 : BasePool := (.node gPool8p35_pool35Part0182
    gPool8p35_pool35Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0187 : BasePool := (.node gPool8p35_pool35Part0179
    gPool8p35_pool35Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0188 : BasePool := (.node gPool8p35_pool35Part0172
    gPool8p35_pool35Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0189 : BasePool := (.node gPool8p35_pool35Part0157
    gPool8p35_pool35Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0190 : BasePool := (.leaf ⟨((7379, -6700,
    872), (3028, 2125, -9296), (6040, 7120, 3595)), 1, 2, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0191 : BasePool := (.leaf ⟨((-2261, 7480, -6248),
    (-6248, -6035, -4964), (-7480, 2780, 6035)), 1, 2, 10, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0192 : BasePool := (.node gPool8p35_pool35Part0190
    gPool8p35_pool35Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0193 : BasePool := (.leaf ⟨((-9491, 3160,
    -188), (-3112, -9205, 2384), (580, 2320, 9715)), 1, 2, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0194 : BasePool := (.leaf ⟨((-3781, 2540, -8908),
    (-2108, -9605, -1844), (-9020, 1180, 4165)), 1, 2, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0195 : BasePool := (.node gPool8p35_pool35Part0193
    gPool8p35_pool35Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0196 : BasePool := (.node gPool8p35_pool35Part0192
    gPool8p35_pool35Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0197 : BasePool := (.leaf ⟨((-59,
    -7700, 6388), (9988, 325, 484), (-580, 6380, 7685)), 1, 2, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0198 : BasePool := (.leaf ⟨((4147, -1940,
    8896), (-6380, 6355, 4360), (-6496, -7480, 1397)), 1, 2, 14, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0199 : BasePool := (.node gPool8p35_pool35Part0197
    gPool8p35_pool35Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0200 : BasePool := (.leaf ⟨((-1715,
    -8780, 4480), (-7604, -1715, -6272), (6272, -4480, -6379)), 1, 2, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0201 : BasePool := (.leaf ⟨((-9325,
    1880, -3100), (3016, -725, -9512), (-2012, -9800, 109)), 1, 2, 16, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0202 : BasePool := (.node gPool8p35_pool35Part0200
    gPool8p35_pool35Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0203 : BasePool := (.node gPool8p35_pool35Part0199
    gPool8p35_pool35Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0204 : BasePool := (.node gPool8p35_pool35Part0196
    gPool8p35_pool35Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0205 : BasePool := (.leaf ⟨((8813, -3880, -2716), (-3880,
    -9205, 560), (-2716, 560, -9613)), 1, 2, 16,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0206 : BasePool := (.leaf ⟨((6667, -4760, -5744), (7400,
    3245, 5900), (-944, -8180, 5683)), 1, 2, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0207 : BasePool := (.node gPool8p35_pool35Part0205
    gPool8p35_pool35Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0208 : BasePool := (.leaf ⟨((3245, 5720, -7540), (-9464,
    2005, -2552), (52, 7960, 6061)), 1, 2, 23, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0209 : BasePool := (.leaf ⟨((-7379, 3160, -5972), (6472,
    5845, -4904), (1940, -7480, -6355)), 1, 2, 23, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0210 : BasePool := (.node gPool8p35_pool35Part0208
    gPool8p35_pool35Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0211 : BasePool := (.node gPool8p35_pool35Part0207
    gPool8p35_pool35Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0212 : BasePool := (.leaf ⟨((-9293, 3700, -224), (1420,
    2995, -9440), (-3424, -8800, -3307)), 1, 2,
    24, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0213 : BasePool := (.leaf ⟨((-9365, 3280, -1280), (944,
    -1165, -9892), (-3392, -9380, 781)), 1, 3, 1,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0214 : BasePool := (.node gPool8p35_pool35Part0212
    gPool8p35_pool35Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0215 : BasePool := (.leaf ⟨((-5075, 8620, -200), (4756,
    2605, -8408), (-7192, -4360, -5419)), 1, 3,
    1, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0216 : BasePool := (.leaf ⟨((6971, -6940, -1828), (2572,
    4795, -8396), (6700, 5380, 5125)), 1, 3, 2,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0217 : BasePool := (.node gPool8p35_pool35Part0215
    gPool8p35_pool35Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0218 : BasePool := (.node gPool8p35_pool35Part0214
    gPool8p35_pool35Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0219 : BasePool := (.node gPool8p35_pool35Part0211
    gPool8p35_pool35Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0220 : BasePool := (.node gPool8p35_pool35Part0204
    gPool8p35_pool35Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0221 : BasePool := (.leaf ⟨((-7685, -6380, 580), (484,
    325,
    9988), (-6388,
    7700, 59)), 1, 3, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0222 : BasePool := (.leaf ⟨((-7379, -6740, 472), (-1772,
    2605, 9496), (-6520, 6920,
    -3115)), 1, 3, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0223 : BasePool := (.node gPool8p35_pool35Part0221
    gPool8p35_pool35Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0224 : BasePool := (.leaf ⟨((-4589, 4360, -7748), (3752,
    -6955, -6136), (-8060,
    -5720, 1555)), 1, 3, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0225 : BasePool := (.leaf ⟨((395, -8680, -4960), (9176,
    2285, -3268), (3968, -4420,
    8051)), 1, 3, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0226 : BasePool := (.node gPool8p35_pool35Part0224
    gPool8p35_pool35Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0227 : BasePool := (.node gPool8p35_pool35Part0223
    gPool8p35_pool35Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0228 : BasePool := (.leaf ⟨((-7181, 6460, 2608), (-2108,
    1555, -9656),
    (-6640, -7480, 245)), 1, 3, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0229 : BasePool := (.leaf ⟨((9797, -2020, -196), (-1940,
    -9605, 2020),
    (-596, -1940, -9797)), 1, 3, 10, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0230 : BasePool := (.node gPool8p35_pool35Part0228
    gPool8p35_pool35Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0231 : BasePool := (.leaf ⟨((6835, -7220, 1120), (-6196,
    -4915,
    6128), (-3872, -4880, -7829)), 1, 3, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0232 : BasePool := (.leaf ⟨((-9019, 2540, -3508), (1508,
    -5755,
    -8044), (-4060, -7780, 4805)), 1, 3, 12, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0233 : BasePool := (.node gPool8p35_pool35Part0231
    gPool8p35_pool35Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0234 : BasePool := (.node gPool8p35_pool35Part0230
    gPool8p35_pool35Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0235 : BasePool := (.node gPool8p35_pool35Part0227
    gPool8p35_pool35Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0236 : BasePool := (.leaf ⟨((7795, -6080,
    1540), (-5536, -5515, 6248), (-2948, -5720, -7661)), 1, 3, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0237 : BasePool := (.leaf ⟨((2773, -7400,
    6136), (-6520, 3245, 6860), (-7064, -5900, -3923)), 1, 3, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0238 : BasePool := (.node gPool8p35_pool35Part0236
    gPool8p35_pool35Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0239 : BasePool := (.leaf ⟨((-8315,
    5380, 1420), (-5524, -7675, -3268), (-668, -3500, 9349)), 1, 3, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0240 : BasePool := (.leaf ⟨((725, 8120,
    -5800), (7384, 3475, 5788), (6712, -4700, -5741)), 1, 3, 19, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0241 : BasePool := (.node gPool8p35_pool35Part0239
    gPool8p35_pool35Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0242 : BasePool := (.node gPool8p35_pool35Part0238
    gPool8p35_pool35Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0243 : BasePool := (.leaf ⟨((4781, 8780, 392), (-3892,
    1715,
    9056), (7880, -4480, 4235)), 1, 3, 19, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0244 : BasePool := (.leaf ⟨((-3451, -8932, 2900), (-8780,
    4165, 2380), (-3332, -1724, -9275)), 1, 4, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0245 : BasePool := (.node gPool8p35_pool35Part0243
    gPool8p35_pool35Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0246 : BasePool := (.leaf ⟨((-2803, -8896, 3620), (-8704,
    3947, 2960), (-4060, -2320, -8845)), 1, 4, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0247 : BasePool := (.leaf ⟨((1427, -8536, -5020), (7064,
    -2677, 6560), (-6940, -4480, 5645)), 1, 4, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0248 : BasePool := (.node gPool8p35_pool35Part0246
    gPool8p35_pool35Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0249 : BasePool := (.node gPool8p35_pool35Part0245
    gPool8p35_pool35Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0250 : BasePool := (.node gPool8p35_pool35Part0242
    gPool8p35_pool35Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0251 : BasePool := (.node gPool8p35_pool35Part0235
    gPool8p35_pool35Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0252 : BasePool := (.node gPool8p35_pool35Part0220
    gPool8p35_pool35Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0253 : BasePool := (.node gPool8p35_pool35Part0189
    gPool8p35_pool35Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0254 : BasePool := (.node gPool8p35_pool35Part0126
    gPool8p35_pool35Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0255 : BasePool := (.leaf ⟨((-8203, 4904, 2960), (-4696,
    -2797,
    -8380), (-3280, -8260, 4595)), 1, 4, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0256 : BasePool := (.leaf ⟨((-7405, 4040, -5380), (-232,
    -8149,
    -5800), (-6724, -4168, 6125)), 1, 4, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0257 : BasePool := (.node gPool8p35_pool35Part0255
    gPool8p35_pool35Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0258 : BasePool := (.leaf ⟨((-365, 9820, -1880), (-668,
    -1901, -9800), (-9976, -232, 725)), 1, 4, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0259 : BasePool := (.leaf ⟨((3851, -4168, 8240), (9160,
    595,
    -3980), (1168, 9076, 4045)), 1, 4, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0260 : BasePool := (.node gPool8p35_pool35Part0258
    gPool8p35_pool35Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0261 : BasePool := (.node gPool8p35_pool35Part0257
    gPool8p35_pool35Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0262 : BasePool := (.leaf ⟨((7501, -3968, -5300),
    (-5600, -8075, -1880), (-3532, 4376, -8275)), 1, 4, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0263 : BasePool := (.leaf ⟨((-3629, -9128, 1900),
    (7720, -4085, -4880), (5228, -304, 8525)), 1, 4, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0264 : BasePool := (.node gPool8p35_pool35Part0262
    gPool8p35_pool35Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0265 : BasePool := (.leaf ⟨((-4499, 2632,
    -8540), (280, -9515, -3080), (-8932, -1624, 4205)), 1, 4, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0266 : BasePool := (.leaf ⟨((1133, -9544,
    2780), (-1544, -2933, -9440), (9820, 640, -1805)), 1, 4, 11, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0267 : BasePool := (.node gPool8p35_pool35Part0265
    gPool8p35_pool35Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0268 : BasePool := (.node gPool8p35_pool35Part0264
    gPool8p35_pool35Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0269 : BasePool := (.node gPool8p35_pool35Part0261
    gPool8p35_pool35Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0270 : BasePool := (.leaf ⟨((6355, -1940, 7480), (-5972,
    -7379, 3160), (4904, -6472, -5845)), 1, 4, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0271 : BasePool := (.leaf ⟨((2773, 6136, -7400), (-7064,
    -3923, -5900), (-6520, 6860, 3245)), 1, 4, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0272 : BasePool := (.node gPool8p35_pool35Part0270
    gPool8p35_pool35Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0273 : BasePool := (.leaf ⟨((-1925, -4700, 8620), (-7948,
    -4411, -4180), (5764, -7652, -2885)), 1, 4, 14,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0274 : BasePool := (.leaf ⟨((-1141, -3112, 9440), (-9880,
    -685, -1420), (1088, -9484, -2995)), 1, 4, 14,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0275 : BasePool := (.node gPool8p35_pool35Part0273
    gPool8p35_pool35Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0276 : BasePool := (.node gPool8p35_pool35Part0272
    gPool8p35_pool35Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0277 : BasePool := (.leaf ⟨((4085, 5720, -7120), (-728,
    -7571, -6500), (-9104, 3172,
    -2675)), 1, 4, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0278 : BasePool := (.leaf ⟨((-1331, 9808, -1460), (-400,
    -1525, -9880), (-9908, -1256,
    595)), 1, 4, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0279 : BasePool := (.node gPool8p35_pool35Part0277
    gPool8p35_pool35Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0280 : BasePool := (.leaf ⟨((-9139, 4052, -400), (-980,
    -1235, 9880), (3952, 9064,
    1525)), 1, 4, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0281 : BasePool := (.leaf ⟨((5645, 8240, -580), (7952,
    -5611, -2320), (-2236, 848,
    -9715)), 1, 4, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0282 : BasePool := (.node gPool8p35_pool35Part0280
    gPool8p35_pool35Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0283 : BasePool := (.node gPool8p35_pool35Part0279
    gPool8p35_pool35Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0284 : BasePool := (.node gPool8p35_pool35Part0276
    gPool8p35_pool35Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0285 : BasePool := (.node gPool8p35_pool35Part0269
    gPool8p35_pool35Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0286 : BasePool := (.leaf ⟨((4973, 6236, -6040), (164,
    -7027, -7120), (-8680, 3440, -3595)), 1, 4, 16, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0287 : BasePool := (.leaf ⟨((-1165, 9920, -580), (8768,
    1301, 4640), (4676, 32, -8845)), 1, 4, 22, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0288 : BasePool := (.node gPool8p35_pool35Part0286
    gPool8p35_pool35Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0289 : BasePool := (.leaf ⟨((6379, -6272, 4480), (4480,
    -1715, -8780), (6272, 7604, 1715)), 1, 4, 22, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0290 : BasePool := (.leaf ⟨((-7405, -6460, 1880), (-6212,
    5491,
    -5600), (2584, -5312, -8075)), 1, 4, 24, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0291 : BasePool := (.node gPool8p35_pool35Part0289
    gPool8p35_pool35Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0292 : BasePool := (.node gPool8p35_pool35Part0288
    gPool8p35_pool35Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0293 : BasePool := (.leaf ⟨((5555, -7540, -3520),
    (-140, 4147, -9104), (8320, 5104, 2197)), 1, 5, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0294 : BasePool := (.leaf ⟨((-3475, -7624, 5468), (-8120,
    5365, 2320), (-4700, -3632, -8051)), 1, 5, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0295 : BasePool := (.node gPool8p35_pool35Part0293
    gPool8p35_pool35Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0296 : BasePool := (.leaf ⟨((-9365, -944, -3392),
    (3280, 1165, -9380), (1280, -9892, -781)), 1, 5, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0297 : BasePool := (.leaf ⟨((-955, 8852, -4564), (-6460,
    2939, 7052), (7580, 3620, 5435)), 1, 5, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0298 : BasePool := (.node gPool8p35_pool35Part0296
    gPool8p35_pool35Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0299 : BasePool := (.node gPool8p35_pool35Part0295
    gPool8p35_pool35Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0300 : BasePool := (.node gPool8p35_pool35Part0292
    gPool8p35_pool35Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0301 : BasePool := (.leaf ⟨((-7795, 4640,
    4220), (1760, -4843, 8576), (6020, 7424, 2957)), 1, 5, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0302 : BasePool := (.leaf ⟨((2885, 7652, -5764),
    (-4180, -4411, -7948), (-8620, 4700, 1925)), 1, 5, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0303 : BasePool := (.node gPool8p35_pool35Part0301
    gPool8p35_pool35Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0304 : BasePool := (.leaf ⟨((2995, 9484,
    -1088), (-1420, -685, -9880), (-9440, 3112, 1141)), 1, 5, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0305 : BasePool := (.leaf ⟨((4915, 8704, -428),
    (-1280, 235, -9920), (-8620, 4928, 1229)), 1, 5, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0306 : BasePool := (.node gPool8p35_pool35Part0304
    gPool8p35_pool35Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0307 : BasePool := (.node gPool8p35_pool35Part0303
    gPool8p35_pool35Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0308 : BasePool := (.leaf ⟨((9715,
    -1856, -1508), (2080, 3445, 9160), (-1180, -9208, 3731)), 1, 5, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0309 : BasePool := (.leaf ⟨((595, 9880,
    -1460), (-9160, -43, -4024), (-3980, 1576, 9043)), 1, 5, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0310 : BasePool := (.node gPool8p35_pool35Part0308
    gPool8p35_pool35Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0311 : BasePool := (.leaf ⟨((-9005,
    4180, 1240), (3500, 8627, -3664), (-2600, -2864, -9227)), 1, 5, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0312 : BasePool := (.leaf ⟨((5555,
    -8320, 140), (-3520, -2197, 9104), (-7540, -5104, -4147)), 1, 5, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0313 : BasePool := (.node gPool8p35_pool35Part0311
    gPool8p35_pool35Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0314 : BasePool := (.node gPool8p35_pool35Part0310
    gPool8p35_pool35Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0315 : BasePool := (.node gPool8p35_pool35Part0307
    gPool8p35_pool35Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0316 : BasePool := (.node gPool8p35_pool35Part0300
    gPool8p35_pool35Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0317 : BasePool := (.node gPool8p35_pool35Part0285
    gPool8p35_pool35Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0318 : BasePool := (.leaf ⟨((5555, 6572, -5104), (-7340,
    979, -6728), (-3920, 7480, 5365)),
    1, 5, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0319 : BasePool := (.leaf ⟨((-2605, 7340, -6280), (8980,
    -557, -4376), (-3560, -6776, -6443)), 1,
    5, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0320 : BasePool := (.node gPool8p35_pool35Part0318
    gPool8p35_pool35Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0321 : BasePool := (.leaf ⟨((-8005, 5900, 1100), (5380,
    7867, -3044), (-2660, -1844, -9467)),
    1, 5, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0322 : BasePool := (.leaf ⟨((7445, 6560, 1280), (-4960,
    6707, -5524), (-4480, 3476, 8243)), 1, 5,
    16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0323 : BasePool := (.node gPool8p35_pool35Part0321
    gPool8p35_pool35Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0324 : BasePool := (.node gPool8p35_pool35Part0320
    gPool8p35_pool35Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0325 : BasePool := (.leaf ⟨((-2605, -9544, -1492),
    (-4280,
    -245, 9040), (-8660, 2992,
    -4019)), 1, 5, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0326 : BasePool := (.leaf ⟨((-7405, 5240, 4220), (-1880,
    -7637, 6184), (6460, 3784,
    6637)), 1, 5, 16, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0327 : BasePool := (.node gPool8p35_pool35Part0325
    gPool8p35_pool35Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0328 : BasePool := (.leaf ⟨((6955, 6136, -3752), (-5720,
    1555, -8060), (-4360,
    7748, 4589)), 1, 5, 19, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0329 : BasePool := (.leaf ⟨((1165, 5536, -8252), (8480,
    -4885, -2080), (-5180, -6752,
    -5261)), 1, 5, 22, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0330 : BasePool := (.node gPool8p35_pool35Part0328
    gPool8p35_pool35Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0331 : BasePool := (.node gPool8p35_pool35Part0327
    gPool8p35_pool35Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0332 : BasePool := (.node gPool8p35_pool35Part0324
    gPool8p35_pool35Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0333 : BasePool := (.leaf ⟨((3245, -8008, -5044), (8840,
    4469,
    -1408), (3380, -4000, 8525)), 1, 5, 22, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0334 : BasePool := (.leaf ⟨((-245, -200, 10000), (-7480,
    -6637,
    -316), (6640, -7484, 13)), 1, 5, 22, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0335 : BasePool := (.node gPool8p35_pool35Part0333
    gPool8p35_pool35Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0336 : BasePool := (.leaf ⟨((8045, -5320, 2660), (-5320,
    -8437,
    -784), (2660, -784, -9613)), 1, 6, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0337 : BasePool := (.leaf ⟨((6955, -3752, 6136), (-4360,
    4589, 7748),
    (-5720, -8060, 1555)), 1, 6, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0338 : BasePool := (.node gPool8p35_pool35Part0336
    gPool8p35_pool35Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0339 : BasePool := (.node gPool8p35_pool35Part0335
    gPool8p35_pool35Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0340 : BasePool := (.leaf ⟨((5075, -8584, 812), (7880,
    4235,
    -4480), (3500, 2912, 8909)), 1, 6, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0341 : BasePool := (.leaf ⟨((5435, -4564, 7052), (-7580,
    955, 6460),
    (-3620, -8852, -2939)), 1, 6, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0342 : BasePool := (.node gPool8p35_pool35Part0340
    gPool8p35_pool35Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0343 : BasePool := (.leaf ⟨((5365, 7888, 3016), (7280,
    -2509,
    -6388), (-4280, 5620, -7085)), 1, 6, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0344 : BasePool := (.leaf ⟨((-1555, 5372, -8296), (-9860,
    -1421,
    928), (-680, 8320, 5515)), 1, 6, 11, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0345 : BasePool := (.node gPool8p35_pool35Part0343
    gPool8p35_pool35Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0346 : BasePool := (.node gPool8p35_pool35Part0342
    gPool8p35_pool35Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0347 : BasePool := (.node gPool8p35_pool35Part0339
    gPool8p35_pool35Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0348 : BasePool := (.node gPool8p35_pool35Part0332
    gPool8p35_pool35Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0349 : BasePool := (.leaf ⟨((8845,
    -3248, 3364), (-3760, -661, 9248), (-2780, -9440, -1805)), 1, 6, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0350 : BasePool := (.leaf ⟨((-725,
    9976, 232), (1880, 365, -9820), (-9800, -668, -1901)), 1, 6, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0351 : BasePool := (.node gPool8p35_pool35Part0349
    gPool8p35_pool35Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0352 : BasePool := (.leaf ⟨((-2605,
    6920, 6740), (-4360, 5387, -7216), (-8620, -4816, 1613)), 1, 6, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0353 : BasePool := (.leaf ⟨((-3245,
    -8180, -4760), (-5900, 5683, -5744), (7400, 944, -6667)), 1, 6, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0354 : BasePool := (.node gPool8p35_pool35Part0352
    gPool8p35_pool35Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0355 : BasePool := (.node gPool8p35_pool35Part0351
    gPool8p35_pool35Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0356 : BasePool := (.leaf ⟨((-4165, -8908, 1844), (9020,
    -3781, 2108), (-1180, 2540, 9605)), 1, 6, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0357 : BasePool := (.leaf ⟨((-4165, 7172, -5596), (-3980,
    -6971, -5972), (-8180, -260, 5755)), 1, 6, 19, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0358 : BasePool := (.node gPool8p35_pool35Part0356
    gPool8p35_pool35Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0359 : BasePool := (.leaf ⟨((-3475, 5468, -7624), (-4700,
    -8051, -3632), (-8120, 2320, 5365)), 1, 6, 24,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0360 : BasePool := (.leaf ⟨((-9083, 356, -4180), (3244,
    6917, -6460), (2660, -7220, -6395)), 4, 1, 3,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0361 : BasePool := (.node gPool8p35_pool35Part0359
    gPool8p35_pool35Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0362 : BasePool := (.node gPool8p35_pool35Part0358
    gPool8p35_pool35Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0363 : BasePool := (.node gPool8p35_pool35Part0355
    gPool8p35_pool35Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0364 : BasePool := (.leaf ⟨((-2995, -9260, 2320), (4652,
    -3539, -8120), (8336,
    -1352, 5365)), 4, 1, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0365 : BasePool := (.leaf ⟨((-1613, 9716, 1760), (8716,
    563,
    4880), (4640, 2320,
    -8555)), 4, 1, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0366 : BasePool := (.node gPool8p35_pool35Part0364
    gPool8p35_pool35Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0367 : BasePool := (.leaf ⟨((-4843, -7424, -4640),
    (-2176,
    6157, -7580), (8480,
    -2660, -4595)), 4, 1, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0368 : BasePool := (.leaf ⟨((8627, 1036, 4960), (2036,
    -9677, -1520), (4640, 2320,
    -8555)), 4, 1, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0369 : BasePool := (.node gPool8p35_pool35Part0367
    gPool8p35_pool35Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0370 : BasePool := (.node gPool8p35_pool35Part0366
    gPool8p35_pool35Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0371 : BasePool := (.leaf ⟨((-9275, 2900, -2380), (3332,
    3451, -8780),
    (-1724, -8932, -4165)), 4, 1, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0372 : BasePool := (.leaf ⟨((2765, 8320, -4820), (4672,
    3221, 8240), (8404,
    -4528, -2995)), 4, 1, 23, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0373 : BasePool := (.node gPool8p35_pool35Part0371
    gPool8p35_pool35Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0374 : BasePool := (.leaf ⟨((5381, -6020, 5908), (-1708,
    6085, 7756),
    (-8260, -5180, 2245)), 4, 2, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0375 : BasePool := (.leaf ⟨((-6131, 1760, -7708), (1408,
    -9355, -3256),
    (-7780, -3080, 5485)), 4, 2, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0376 : BasePool := (.node gPool8p35_pool35Part0374
    gPool8p35_pool35Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0377 : BasePool := (.node gPool8p35_pool35Part0373
    gPool8p35_pool35Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0378 : BasePool := (.node gPool8p35_pool35Part0370
    gPool8p35_pool35Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0379 : BasePool := (.node gPool8p35_pool35Part0363
    gPool8p35_pool35Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0380 : BasePool := (.node gPool8p35_pool35Part0348
    gPool8p35_pool35Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0381 : BasePool := (.node gPool8p35_pool35Part0317
    gPool8p35_pool35Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0382 : BasePool := (.leaf ⟨((-1331, 1460, -9808), (9908,
    595, -1256), (400, -9880, -1525)), 4, 2, 10, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0383 : BasePool := (.leaf ⟨((-595, 9880, -1460), (1256,
    1525, 9808), (9908, 400, -1331)), 4, 2, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0384 : BasePool := (.node gPool8p35_pool35Part0382
    gPool8p35_pool35Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0385 : BasePool := (.leaf ⟨((-1709, 7220, -6712), (8588,
    4435, 2584), (4840, -5320, -6955)), 4, 2, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0386 : BasePool := (.leaf ⟨((-7483, -5180, 4156), (-3500,
    -2245, -9100), (5644, -8260, -133)), 4, 2, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0387 : BasePool := (.node gPool8p35_pool35Part0385
    gPool8p35_pool35Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0388 : BasePool := (.node gPool8p35_pool35Part0384
    gPool8p35_pool35Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0389 : BasePool := (.leaf ⟨((-2677, 9640, 64), (-9320,
    -2605, 2540), (2464, 620, 9677)), 4, 2, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0390 : BasePool := (.leaf ⟨((-4597, -4760, 7504), (8680,
    -595, 4940), (-1904, 8780, 4403)), 4, 2, 23, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0391 : BasePool := (.node gPool8p35_pool35Part0389
    gPool8p35_pool35Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0392 : BasePool := (.leaf ⟨((-133, 9100, 4156), (-8260,
    2245, -5180), (-5644, -3500, 7483)), 4, 2, 24, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0393 : BasePool := (.leaf ⟨((-6989, 6380, 3248), (-7148,
    -5965, -3664), (-400, -4880, 8725)), 4, 2, 24, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0394 : BasePool := (.node gPool8p35_pool35Part0392
    gPool8p35_pool35Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0395 : BasePool := (.node gPool8p35_pool35Part0391
    gPool8p35_pool35Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0396 : BasePool := (.node gPool8p35_pool35Part0388
    gPool8p35_pool35Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0397 : BasePool := (.leaf ⟨((-4235, 5120, -7480), (3616,
    8525, 3788), (8312, -1100, -5459)), 4, 2,
    24, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0398 : BasePool := (.leaf ⟨((-517, 7540, 6556), (-9820,
    -1595, 1060), (1844, -6380, 7483)), 4, 3, 8,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0399 : BasePool := (.node gPool8p35_pool35Part0397
    gPool8p35_pool35Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0400 : BasePool := (.leaf ⟨((-307, 10000, 76), (-9040,
    -245,
    -4280), (-4276, -200, 9043)), 4, 3, 8,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0401 : BasePool := (.leaf ⟨((3731, 8680, 3292), (-8792,
    2165, 4256), (2980, -4480, 8435)), 4, 3, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0402 : BasePool := (.node gPool8p35_pool35Part0400
    gPool8p35_pool35Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0403 : BasePool := (.node gPool8p35_pool35Part0399
    gPool8p35_pool35Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0404 : BasePool := (.leaf ⟨((1915, 3380, -9220), (-7844,
    -5125, -3508), (-5908, 7900, 1669)), 4, 3,
    10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0405 : BasePool := (.leaf ⟨((8845, -580, 4640), (196,
    9965,
    872), (-4672, -680, 8821)), 4, 3, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0406 : BasePool := (.node gPool8p35_pool35Part0404
    gPool8p35_pool35Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0407 : BasePool := (.leaf ⟨((6805, -7120, 1760), (-304,
    2125, 9772), (-7328, -6700, 1229)), 4, 3, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0408 : BasePool := (.leaf ⟨((-1525, 9880, 400), (-1256,
    -595, 9908), (9808, 1460, 1331)), 4, 3, 23, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0409 : BasePool := (.node gPool8p35_pool35Part0407
    gPool8p35_pool35Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0410 : BasePool := (.node gPool8p35_pool35Part0406
    gPool8p35_pool35Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0411 : BasePool := (.node gPool8p35_pool35Part0403
    gPool8p35_pool35Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0412 : BasePool := (.node gPool8p35_pool35Part0396
    gPool8p35_pool35Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0413 : BasePool := (.leaf ⟨((1901, 9820, 232), (-668,
    365,
    -9976), (-9800, 1880,
    725)), 4, 3, 24, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0414 : BasePool := (.leaf ⟨((-725, -5800, 8120), (-4808,
    -6931, -5380), (8744, -4292,
    -2285)), 4, 4, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0415 : BasePool := (.node gPool8p35_pool35Part0413
    gPool8p35_pool35Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0416 : BasePool := (.leaf ⟨((3443, 9376, 580), (8224,
    -3307,
    4640), (4540, -1120,
    -8845)), 4, 4, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0417 : BasePool := (.leaf ⟨((2605, -9640, 620), (5048,
    811,
    -8600), (8236, 2552, 5075)), 4,
    4, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0418 : BasePool := (.node gPool8p35_pool35Part0416
    gPool8p35_pool35Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0419 : BasePool := (.node gPool8p35_pool35Part0415
    gPool8p35_pool35Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0420 : BasePool := (.leaf ⟨((-4885, 2080, -8480), (-6752,
    5261, 5180), (5536, 8252,
    -1165)), 4, 4, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0421 : BasePool := (.leaf ⟨((-371, 6128, -7900), (-5680,
    -6635, -4880), (-8228, 4304,
    3725)), 4, 4, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0422 : BasePool := (.node gPool8p35_pool35Part0420
    gPool8p35_pool35Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0423 : BasePool := (.leaf ⟨((-3947, 6896, 6080), (9104,
    3853, 1540), (-1280, 6140,
    -7795)), 4, 4, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0424 : BasePool := (.leaf ⟨((7163, -5684, 4060), (6916,
    6587, -2980), (-980, 4940,
    8645)), 4, 4, 19, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0425 : BasePool := (.node gPool8p35_pool35Part0423
    gPool8p35_pool35Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0426 : BasePool := (.node gPool8p35_pool35Part0422
    gPool8p35_pool35Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0427 : BasePool := (.node gPool8p35_pool35Part0419
    gPool8p35_pool35Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0428 : BasePool := (.leaf ⟨((-8075, 5600, 1880), (3968,
    7501,
    -5300), (-4376, -3532, -8275)), 4, 4, 20, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0429 : BasePool := (.leaf ⟨((8339, -3752, 4060), (-1400,
    5675,
    8120), (-5348, -7336, 4205)), 4, 4, 22, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0430 : BasePool := (.node gPool8p35_pool35Part0428
    gPool8p35_pool35Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0431 : BasePool := (.leaf ⟨((2419, 9008, 3620), (-560,
    -3595,
    9320), (9692, -2456, -365)), 4, 4, 22, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0432 : BasePool := (.leaf ⟨((-9395, 3308, 944), (-2540,
    -4819,
    -8392), (-2320, -8120, 5365)), 4, 5, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0433 : BasePool := (.node gPool8p35_pool35Part0431
    gPool8p35_pool35Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0434 : BasePool := (.node gPool8p35_pool35Part0430
    gPool8p35_pool35Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0435 : BasePool := (.leaf ⟨((9355, -3520, 440),
    (-1760, -5683, -8044), (3080, 7444, -5933)), 4, 5, 11, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0436 : BasePool := (.leaf ⟨((5995, 8000, -400),
    (-5120, 3443, -7876), (-6160, 4924, 6157)), 4, 5, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0437 : BasePool := (.node gPool8p35_pool35Part0435
    gPool8p35_pool35Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0438 : BasePool := (.leaf ⟨((1925, -4076,
    8932), (9380, -1925, -2900), (2900, 8932, 3451)), 4, 5, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0439 : BasePool := (.leaf ⟨((1555, -9412, -3016),
    (260, 3091, -9512), (9880, 1400, 725)), 4, 5, 22, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0440 : BasePool := (.node gPool8p35_pool35Part0438
    gPool8p35_pool35Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0441 : BasePool := (.node gPool8p35_pool35Part0437
    gPool8p35_pool35Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0442 : BasePool := (.node gPool8p35_pool35Part0434
    gPool8p35_pool35Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0443 : BasePool := (.node gPool8p35_pool35Part0427
    gPool8p35_pool35Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0444 : BasePool := (.node gPool8p35_pool35Part0412
    gPool8p35_pool35Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0445 : BasePool := (.leaf ⟨((8555, -4640, 2320), (-4960,
    -8627, 1036), (1520, -2036, -9677)), 4, 6, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0446 : BasePool := (.leaf ⟨((-4165, 8452, 3364), (8180,
    1861, 5452), (3980, 5020, -7685)), 4, 6, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0447 : BasePool := (.node gPool8p35_pool35Part0445
    gPool8p35_pool35Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0448 : BasePool := (.leaf ⟨((-245, 4280, -9040), (200,
    9043,
    4276), (10000, -76, -307)), 4, 6, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0449 : BasePool := (.leaf ⟨((-1925,
    3308, -9244), (4700, 8581, 2092), (8620, -3940, -3205)), 4, 6, 6, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0450 : BasePool := (.node gPool8p35_pool35Part0448
    gPool8p35_pool35Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0451 : BasePool := (.node gPool8p35_pool35Part0447
    gPool8p35_pool35Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0452 : BasePool := (.leaf ⟨((5365, -7888, -3016), (3920,
    5491, -7388), (7480, 2780, 6035)), 4, 6, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0453 : BasePool := (.leaf ⟨((6035, -7652, -2264), (-2020,
    -4211, 8848), (-7720, -4880, -4085)), 4, 6, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0454 : BasePool := (.node gPool8p35_pool35Part0452
    gPool8p35_pool35Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0455 : BasePool := (.leaf ⟨((-1595, 6380, -7540), (-1060,
    7483, 6556), (9820, 1844, -517)), 4, 6, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0456 : BasePool := (.leaf ⟨((-4045, -1760, 8980), (6560,
    -7403, 1504), (6380, 6496, 4147)), 4, 6, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0457 : BasePool := (.node gPool8p35_pool35Part0455
    gPool8p35_pool35Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0458 : BasePool := (.node gPool8p35_pool35Part0454
    gPool8p35_pool35Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0459 : BasePool := (.node gPool8p35_pool35Part0451
    gPool8p35_pool35Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0460 : BasePool := (.leaf ⟨((-7405, 6460, -1880), (-4220,
    -6637, -6184), (-5240, -3784, 7637)), 4,
    6, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0461 : BasePool := (.leaf ⟨((9395, -3380, 640), (-2740,
    -6227, 7336), (-2080, -7064, -6773)), 4, 6,
    22, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0462 : BasePool := (.node gPool8p35_pool35Part0460
    gPool8p35_pool35Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0463 : BasePool := (.leaf ⟨((-6003, 8004, 0), (-5796,
    -4347,
    6900), (5520, 4140, 7245)), 0, 4,
    0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0464 : BasePool := (.leaf ⟨((8845, -4640, 580), (-2320,
    -3277, 9164), (-4060, -8236, -3973)), 1, 5, 11,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0465 : BasePool := (.node gPool8p35_pool35Part0463
    gPool8p35_pool35Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0466 : BasePool := (.node gPool8p35_pool35Part0462
    gPool8p35_pool35Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0467 : BasePool := (.leaf ⟨((-3335, -7682, -5474), (6670,
    2185, -7130), (6670, -6026, 4393)),
    1, 6, 0, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0468 : BasePool := (.leaf ⟨((1495, -9338, -3266), (230,
    3335, -9430), (9890, 1334, 713)), 1, 6, 0,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0469 : BasePool := (.node gPool8p35_pool35Part0467
    gPool8p35_pool35Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0470 : BasePool := (.leaf ⟨((1363, 8120, 5684), (8120,
    -4205, 4060), (5684, 4060, -7163)), 4, 2, 13,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0471 : BasePool := (.leaf ⟨((7015, 4094, -5842), (-2530,
    -6233, -7406), (-6670, 6670, -3335)), 4, 6, 0,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0472 : BasePool := (.node gPool8p35_pool35Part0470
    gPool8p35_pool35Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0473 : BasePool := (.node gPool8p35_pool35Part0469
    gPool8p35_pool35Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0474 : BasePool := (.node gPool8p35_pool35Part0466
    gPool8p35_pool35Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0475 : BasePool := (.node gPool8p35_pool35Part0459
    gPool8p35_pool35Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0476 : BasePool := (.leaf ⟨((8845, -4060, -2320), (4292,
    9019, 580), (1856,
    -1508, 9715)), 4, 4, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0477 : BasePool := (.leaf ⟨((-2295, 8490, -4770), (-7830,
    1305, 6090), (5790, 5130,
    6345)), 0, 0, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0478 : BasePool := (.node gPool8p35_pool35Part0476
    gPool8p35_pool35Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0479 : BasePool := (.leaf ⟨((3255, 6030, 7290), (-5310,
    7545, -3870), (-7830,
    -2610, 5655)), 0, 0, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0480 : BasePool := (.leaf ⟨((-8005, 2660, -5380), (-4060,
    4205, 8120), (4420, 8680,
    -2285)), 1, 0, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0481 : BasePool := (.node gPool8p35_pool35Part0479
    gPool8p35_pool35Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0482 : BasePool := (.node gPool8p35_pool35Part0478
    gPool8p35_pool35Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0483 : BasePool := (.leaf ⟨((-5965, 4880, 6380), (3520,
    -5555, 7540),
    (7220, 6740, 1595)), 1, 0, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0484 : BasePool := (.leaf ⟨((5075, 7880, 3500), (5800,
    -6125, 5380), (6380,
    -700, -7675)), 1, 0, 11, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0485 : BasePool := (.node gPool8p35_pool35Part0483
    gPool8p35_pool35Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0486 : BasePool := (.leaf ⟨((-5755, 3620, 7340), (7780,
    -365, 6280), (2540,
    9320, -2605)), 1, 0, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0487 : BasePool := (.leaf ⟨((4045, -8980, 1760), (1420,
    -1285, -9820), (9040, 4220,
    755)), 4, 0, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0488 : BasePool := (.node gPool8p35_pool35Part0486
    gPool8p35_pool35Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0489 : BasePool := (.node gPool8p35_pool35Part0485
    gPool8p35_pool35Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0490 : BasePool := (.node gPool8p35_pool35Part0482
    gPool8p35_pool35Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0491 : BasePool := (.leaf ⟨((4525, 3700, -8120), (-2380,
    9275,
    2900), (8600, 620, 5075)), 1, 0, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0492 : BasePool := (.leaf ⟨((4595, 7580, 4640), (8380,
    -5435, 580),
    (2960, 3620, -8845)), 1, 0, 19, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0493 : BasePool := (.node gPool8p35_pool35Part0491
    gPool8p35_pool35Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0494 : BasePool := (.leaf ⟨((-245, 9040, -4280), (5840,
    3605, 7280),
    (8120, -2320, -5365)), 1, 0, 24, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0495 : BasePool := (.leaf ⟨((245, -9800, -2000), (-200,
    -2005, 9800),
    (-10000, -200, -245)), 4, 0, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0496 : BasePool := (.node gPool8p35_pool35Part0494
    gPool8p35_pool35Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0497 : BasePool := (.node gPool8p35_pool35Part0493
    gPool8p35_pool35Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0498 : BasePool := (.leaf ⟨((-5845, 3160, 7480), (-40,
    9205,
    -3920), (-8120, -2320, -5365)), 4, 0, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0499 : BasePool := (.leaf ⟨((5895, 7710, 2430), (7470,
    -6345,
    2010), (3090, 630, -9495)), 0, 0, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0500 : BasePool := (.node gPool8p35_pool35Part0498
    gPool8p35_pool35Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0501 : BasePool := (.leaf ⟨((-5415, -6930, -4770), (3870,
    2985, -8730), (7470, -6570, 1065)), 0, 0, 24, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0502 : BasePool := (.leaf ⟨((-595, 4760, 8780), (9160,
    -3245,
    2380), (3980, 8180, -4165)), 1, 0, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0503 : BasePool := (.node gPool8p35_pool35Part0501
    gPool8p35_pool35Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0504 : BasePool := (.node gPool8p35_pool35Part0500
    gPool8p35_pool35Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0505 : BasePool := (.node gPool8p35_pool35Part0497
    gPool8p35_pool35Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0506 : BasePool := (.node gPool8p35_pool35Part0490
    gPool8p35_pool35Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0507 : BasePool := (.node gPool8p35_pool35Part0475
    gPool8p35_pool35Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0508 : BasePool := (.node gPool8p35_pool35Part0444
    gPool8p35_pool35Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0509 : BasePool := (.node gPool8p35_pool35Part0381
    gPool8p35_pool35Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p35_pool35Part0510 : BasePool := (.node gPool8p35_pool35Part0254
    gPool8p35_pool35Part0509)

/-- Generated certificate root. -/
noncomputable def pool35 : BasePool := gPool8p35_pool35Part0510

theorem pool35_ok : poolValid 23 29 dirs23 dirs29 pool35 = true := by
  decide +kernel

end Sun273568.Quad.Geo8
