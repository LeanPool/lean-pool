/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable8

/-! # Quad Geo Pool8p49 -/

@[expose] public section

namespace Sun273568.Quad.Geo8
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool49` for the quad geo pool8p49 case. -/
noncomputable abbrev gPool8p49_pool49Part0000 : BasePool := (.leaf ⟨((-1305, -9222, -3654),
    (-9870,
    1575, -450), (990, 3546, -9303)), 0, 6, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0001 : BasePool := (.leaf ⟨((-585, 8814, 4698), (-6630,
    3177,
    -6786), (-7470, -3510, 5655)), 0, 6, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0002 : BasePool := (.node gPool8p49_pool49Part0000
    gPool8p49_pool49Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0003 : BasePool := (.leaf ⟨((-1305, 3654, -9222), (-990,
    -9303, -3546), (-9870, 450, 1575)), 0, 6, 15, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0004 : BasePool := (.leaf ⟨((5895, 7470, 3090), (6570,
    -2199,
    -7218), (-4710, 6282, -6201)), 0, 6, 16, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0005 : BasePool := (.node gPool8p49_pool49Part0003
    gPool8p49_pool49Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0006 : BasePool := (.node gPool8p49_pool49Part0002
    gPool8p49_pool49Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0007 : BasePool := (.leaf ⟨((-1235, -980, 9880),
    (-4820, -8645, -1460), (8680, -4940, 595)), 1, 0, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0008 : BasePool := (.leaf ⟨((-5755, 2540, -7780), (7340,
    -2605, -6280), (-3620, -9320, -365)), 1, 0, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0009 : BasePool := (.node gPool8p49_pool49Part0007
    gPool8p49_pool49Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0010 : BasePool := (.leaf ⟨((205, 9940, 1120), (6860,
    -955, 7220), (7280, 620, -6835)), 1, 0, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0011 : BasePool := (.leaf ⟨((-2165, 8680, 4480), (8680,
    -395,
    4960), (4480, 4960, -7445)), 1, 0, 7, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0012 : BasePool := (.node gPool8p49_pool49Part0010
    gPool8p49_pool49Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0013 : BasePool := (.node gPool8p49_pool49Part0009
    gPool8p49_pool49Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0014 : BasePool := (.node gPool8p49_pool49Part0006
    gPool8p49_pool49Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0015 : BasePool := (.leaf ⟨((245, -7480,
    -6640), (7880, 4235, -4480), (6160, -5120, 5995)), 1, 0, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0016 : BasePool := (.leaf ⟨((-4885, -2080,
    8480), (8480, -3445, 4040), (2080, 9160, 3445)), 1, 0, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0017 : BasePool := (.node gPool8p49_pool49Part0015
    gPool8p49_pool49Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0018 : BasePool := (.leaf ⟨((8555, 4880,
    1760), (-2320, 6635, -7120), (-4640, 5680, 6805)), 1, 0, 16, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0019 : BasePool := (.leaf ⟨((-395, 4960, 8680),
    (4960, -7445, 4480), (8680, 4480, -2165)), 1, 0, 19, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0020 : BasePool := (.node gPool8p49_pool49Part0018
    gPool8p49_pool49Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0021 : BasePool := (.node gPool8p49_pool49Part0017
    gPool8p49_pool49Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0022 : BasePool := (.leaf ⟨((365, 1880,
    -9820), (6520, 7405, 1660), (7580, -6460, -955)), 1, 0, 19, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0023 : BasePool := (.leaf ⟨((-1235, 8680, 4820),
    (-9880, -595, -1460), (-980, -4940, 8645)), 2, 0, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0024 : BasePool := (.node gPool8p49_pool49Part0022
    gPool8p49_pool49Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0025 : BasePool := (.leaf ⟨((1805, -640, 9820),
    (-3440, -9395, 20), (9220, -3380, -1915)), 2, 0, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0026 : BasePool := (.leaf ⟨((2605, -4280, 8660), (-6920,
    -7085, -1420), (6740, -5620, -4805)), 2, 0, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0027 : BasePool := (.node gPool8p49_pool49Part0025
    gPool8p49_pool49Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0028 : BasePool := (.node gPool8p49_pool49Part0024
    gPool8p49_pool49Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0029 : BasePool := (.node gPool8p49_pool49Part0021
    gPool8p49_pool49Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0030 : BasePool := (.node gPool8p49_pool49Part0014
    gPool8p49_pool49Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0031 : BasePool := (.leaf ⟨((-5365, 4280, -7280), (8120,
    245, -5840), (-2320, -9040, -3605)), 2, 0, 8, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0032 : BasePool := (.leaf ⟨((-4165, 3980, -8180), (8780,
    -595, -4760), (-2380, -9160, -3245)), 2, 0, 9, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0033 : BasePool := (.node gPool8p49_pool49Part0031
    gPool8p49_pool49Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0034 : BasePool := (.leaf ⟨((-1165, 5180, -8480), (9380,
    -2245, -2660), (-3280, -8260, -4595)), 2, 0, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0035 : BasePool := (.leaf ⟨((-8555, -4640, -2320),
    (-1760,
    6805, -7120), (4880, -5680, -6635)), 2, 0, 20, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0036 : BasePool := (.node gPool8p49_pool49Part0034
    gPool8p49_pool49Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0037 : BasePool := (.node gPool8p49_pool49Part0033
    gPool8p49_pool49Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0038 : BasePool := (.leaf ⟨((3245, -5720, -7540), (-5720,
    5165, -6380), (7540, 6380, -1595)), 3, 0,
    8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0039 : BasePool := (.leaf ⟨((3595, 560, -9320), (3440,
    9205,
    1880), (8680, -3880, 3115)), 3, 0, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0040 : BasePool := (.node gPool8p49_pool49Part0038
    gPool8p49_pool49Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0041 : BasePool := (.leaf ⟨((-7435, 2320, -6280), (1520,
    -8555, -4960), (-6520, -4640, 6005)), 3, 0, 12,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0042 : BasePool := (.leaf ⟨((-7795, -2660, -5680),
    (-1540,
    9595, -2380), (6080, -980, -7885)), 3, 0, 13,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0043 : BasePool := (.node gPool8p49_pool49Part0041
    gPool8p49_pool49Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0044 : BasePool := (.node gPool8p49_pool49Part0040
    gPool8p49_pool49Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0045 : BasePool := (.node gPool8p49_pool49Part0037
    gPool8p49_pool49Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0046 : BasePool := (.leaf ⟨((5995, 5120, 6160), (4480,
    4235,
    -7880), (-6640, 7480,
    245)), 3, 0, 13, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0047 : BasePool := (.leaf ⟨((-4885, -8480, -2080),
    (-2080,
    3445, -9160), (8480, -4040,
    -3445)), 3, 0, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0048 : BasePool := (.node gPool8p49_pool49Part0046
    gPool8p49_pool49Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0049 : BasePool := (.leaf ⟨((-9395, -2320, -2540), (2080,
    -9715, 1180), (-2740,
    580, 9605)), 3, 0, 20, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0050 : BasePool := (.leaf ⟨((955, 620, 9940), (-7220,
    -6835,
    1120), (6860, -7280,
    -205)), 3, 0, 22, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0051 : BasePool := (.node gPool8p49_pool49Part0049
    gPool8p49_pool49Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0052 : BasePool := (.node gPool8p49_pool49Part0048
    gPool8p49_pool49Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0053 : BasePool := (.leaf ⟨((685, -1420, -9880), (-8180,
    -5755, 260),
    (-5720, 8060, -1555)), 4, 0, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0054 : BasePool := (.leaf ⟨((-1285, 1420, 9820), (-8980,
    4045, -1760),
    (-4220, -9040, 755)), 4, 0, 4, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0055 : BasePool := (.node gPool8p49_pool49Part0053
    gPool8p49_pool49Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0056 : BasePool := (.leaf ⟨((-1235, 980, -9880), (4820,
    -8645,
    -1460), (-8680, -4940, 595)), 4, 0, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0057 : BasePool := (.leaf ⟨((-3835, -2180, 8980), (9220,
    -1555, 3560),
    (620, 9640, 2605)), 4, 0, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0058 : BasePool := (.node gPool8p49_pool49Part0056
    gPool8p49_pool49Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0059 : BasePool := (.node gPool8p49_pool49Part0055
    gPool8p49_pool49Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0060 : BasePool := (.node gPool8p49_pool49Part0052
    gPool8p49_pool49Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0061 : BasePool := (.node gPool8p49_pool49Part0045
    gPool8p49_pool49Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0062 : BasePool := (.node gPool8p49_pool49Part0030
    gPool8p49_pool49Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0063 : BasePool := (.leaf ⟨((-5435,
    -580, -8380), (-3620, -8845, 2960), (-7580, 4640, 4595)), 4, 0, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0064 : BasePool := (.leaf ⟨((3445, -4360,
    -8320), (-7160, -6955, 680), (-6080, 5720, -5515)), 4, 0, 22, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0065 : BasePool := (.node gPool8p49_pool49Part0063
    gPool8p49_pool49Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0066 : BasePool := (.leaf ⟨((-7545,
    1530, -6390), (-5202, -7335, 4386), (-4014, 6630, 6327)), 0, 3, 9, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0067 : BasePool := (.leaf ⟨((-5481,
    -6090, -5742), (-7710, 6345, 630), (3258, 4770, -8169)), 0, 3, 10, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0068 : BasePool := (.node gPool8p49_pool49Part0066
    gPool8p49_pool49Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0069 : BasePool := (.node gPool8p49_pool49Part0065
    gPool8p49_pool49Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0070 : BasePool := (.leaf ⟨((5655, 7830, 2610), (1278,
    2295,
    -9654), (-8154, 5790, 297)), 0, 3, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0071 : BasePool := (.leaf ⟨((-1527, -2790, 9486), (-9486,
    -2295, -2202), (2790, -9330, -2295)), 0, 3, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0072 : BasePool := (.node gPool8p49_pool49Part0070
    gPool8p49_pool49Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0073 : BasePool := (.leaf ⟨((-729, 90, -9978), (-2430,
    -9705, 90), (-9678, 2430, 729)), 0, 3, 24, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0074 : BasePool := (.leaf ⟨((8361, 5202, 1770), (4698,
    -8439, 2610), (2850, -1350, -9495)), 0, 4, 1, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0075 : BasePool := (.node gPool8p49_pool49Part0073
    gPool8p49_pool49Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0076 : BasePool := (.node gPool8p49_pool49Part0072
    gPool8p49_pool49Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0077 : BasePool := (.node gPool8p49_pool49Part0069
    gPool8p49_pool49Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0078 : BasePool := (.leaf ⟨((3465, 6930, 6330), (6534,
    3063,
    -6930), (-6738, 6534, -3465)), 0, 4,
    5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0079 : BasePool := (.leaf ⟨((231, 5742, -8190), (7542,
    -5481, -3630), (-6570, -6090, -4455)), 0, 4, 18,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0080 : BasePool := (.node gPool8p49_pool49Part0078
    gPool8p49_pool49Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0081 : BasePool := (.leaf ⟨((7575, 1674, -6318), (4050,
    -8793, 2526), (-5130, -4470, -7335)), 0, 5,
    1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0082 : BasePool := (.leaf ⟨((7575, -162, 6534), (-5130,
    -6345, 5790), (4050, -7734, -4887)), 0, 5, 17,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0083 : BasePool := (.node gPool8p49_pool49Part0081
    gPool8p49_pool49Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0084 : BasePool := (.node gPool8p49_pool49Part0080
    gPool8p49_pool49Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0085 : BasePool := (.leaf ⟨((-7335, -6654, -1422),
    (-1770,
    -153, 9846), (-6570, 7470,
    -1065)), 0, 5, 23, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0086 : BasePool := (.leaf ⟨((-855, 3510, 9330), (-9810,
    -1959, -162), (1770, -9162,
    3609)), 0, 5, 23, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0087 : BasePool := (.node gPool8p49_pool49Part0085
    gPool8p49_pool49Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0088 : BasePool := (.leaf ⟨((-5655, 4698, 6786), (-3870,
    -8775, 2850), (7290,
    -1014, 6777)), 0, 6, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0089 : BasePool := (.leaf ⟨((-1065, -774, -9918), (4770,
    -8793, 174), (-8730, -4710,
    1305)), 0, 6, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0090 : BasePool := (.node gPool8p49_pool49Part0088
    gPool8p49_pool49Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0091 : BasePool := (.node gPool8p49_pool49Part0087
    gPool8p49_pool49Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0092 : BasePool := (.node gPool8p49_pool49Part0084
    gPool8p49_pool49Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0093 : BasePool := (.node gPool8p49_pool49Part0077
    gPool8p49_pool49Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0094 : BasePool := (.leaf ⟨((1305, -9870, -990), (-6090,
    -9, -7938), (7830, 1638, -6009)), 0, 6, 12, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0095 : BasePool := (.leaf ⟨((-585, -8814, -4698), (6630,
    3177,
    -6786), (7470, -3510, 5655)), 0, 6, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0096 : BasePool := (.node gPool8p49_pool49Part0094
    gPool8p49_pool49Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0097 : BasePool := (.leaf ⟨((-2295, -9738, -66), (4770,
    -1065, -8730), (8490, -2034, 4887)), 0, 6, 14, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0098 : BasePool := (.leaf ⟨((-2985, -1098, -9486), (3870,
    -9225, -150), (-8730, -3714, 3177)), 0, 6, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0099 : BasePool := (.node gPool8p49_pool49Part0097
    gPool8p49_pool49Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0100 : BasePool := (.node gPool8p49_pool49Part0096
    gPool8p49_pool49Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0101 : BasePool := (.leaf ⟨((-1065, 1422,
    -9846), (-6570, 7335, 1770), (7470, 6654, 153)), 0, 6, 21, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0102 : BasePool := (.leaf ⟨((4085, 4880, -7720),
    (-7120, -3595, -6040), (-5720, 7960, 2005)), 1, 0, 7, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0103 : BasePool := (.node gPool8p49_pool49Part0101
    gPool8p49_pool49Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0104 : BasePool := (.leaf ⟨((2765, 8780,
    3920), (4820, -4795, 7340), (8320, -140, -5555)), 1, 0, 23, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0105 : BasePool := (.leaf ⟨((9005, 3500, 2600),
    (-3500, 2245, 9100), (2600, -9100, 3245)), 1, 0, 23, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0106 : BasePool := (.node gPool8p49_pool49Part0104
    gPool8p49_pool49Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0107 : BasePool := (.node gPool8p49_pool49Part0103
    gPool8p49_pool49Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0108 : BasePool := (.node gPool8p49_pool49Part0100
    gPool8p49_pool49Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0109 : BasePool := (.leaf ⟨((-6955, 680, -7160), (5720,
    -5515, -6080), (-4360, -8320, 3445)), 2, 0, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0110 : BasePool := (.leaf ⟨((-3245, 2380, -9160), (8180,
    -4165, -3980), (-4760, -8780, -595)), 2, 0, 20, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0111 : BasePool := (.node gPool8p49_pool49Part0109
    gPool8p49_pool49Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0112 : BasePool := (.leaf ⟨((1525, -4880, 8600), (-400,
    -8725, -4880), (9880, 400, -1525)), 2, 0, 20, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0113 : BasePool := (.leaf ⟨((-4525, 2380, 8600), (-3700,
    -9275, 620), (8120, -2900, 5075)), 3, 0, 4, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0114 : BasePool := (.node gPool8p49_pool49Part0112
    gPool8p49_pool49Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0115 : BasePool := (.node gPool8p49_pool49Part0111
    gPool8p49_pool49Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0116 : BasePool := (.leaf ⟨((6805, 1760, 7120), (4640,
    -8555, -2320), (5680, 4880, -6635)), 3, 0, 16, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0117 : BasePool := (.leaf ⟨((-6355, 6040, 4820), (-4360,
    -7955, 4220), (6380, 580, 7685)), 3, 0, 22, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0118 : BasePool := (.node gPool8p49_pool49Part0116
    gPool8p49_pool49Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0119 : BasePool := (.leaf ⟨((-7445, -4960, -4480),
    (-4960,
    -395, 8680), (-4480, 8680, -2165)), 4, 0, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0120 : BasePool := (.leaf ⟨((-6395, -4180, -6460),
    (-4180,
    -5165, 7480), (-6460, 7480, 1555)), 4, 0, 21,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0121 : BasePool := (.node gPool8p49_pool49Part0119
    gPool8p49_pool49Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0122 : BasePool := (.node gPool8p49_pool49Part0118
    gPool8p49_pool49Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0123 : BasePool := (.node gPool8p49_pool49Part0115
    gPool8p49_pool49Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0124 : BasePool := (.node gPool8p49_pool49Part0108
    gPool8p49_pool49Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0125 : BasePool := (.node gPool8p49_pool49Part0093
    gPool8p49_pool49Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0126 : BasePool := (.node gPool8p49_pool49Part0062
    gPool8p49_pool49Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0127 : BasePool := (.leaf ⟨((2985, -8730, -3870), (-9486,
    -3177, -150), (-1098, 3714, -9225)), 0, 4, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0128 : BasePool := (.leaf ⟨((-1235, -4820, 8680), (7316,
    -6355,
    -2488), (6712, 6040, 4309)), 1, 3, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0129 : BasePool := (.node gPool8p49_pool49Part0127
    gPool8p49_pool49Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0130 : BasePool := (.leaf ⟨((-3091, 1400, -9412), (9512,
    725,
    -3016), (260, -9880, -1555)), 1, 3, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0131 : BasePool := (.leaf ⟨((-6989, -6860, -2048),
    (-5452,
    3245,
    7736), (-4640, 6520, -6005)), 1, 3, 4, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0132 : BasePool := (.node gPool8p49_pool49Part0130
    gPool8p49_pool49Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0133 : BasePool := (.node gPool8p49_pool49Part0129
    gPool8p49_pool49Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0134 : BasePool := (.leaf ⟨((-6443, -680, 7624),
    (-7480, -1555, -6460), (1624, -9860, 493)), 1, 3, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0135 : BasePool := (.leaf ⟨((-5125, -5380, -6700),
    (-596, 8005, -5972), (8572, -2660, -4421)), 1, 3, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0136 : BasePool := (.node gPool8p49_pool49Part0134
    gPool8p49_pool49Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0137 : BasePool := (.leaf ⟨((-1421, 2320,
    9628), (-6128, 7435, -2696), (-7780, -6280, 365)), 1, 3, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0138 : BasePool := (.leaf ⟨((1669, 5020,
    -8492), (308, -8635, -5044), (-9860, 580, -1595)), 1, 3, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0139 : BasePool := (.node gPool8p49_pool49Part0137
    gPool8p49_pool49Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0140 : BasePool := (.node gPool8p49_pool49Part0136
    gPool8p49_pool49Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0141 : BasePool := (.node gPool8p49_pool49Part0133
    gPool8p49_pool49Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0142 : BasePool := (.leaf ⟨((-2885, 8620, 4180), (-5764,
    1925, -7948), (-7652, -4700, 4411)), 1, 3, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0143 : BasePool := (.leaf ⟨((13, 10000, 316), (-6640,
    245,
    -7480), (-7484, -200, 6637)), 1, 3, 14, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0144 : BasePool := (.node gPool8p49_pool49Part0142
    gPool8p49_pool49Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0145 : BasePool := (.leaf ⟨((-6989, -6380, -3248), (748,
    -5165, 8536), (-7120, 5720, 4085)), 1, 3, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0146 : BasePool := (.leaf ⟨((8821, -680, 4672), (872,
    9965,
    -196), (-4640, 580, 8845)), 1, 3, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0147 : BasePool := (.node gPool8p49_pool49Part0145
    gPool8p49_pool49Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0148 : BasePool := (.node gPool8p49_pool49Part0144
    gPool8p49_pool49Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0149 : BasePool := (.leaf ⟨((5237, -6040, -6016), (-7720,
    -6355, -340), (-3616, 4820, -7987)), 1, 3, 19, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0150 : BasePool := (.leaf ⟨((4147, 7540, 5104), (-140,
    -5555, 8320), (9104, -3520, -2197)), 1, 3, 20, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0151 : BasePool := (.node gPool8p49_pool49Part0149
    gPool8p49_pool49Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0152 : BasePool := (.leaf ⟨((-4411, -52, -8980), (4540,
    -8645, -2180), (-7748, -5036, 3835)), 1, 4, 1,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0153 : BasePool := (.leaf ⟨((-661, 3248, 9440), (3760,
    8845,
    -2780), (-9248, 3364, -1805)), 1, 4, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0154 : BasePool := (.node gPool8p49_pool49Part0152
    gPool8p49_pool49Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0155 : BasePool := (.node gPool8p49_pool49Part0151
    gPool8p49_pool49Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0156 : BasePool := (.node gPool8p49_pool49Part0148
    gPool8p49_pool49Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0157 : BasePool := (.node gPool8p49_pool49Part0141
    gPool8p49_pool49Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0158 : BasePool := (.leaf ⟨((1555, -5240, 8380), (4792,
    7819, 4000), (-8644, 3392,
    3725)), 1, 4, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0159 : BasePool := (.leaf ⟨((3443, -4924, 8000), (7876,
    6157, 400), (-5120, 6160, 5995)), 1,
    4, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0160 : BasePool := (.node gPool8p49_pool49Part0158
    gPool8p49_pool49Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0161 : BasePool := (.leaf ⟨((235, -1280, -9920), (7168,
    -6899, 1060), (-6976, -7132, 755)), 1,
    4, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0162 : BasePool := (.leaf ⟨((-685, -1420, -9880), (332,
    -9901, 1400), (-9976, -232, 725)), 1, 4, 8,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0163 : BasePool := (.node gPool8p49_pool49Part0161
    gPool8p49_pool49Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0164 : BasePool := (.node gPool8p49_pool49Part0160
    gPool8p49_pool49Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0165 : BasePool := (.leaf ⟨((-3475, 200, 9380), (-8632,
    3851, -3280), (-3676, -9232, -1165)),
    1, 4, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0166 : BasePool := (.leaf ⟨((-8459, -4088, -3440), (4360,
    -9005, -20), (-3088, -1516, 9395)), 1, 4,
    8, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0167 : BasePool := (.node gPool8p49_pool49Part0165
    gPool8p49_pool49Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0168 : BasePool := (.leaf ⟨((7547, 6404, 1460), (-6196,
    6203, 4820), (2180, -4540, 8645)), 1, 4,
    9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0169 : BasePool := (.leaf ⟨((8555, 1760, 4880), (-928,
    9779,
    -1900), (-5104, 1172, 8525)), 1, 4, 9,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0170 : BasePool := (.node gPool8p49_pool49Part0168
    gPool8p49_pool49Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0171 : BasePool := (.node gPool8p49_pool49Part0167
    gPool8p49_pool49Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0172 : BasePool := (.node gPool8p49_pool49Part0164
    gPool8p49_pool49Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0173 : BasePool := (.leaf ⟨((-2885, 4180, 8620), (-7652,
    4411, -4700), (-5764,
    -7948, 1925)), 1, 4, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0174 : BasePool := (.leaf ⟨((-1459, 7412, 6560), (9460,
    2995, -1280), (-2912, 6016,
    -7445)), 1, 4, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0175 : BasePool := (.node gPool8p49_pool49Part0173
    gPool8p49_pool49Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0176 : BasePool := (.leaf ⟨((5237, -3616, -7720), (-6016,
    -7987, -340), (-6040,
    4820, -6355)), 1, 4, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0177 : BasePool := (.leaf ⟨((-5125, 6500, -5620), (-8588,
    -4091, 3100), (-284,
    6412, 7675)), 1, 4, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0178 : BasePool := (.node gPool8p49_pool49Part0176
    gPool8p49_pool49Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0179 : BasePool := (.node gPool8p49_pool49Part0175
    gPool8p49_pool49Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0180 : BasePool := (.leaf ⟨((595, -4760, -8780), (-2312,
    8491,
    -4760), (9716, 2312, -595)), 1, 4, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0181 : BasePool := (.leaf ⟨((1069, -392, 9940), (-9800,
    1675, 1120),
    (-1708, -9856, -205)), 1, 4, 19, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0182 : BasePool := (.node gPool8p49_pool49Part0180
    gPool8p49_pool49Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0183 : BasePool := (.leaf ⟨((-3781, -892, -9220), (-3700,
    9275,
    620), (8492, 3644, -3835)), 1, 4, 19, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0184 : BasePool := (.leaf ⟨((-1397, 6496, 7480), (8896,
    4147, -1940),
    (-4360, 6380, -6355)), 1, 4, 21, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0185 : BasePool := (.node gPool8p49_pool49Part0183
    gPool8p49_pool49Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0186 : BasePool := (.node gPool8p49_pool49Part0182
    gPool8p49_pool49Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0187 : BasePool := (.node gPool8p49_pool49Part0179
    gPool8p49_pool49Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0188 : BasePool := (.node gPool8p49_pool49Part0172
    gPool8p49_pool49Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0189 : BasePool := (.node gPool8p49_pool49Part0157
    gPool8p49_pool49Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0190 : BasePool := (.leaf ⟨((-1595,
    5452, 8236), (1060, 8389, -5348), (-9820, 20, -1915)), 1, 5, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0191 : BasePool := (.leaf ⟨((365, 9692,
    2456), (-3620, 2419, -9008), (-9320, -560, 3595)), 1, 5, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0192 : BasePool := (.node gPool8p49_pool49Part0190
    gPool8p49_pool49Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0193 : BasePool := (.leaf ⟨((-3475,
    -5788, -7384), (-4700, -5741, 6712), (-8120, 5800, -725)), 1, 5, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0194 : BasePool := (.leaf ⟨((-955, 7220,
    6860), (7580, 4997, -4204), (-6460, 4796, -5947)), 1, 5, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0195 : BasePool := (.node gPool8p49_pool49Part0193
    gPool8p49_pool49Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0196 : BasePool := (.node gPool8p49_pool49Part0192
    gPool8p49_pool49Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0197 : BasePool := (.leaf ⟨((-2675, 928, -9596), (-8000,
    -5771, 1672), (-5380, 8120, 2285)), 1, 5, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0198 : BasePool := (.leaf ⟨((-1595, 7540, -6380), (-580,
    -6523, -7564), (-9860, -836, 1477)), 1, 5, 12, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0199 : BasePool := (.node gPool8p49_pool49Part0197
    gPool8p49_pool49Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0200 : BasePool := (.leaf ⟨((4795, 5380, 6940), (-4820,
    -4997, 7204), (7340, -6796, 197)), 1, 5, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0201 : BasePool := (.leaf ⟨((6955, 4840, 5320), (-4360,
    8723, -2236), (-5720, -764, 8173)), 1, 5, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0202 : BasePool := (.node gPool8p49_pool49Part0200
    gPool8p49_pool49Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0203 : BasePool := (.node gPool8p49_pool49Part0199
    gPool8p49_pool49Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0204 : BasePool := (.node gPool8p49_pool49Part0196
    gPool8p49_pool49Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0205 : BasePool := (.leaf ⟨((-1285, 2012, 9716), (1420,
    -9659, 2188), (9820, 1660, 955)), 1, 5, 16,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0206 : BasePool := (.leaf ⟨((3245, 7400, 5900), (-4760,
    6667, -5744), (-8180, -944, 5683)), 1, 5, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0207 : BasePool := (.node gPool8p49_pool49Part0205
    gPool8p49_pool49Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0208 : BasePool := (.leaf ⟨((-1525, -9064, -3952), (9880,
    -1235, -980), (400, -4052, 9139)), 1, 5, 17,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0209 : BasePool := (.leaf ⟨((8555, -2320, 4640), (-4880,
    -563, 8716), (-1760, -9716, -1613)), 1, 5, 17,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0210 : BasePool := (.node gPool8p49_pool49Part0208
    gPool8p49_pool49Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0211 : BasePool := (.node gPool8p49_pool49Part0207
    gPool8p49_pool49Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0212 : BasePool := (.leaf ⟨((-5365, 1352, 8336), (-8120,
    -3539, -4652), (2320, -9260,
    2995)), 1, 5, 17, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0213 : BasePool := (.leaf ⟨((-3115, -7096, -6328),
    (-8680,
    -595, 4940), (-3880, 7028,
    -5971)), 1, 5, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0214 : BasePool := (.node gPool8p49_pool49Part0212
    gPool8p49_pool49Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0215 : BasePool := (.leaf ⟨((955, 2188, -9716), (-1660,
    9659, 2012), (9820, 1420,
    1285)), 1, 5, 20, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0216 : BasePool := (.leaf ⟨((-3205, -9244, -2092), (8620,
    -1925, -4700), (3940, -3308,
    8581)), 1, 5, 21, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0217 : BasePool := (.node gPool8p49_pool49Part0215
    gPool8p49_pool49Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0218 : BasePool := (.node gPool8p49_pool49Part0214
    gPool8p49_pool49Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0219 : BasePool := (.node gPool8p49_pool49Part0211
    gPool8p49_pool49Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0220 : BasePool := (.node gPool8p49_pool49Part0204
    gPool8p49_pool49Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0221 : BasePool := (.leaf ⟨((2125, 3028, -9296), (-6700,
    7379, 872), (7120, 6040, 3595)), 1, 5, 21, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0222 : BasePool := (.leaf ⟨((4165, 8092, 4156), (-2380,
    5381,
    -8092), (-8780, 2380, 4165)), 1, 5, 22, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0223 : BasePool := (.node gPool8p49_pool49Part0221
    gPool8p49_pool49Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0224 : BasePool := (.leaf ⟨((2605, 2104, -9428), (9320,
    -3115, 1880), (-2540, -9272, -2771)), 1, 5, 22, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0225 : BasePool := (.leaf ⟨((-2995, -6016, 7412), (-1280,
    -7445, -6560), (9460, -2912, 1459)), 1, 5, 22, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0226 : BasePool := (.node gPool8p49_pool49Part0224
    gPool8p49_pool49Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0227 : BasePool := (.node gPool8p49_pool49Part0223
    gPool8p49_pool49Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0228 : BasePool := (.leaf ⟨((-6005, -8000,
    -200), (4640, -3277, -8236), (6520, -5036, 5677)), 1, 5, 22, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0229 : BasePool := (.leaf ⟨((6835, 3436, 6448),
    (620, 8525, -5200), (-7280, 3952, 5611)), 1, 5, 23, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0230 : BasePool := (.node gPool8p49_pool49Part0228
    gPool8p49_pool49Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0231 : BasePool := (.leaf ⟨((4915, 8236, 2848),
    (-8620, 5075, 200), (-1280, -2552, 9589)), 1, 5, 24, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0232 : BasePool := (.leaf ⟨((7405, 232, 6724), (-4040,
    8149, 4168), (-5380, -5800, 6125)), 1, 6, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0233 : BasePool := (.node gPool8p49_pool49Part0231
    gPool8p49_pool49Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0234 : BasePool := (.node gPool8p49_pool49Part0230
    gPool8p49_pool49Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0235 : BasePool := (.node gPool8p49_pool49Part0227
    gPool8p49_pool49Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0236 : BasePool := (.leaf ⟨((8315,
    -2092, 5156), (-2780, 6469, 7108), (-4820, -7340, 4795)), 1, 6, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0237 : BasePool := (.leaf ⟨((-2995, 4820,
    8240), (6700, 7213, -1784), (-6800, 4984, -5387)), 1, 6, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0238 : BasePool := (.node gPool8p49_pool49Part0236
    gPool8p49_pool49Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0239 : BasePool := (.leaf ⟨((965, 2036,
    -9748), (-8380, -5125, -1900), (-5380, 8348, 1211)), 1, 6, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0240 : BasePool := (.leaf ⟨((-8645, -1460,
    -4820), (-2180, -7547, 6196), (-4540, 6404, 6203)), 1, 6, 11, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0241 : BasePool := (.node gPool8p49_pool49Part0239
    gPool8p49_pool49Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0242 : BasePool := (.node gPool8p49_pool49Part0238
    gPool8p49_pool49Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0243 : BasePool := (.leaf ⟨((365, 356, 9992), (-3620,
    9325,
    -200), (-9320, -3608, 469)), 1, 6, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0244 : BasePool := (.leaf ⟨((-6635,
    2416, -7088), (-5680, -7795, 2660), (-4880, 5788, 6541)), 1, 6, 19, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0245 : BasePool := (.node gPool8p49_pool49Part0243
    gPool8p49_pool49Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0246 : BasePool := (.leaf ⟨((2885, -5764, 7652), (-8620,
    1925, 4700), (-4180, -7948, -4411)), 1, 6, 21, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0247 : BasePool := (.leaf ⟨((5485, 7708, 3256), (7780,
    -6131, 1408), (3080, 1760, -9355)), 1, 6, 21, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0248 : BasePool := (.node gPool8p49_pool49Part0246
    gPool8p49_pool49Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0249 : BasePool := (.node gPool8p49_pool49Part0245
    gPool8p49_pool49Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0250 : BasePool := (.node gPool8p49_pool49Part0242
    gPool8p49_pool49Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0251 : BasePool := (.node gPool8p49_pool49Part0235
    gPool8p49_pool49Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0252 : BasePool := (.node gPool8p49_pool49Part0220
    gPool8p49_pool49Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0253 : BasePool := (.node gPool8p49_pool49Part0189
    gPool8p49_pool49Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0254 : BasePool := (.node gPool8p49_pool49Part0126
    gPool8p49_pool49Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0255 : BasePool := (.leaf ⟨((-5485, -2020, -8120),
    (-7132,
    -3949,
    5800), (-4376, 8968, 725)), 2, 4, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0256 : BasePool := (.leaf ⟨((-197, 6796, 7340), (7204,
    -4997, 4820),
    (6940, 5380, -4795)), 2, 4, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0257 : BasePool := (.node gPool8p49_pool49Part0255
    gPool8p49_pool49Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0258 : BasePool := (.leaf ⟨((5381, -5908, -6020), (8260,
    2245, 5180),
    (-1708, -7756, 6085)), 2, 4, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0259 : BasePool := (.leaf ⟨((4085, 5720, 7120), (-728,
    -7571, 6500), (9104,
    -3172, -2675)), 2, 4, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0260 : BasePool := (.node gPool8p49_pool49Part0258
    gPool8p49_pool49Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0261 : BasePool := (.node gPool8p49_pool49Part0257
    gPool8p49_pool49Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0262 : BasePool := (.leaf ⟨((-4435, -5320, -7220),
    (-8968,
    2699,
    3520), (76, 8032, -5965)), 2, 4, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0263 : BasePool := (.leaf ⟨((-1453, -1396, -9800),
    (-6196,
    7853, -200),
    (7720, 6040, -2005)), 2, 4, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0264 : BasePool := (.node gPool8p49_pool49Part0262
    gPool8p49_pool49Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0265 : BasePool := (.leaf ⟨((7237, 5884, 3620), (1684,
    -6587, 7340),
    (6700, -4700, -5755)), 2, 4, 14, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0266 : BasePool := (.leaf ⟨((-755, -1760, -9820), (2048,
    9611, -1880),
    (9764, -2152, -365)), 2, 4, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0267 : BasePool := (.node gPool8p49_pool49Part0265
    gPool8p49_pool49Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0268 : BasePool := (.node gPool8p49_pool49Part0264
    gPool8p49_pool49Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0269 : BasePool := (.node gPool8p49_pool49Part0261
    gPool8p49_pool49Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0270 : BasePool := (.leaf ⟨((4525, -8600, -2380),
    (-7832, -2549, -5680), (4276, 4432, -7885)), 2, 4, 18, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0271 : BasePool := (.leaf ⟨((5125, 1900, -8380),
    (8348, 1211, 5380), (2036, -9748, -965)), 2, 4, 23, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0272 : BasePool := (.node gPool8p49_pool49Part0270
    gPool8p49_pool49Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0273 : BasePool := (.leaf ⟨((493, -5624, -8260),
    (9976, 757, 80), (580, -8240, 5645)), 2, 4, 23, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0274 : BasePool := (.leaf ⟨((1267, -9056, -4060), (5056,
    -2933, 8120), (-8540, -3080, 4205)), 2, 4, 24, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0275 : BasePool := (.node gPool8p49_pool49Part0273
    gPool8p49_pool49Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0276 : BasePool := (.node gPool8p49_pool49Part0272
    gPool8p49_pool49Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0277 : BasePool := (.leaf ⟨((-4805, -6332,
    -6076), (6740, -7099, 2068), (-5620, -3100, 7675)), 2, 5, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0278 : BasePool := (.leaf ⟨((2165, 4256, -8792),
    (-4480, 8435, 2980), (8680, 3292, 3731)), 2, 5, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0279 : BasePool := (.node gPool8p49_pool49Part0277
    gPool8p49_pool49Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0280 : BasePool := (.leaf ⟨((-5075, 4756, -7192),
    (-8620, -2605, 4360), (200, 8408, 5419)), 2, 5, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0281 : BasePool := (.leaf ⟨((-2605, 1772, 9496), (6740,
    7379, 472), (-6920, 6520, -3115)), 2, 5, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0282 : BasePool := (.node gPool8p49_pool49Part0280
    gPool8p49_pool49Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0283 : BasePool := (.node gPool8p49_pool49Part0279
    gPool8p49_pool49Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0284 : BasePool := (.node gPool8p49_pool49Part0276
    gPool8p49_pool49Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0285 : BasePool := (.node gPool8p49_pool49Part0269
    gPool8p49_pool49Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0286 : BasePool := (.leaf ⟨((-9005, 1240, -4180), (-2600,
    -9227, 2864), (-3500, 3664, 8627)), 2, 5, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0287 : BasePool := (.leaf ⟨((-2765, 4672, -8404), (-8320,
    3221, 4528), (4820, 8240, 2995)), 2, 5, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0288 : BasePool := (.node gPool8p49_pool49Part0286
    gPool8p49_pool49Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0289 : BasePool := (.leaf ⟨((-3955, 1760, -9020), (-1760,
    9493, 2624), (9020, 2624, -3443)), 2, 5, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0290 : BasePool := (.leaf ⟨((-725, -4376, -8968), (-8120,
    5485, -2020), (5800, 7132, -3949)), 2, 5, 14, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0291 : BasePool := (.node gPool8p49_pool49Part0289
    gPool8p49_pool49Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0292 : BasePool := (.node gPool8p49_pool49Part0288
    gPool8p49_pool49Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0293 : BasePool := (.leaf ⟨((6355, -5972, 4904), (-1940,
    -7379, -6472), (7480, 3160, -5845)), 2, 5, 15,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0294 : BasePool := (.leaf ⟨((5075, 8468, 1624), (7700,
    -5299, 3568), (3880, -560, -9205)), 2, 5, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0295 : BasePool := (.node gPool8p49_pool49Part0293
    gPool8p49_pool49Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0296 : BasePool := (.leaf ⟨((4885, -6752, -5536), (-2080,
    5261, -8252), (8480, 5180, 1165)), 2, 5, 16,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0297 : BasePool := (.leaf ⟨((-8555, 2848, -4336), (4640,
    461, -8852), (-2320, -9580, -1715)), 2, 5, 16,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0298 : BasePool := (.node gPool8p49_pool49Part0296
    gPool8p49_pool49Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0299 : BasePool := (.node gPool8p49_pool49Part0295
    gPool8p49_pool49Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0300 : BasePool := (.node gPool8p49_pool49Part0292
    gPool8p49_pool49Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0301 : BasePool := (.leaf ⟨((4795, 2980, -8260), (-8780,
    1477, -4564), (-140, 9436,
    3323)), 2, 5, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0302 : BasePool := (.leaf ⟨((-3245, 7540, 5720), (-9100,
    -4147, 304), (2600, -5104, 8203)),
    2, 5, 19, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0303 : BasePool := (.node gPool8p49_pool49Part0301
    gPool8p49_pool49Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0304 : BasePool := (.leaf ⟨((7675, -2636, 5852), (3620,
    -5755, -7340), (5300, 7748,
    -3461)), 2, 5, 19, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0305 : BasePool := (.leaf ⟨((-1555, 8840, 4420), (8840,
    -757, 4624), (4420, 4624,
    -7693)), 2, 5, 20, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0306 : BasePool := (.node gPool8p49_pool49Part0304
    gPool8p49_pool49Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0307 : BasePool := (.node gPool8p49_pool49Part0303
    gPool8p49_pool49Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0308 : BasePool := (.leaf ⟨((8555, 4640, 2320), (1760,
    1613,
    -9716),
    (-4880, 8716, 563)), 2, 5, 20, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0309 : BasePool := (.leaf ⟨((-2285, 1672, 9596), (-8120,
    -5771, -928), (5380,
    -8000, 2675)), 2, 5, 22, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0310 : BasePool := (.node gPool8p49_pool49Part0308
    gPool8p49_pool49Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0311 : BasePool := (.leaf ⟨((3475, 3676, -8632), (-9380,
    1165, -3280),
    (-200, 9232, 3851)), 2, 5, 22, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0312 : BasePool := (.leaf ⟨((-7315, 4316, -5288), (2020,
    -6035, -7720),
    (-6520, -6712, 3541)), 2, 6, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0313 : BasePool := (.node gPool8p49_pool49Part0311
    gPool8p49_pool49Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0314 : BasePool := (.node gPool8p49_pool49Part0310
    gPool8p49_pool49Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0315 : BasePool := (.node gPool8p49_pool49Part0307
    gPool8p49_pool49Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0316 : BasePool := (.node gPool8p49_pool49Part0300
    gPool8p49_pool49Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0317 : BasePool := (.node gPool8p49_pool49Part0285
    gPool8p49_pool49Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0318 : BasePool := (.leaf ⟨((7405,
    6724, -232), (-5380, 6125, 5800), (4040, -4168, 8149)), 2, 6, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0319 : BasePool := (.leaf ⟨((8525, -1408,
    5044), (4000, -4469, -8008), (3380, 8840, -3245)), 2, 6, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0320 : BasePool := (.node gPool8p49_pool49Part0318
    gPool8p49_pool49Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0321 : BasePool := (.leaf ⟨((6355,
    -4904, 5972), (-7480, -5845, 3160), (1940, -6472, -7379)), 2, 6, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0322 : BasePool := (.leaf ⟨((-245,
    2608, 9656), (6640, -7181, 2108), (7480, 6460, -1555)), 2, 6, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0323 : BasePool := (.node gPool8p49_pool49Part0321
    gPool8p49_pool49Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0324 : BasePool := (.node gPool8p49_pool49Part0320
    gPool8p49_pool49Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0325 : BasePool := (.leaf ⟨((6125, -4168, 6724), (-5800,
    -8149, 232), (5380, -4040, -7405)), 2, 6, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0326 : BasePool := (.leaf ⟨((-5075, 3832, 7724), (-5800,
    -8149, 232), (6380, -4360, 6355)), 2, 6, 16, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0327 : BasePool := (.node gPool8p49_pool49Part0325
    gPool8p49_pool49Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0328 : BasePool := (.leaf ⟨((-9515, 1624, -2632), (-3080,
    -4205, 8540), (280, 8932, 4499)), 2, 6, 19, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0329 : BasePool := (.leaf ⟨((-725, -4808, 8744), (5800,
    6931, 4292), (-8120, 5380, 2285)), 2, 6, 19, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0330 : BasePool := (.node gPool8p49_pool49Part0328
    gPool8p49_pool49Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0331 : BasePool := (.node gPool8p49_pool49Part0327
    gPool8p49_pool49Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0332 : BasePool := (.node gPool8p49_pool49Part0324
    gPool8p49_pool49Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0333 : BasePool := (.leaf ⟨((1229, -1760, -9772), (7328,
    6805, -304), (6700, -7120, 2125)), 3, 3,
    1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0334 : BasePool := (.leaf ⟨((-6635, 4880, 5680), (-4304,
    3725, -8228), (-6128, -7900, -371)), 3, 3, 1,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0335 : BasePool := (.node gPool8p49_pool49Part0333
    gPool8p49_pool49Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0336 : BasePool := (.leaf ⟨((-6061, 5800, -5452), (-3352,
    -8075, -4864), (-7220, -1120, 6835)), 3,
    3, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0337 : BasePool := (.leaf ⟨((7795, 6080, 1540), (5536,
    -5515, -6248), (-2948, 5720, -7661)), 3, 3, 10,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0338 : BasePool := (.node gPool8p49_pool49Part0336
    gPool8p49_pool49Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0339 : BasePool := (.node gPool8p49_pool49Part0335
    gPool8p49_pool49Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0340 : BasePool := (.leaf ⟨((-1421, -2320, 9628), (-7472,
    6635, 496), (-6500, -7120,
    -2675)), 3, 3, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0341 : BasePool := (.leaf ⟨((-8581, -4700, -2092),
    (-3308,
    1925, 9244), (-3940, 8620,
    -3205)), 3, 3, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0342 : BasePool := (.node gPool8p49_pool49Part0340
    gPool8p49_pool49Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0343 : BasePool := (.leaf ⟨((-6469, -2780, -7108),
    (-2092,
    -8315, 5156), (-7340,
    4820, 4795)), 3, 3, 15, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0344 : BasePool := (.leaf ⟨((-2995, 2320, 9260), (8336,
    5365, 1352), (-4652, 8120,
    -3539)), 3, 3, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0345 : BasePool := (.node gPool8p49_pool49Part0343
    gPool8p49_pool49Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0346 : BasePool := (.node gPool8p49_pool49Part0342
    gPool8p49_pool49Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0347 : BasePool := (.node gPool8p49_pool49Part0339
    gPool8p49_pool49Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0348 : BasePool := (.node gPool8p49_pool49Part0332
    gPool8p49_pool49Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0349 : BasePool := (.leaf ⟨((245, -7880, -6160), (824,
    -6125, 7868), (-9968, -700, 499)), 3, 3, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0350 : BasePool := (.leaf ⟨((-1165, 580, 9920), (-4676,
    -8845,
    -32), (8768, -4640, 1301)), 3, 3, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0351 : BasePool := (.node gPool8p49_pool49Part0349
    gPool8p49_pool49Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0352 : BasePool := (.leaf ⟨((-2797, -440, 9596), (200,
    -9995,
    -400), (9604, 80, 2803)), 3, 3, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0353 : BasePool := (.leaf ⟨((7675, 6380, 700), (-6404,
    7685,
    172),
    (-428, -580, 9979)), 3, 3, 19, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0354 : BasePool := (.node gPool8p49_pool49Part0352
    gPool8p49_pool49Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0355 : BasePool := (.node gPool8p49_pool49Part0351
    gPool8p49_pool49Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0356 : BasePool := (.leaf ⟨((4211, -4880, 7652), (-8848,
    -4085, 2264), (2020, -7720, -6035)), 3, 3, 22, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0357 : BasePool := (.leaf ⟨((979, 6728, -7340), (7480,
    -5365,
    -3920), (-6572, -5104, -5555)), 3, 4, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0358 : BasePool := (.node gPool8p49_pool49Part0356
    gPool8p49_pool49Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0359 : BasePool := (.leaf ⟨((1019, -4292, -8980), (-4820,
    7685, -4220), (8708, 4756, -1285)), 3, 4, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0360 : BasePool := (.leaf ⟨((-1267, 5056, 8540), (-9056,
    2933,
    -3080), (-4060, -8120, 4205)), 3, 4, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0361 : BasePool := (.node gPool8p49_pool49Part0359
    gPool8p49_pool49Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0362 : BasePool := (.node gPool8p49_pool49Part0358
    gPool8p49_pool49Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0363 : BasePool := (.node gPool8p49_pool49Part0355
    gPool8p49_pool49Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0364 : BasePool := (.leaf ⟨((8627, 3664,
    3500), (-2864, 9227, -2600), (-4180, 1240, 9005)), 3, 4, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0365 : BasePool := (.leaf ⟨((1285, -8980,
    -4220), (8708, -1019, 4820), (-4756, -4292, 7685)), 3, 4, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0366 : BasePool := (.node gPool8p49_pool49Part0364
    gPool8p49_pool49Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0367 : BasePool := (.leaf ⟨((-5419,
    -8408, 200), (4360, -2605, 8620), (-7192, 4756, 5075)), 3, 4, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0368 : BasePool := (.leaf ⟨((1291, 8912,
    4360), (-9040, -755, 4220), (4088, -4484, 7955)), 3, 4, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0369 : BasePool := (.node gPool8p49_pool49Part0367
    gPool8p49_pool49Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0370 : BasePool := (.node gPool8p49_pool49Part0366
    gPool8p49_pool49Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0371 : BasePool := (.leaf ⟨((8557, 3224, 4060), (-4376,
    8693, 2320), (-2780, -3760, 8845)), 3, 4, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0372 : BasePool := (.leaf ⟨((-3835, -620, -9220), (7132,
    6149, -3380), (5876, -7868, -1915)), 3, 4, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0373 : BasePool := (.node gPool8p49_pool49Part0371
    gPool8p49_pool49Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0374 : BasePool := (.leaf ⟨((-3245, 4760, -8180), (3592,
    -7381, -5720), (-8756, -4792, 685)), 3, 4, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0375 : BasePool := (.leaf ⟨((4309, -6712, 6040), (-8680,
    -1235, 4820), (-2488, -7316, -6355)), 3, 4, 14,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0376 : BasePool := (.node gPool8p49_pool49Part0374
    gPool8p49_pool49Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0377 : BasePool := (.node gPool8p49_pool49Part0373
    gPool8p49_pool49Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0378 : BasePool := (.node gPool8p49_pool49Part0370
    gPool8p49_pool49Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0379 : BasePool := (.node gPool8p49_pool49Part0363
    gPool8p49_pool49Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0380 : BasePool := (.node gPool8p49_pool49Part0348
    gPool8p49_pool49Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0381 : BasePool := (.node gPool8p49_pool49Part0317
    gPool8p49_pool49Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0382 : BasePool := (.leaf ⟨((-3949, 7132, -5800), (2020,
    -5485, -8120), (-8968, -4376, 725)), 3, 4, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0383 : BasePool := (.leaf ⟨((-8819, -4708, 400), (-3940,
    7795,
    4880), (-2608, 4144, -8725)), 3, 4, 17, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0384 : BasePool := (.node gPool8p49_pool49Part0382
    gPool8p49_pool49Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0385 : BasePool := (.leaf ⟨((-5965, 3520, 7220), (-8032,
    -2699, -5320), (76, -8968, 4435)), 3, 4, 17, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0386 : BasePool := (.leaf ⟨((-2765, 4820, 8320), (-2132,
    -8749,
    4360), (9376, -568, 3445)), 3, 4, 19, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0387 : BasePool := (.node gPool8p49_pool49Part0385
    gPool8p49_pool49Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0388 : BasePool := (.node gPool8p49_pool49Part0384
    gPool8p49_pool49Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0389 : BasePool := (.leaf ⟨((4589, -3752, 8060),
    (-4360, 6955, 5720), (-7748, -6136, 1555)), 3, 4, 21, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0390 : BasePool := (.leaf ⟨((-2675, 8000, 5380), (928,
    5771, -8120), (-9596, -1672, -2285)), 3, 4, 21, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0391 : BasePool := (.node gPool8p49_pool49Part0389
    gPool8p49_pool49Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0392 : BasePool := (.leaf ⟨((2605, -1240, 9580),
    (9512, 2059, -2320), (-1684, 9712, 1715)), 3, 4, 23, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0393 : BasePool := (.leaf ⟨((-2549, 7832, 5680), (8600,
    4525, -2380), (-4432, 4276, -7885)), 3, 4, 24, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0394 : BasePool := (.node gPool8p49_pool49Part0392
    gPool8p49_pool49Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0395 : BasePool := (.node gPool8p49_pool49Part0391
    gPool8p49_pool49Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0396 : BasePool := (.node gPool8p49_pool49Part0388
    gPool8p49_pool49Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0397 : BasePool := (.leaf ⟨((1901,
    -668, 9800), (9820, 365, -1880), (-232, 9976, 725)), 3, 4, 24, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0398 : BasePool := (.leaf ⟨((-4085, 4880,
    7720), (8848, 4211, 2020), (-2264, 7652, -6035)), 3, 4, 24, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0399 : BasePool := (.node gPool8p49_pool49Part0397
    gPool8p49_pool49Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0400 : BasePool := (.leaf ⟨((3835,
    -7132, -5876), (-620, 6149, -7868), (9220, 3380, 1915)), 3, 5, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0401 : BasePool := (.leaf ⟨((-2605, 4756,
    8408), (8620, 5075, -200), (-4360, 7192, -5419)), 3, 5, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0402 : BasePool := (.node gPool8p49_pool49Part0400
    gPool8p49_pool49Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0403 : BasePool := (.node gPool8p49_pool49Part0399
    gPool8p49_pool49Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0404 : BasePool := (.leaf ⟨((1165,
    944, 9892), (3280, 9365, -1280), (-9380, 3392, 781)), 3, 5, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0405 : BasePool := (.leaf ⟨((-725, 9512,
    3016), (1400, 3091, -9412), (-9880, -260, -1555)), 3, 5, 7, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0406 : BasePool := (.node gPool8p49_pool49Part0404
    gPool8p49_pool49Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0407 : BasePool := (.leaf ⟨((-685, 4792,
    8756), (5720, 7381, -3592), (-8180, 4760, -3245)), 3, 5, 7, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0408 : BasePool := (.leaf ⟨((-8435, -3292,
    -4256), (2980, 3731, -8792), (4480, -8680, -2165)), 3, 5, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0409 : BasePool := (.node gPool8p49_pool49Part0407
    gPool8p49_pool49Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0410 : BasePool := (.node gPool8p49_pool49Part0406
    gPool8p49_pool49Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0411 : BasePool := (.node gPool8p49_pool49Part0403
    gPool8p49_pool49Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0412 : BasePool := (.node gPool8p49_pool49Part0396
    gPool8p49_pool49Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0413 : BasePool := (.leaf ⟨((9355, 440, 3520), (3080,
    -5933,
    -7444), (1760, 8044, -5683)), 3, 5, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0414 : BasePool := (.leaf ⟨((-1715, -3892, -9056), (8780,
    -4781, 392), (-4480, -7880, 4235)), 3, 5, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0415 : BasePool := (.node gPool8p49_pool49Part0413
    gPool8p49_pool49Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0416 : BasePool := (.leaf ⟨((595, 1460, 9880), (3980,
    9043,
    -1576), (-9160, 4024, -43)), 3, 5, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0417 : BasePool := (.leaf ⟨((8075, 2584, 5312), (1880,
    7405,
    -6460), (-5600, 6212, 5491)), 3, 5, 11, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0418 : BasePool := (.node gPool8p49_pool49Part0416
    gPool8p49_pool49Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0419 : BasePool := (.node gPool8p49_pool49Part0415
    gPool8p49_pool49Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0420 : BasePool := (.leaf ⟨((245, 6160, 7880), (2000,
    7693,
    -6076), (-9800, 1724, -1043)), 3, 5,
    12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0421 : BasePool := (.leaf ⟨((5965, -2176, 7732), (3520,
    9365, -80), (-7220, 2768, 6349)), 3, 5, 13,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0422 : BasePool := (.node gPool8p49_pool49Part0420
    gPool8p49_pool49Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0423 : BasePool := (.leaf ⟨((8845, 3248, 3364), (2960,
    -9461, 1352), (3620, -200, -9325)), 3, 5, 15,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0424 : BasePool := (.leaf ⟨((-2285, -1672, -9596), (8120,
    -5771, -928), (-5380, -8000, 2675)), 3, 5, 19,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0425 : BasePool := (.node gPool8p49_pool49Part0423
    gPool8p49_pool49Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0426 : BasePool := (.node gPool8p49_pool49Part0422
    gPool8p49_pool49Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0427 : BasePool := (.node gPool8p49_pool49Part0419
    gPool8p49_pool49Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0428 : BasePool := (.leaf ⟨((3245, -5900, 7400), (8180,
    5683, 944), (-4760, 5744,
    6667)), 3, 5, 21, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0429 : BasePool := (.leaf ⟨((-7795, -4880, -3940), (5680,
    -2827, -7736), (2660, -8264,
    4973)), 3, 5, 22, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0430 : BasePool := (.node gPool8p49_pool49Part0428
    gPool8p49_pool49Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0431 : BasePool := (.leaf ⟨((7445, 6016, 2912), (1280,
    2995,
    -9460), (-6560, 7412,
    1459)), 3, 6, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0432 : BasePool := (.leaf ⟨((-9205, -2768, -2776),
    (-3440,
    9101, 2332), (1880, 3100,
    -9325)), 3, 6, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0433 : BasePool := (.node gPool8p49_pool49Part0431
    gPool8p49_pool49Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0434 : BasePool := (.node gPool8p49_pool49Part0430
    gPool8p49_pool49Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0435 : BasePool := (.leaf ⟨((1715, 1684, -9712), (9580,
    -2605, 1240),
    (-2320, -9512, -2059)), 3, 6, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0436 : BasePool := (.leaf ⟨((2005, -7960, -5720), (9800,
    1747, 1004), (200,
    -5804, 8147)), 3, 6, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0437 : BasePool := (.node gPool8p49_pool49Part0435
    gPool8p49_pool49Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0438 : BasePool := (.leaf ⟨((4085, -2264, -8848), (-7720,
    -6035, -2020),
    (-4880, 7652, -4211)), 3, 6, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0439 : BasePool := (.leaf ⟨((1525, 6248, -7664), (-8600,
    -2989, -4148),
    (-4880, 7220, 4915)), 3, 6, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0440 : BasePool := (.node gPool8p49_pool49Part0438
    gPool8p49_pool49Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0441 : BasePool := (.node gPool8p49_pool49Part0437
    gPool8p49_pool49Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0442 : BasePool := (.node gPool8p49_pool49Part0434
    gPool8p49_pool49Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0443 : BasePool := (.node gPool8p49_pool49Part0427
    gPool8p49_pool49Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0444 : BasePool := (.node gPool8p49_pool49Part0412
    gPool8p49_pool49Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0445 : BasePool := (.leaf ⟨((1235,
    -5144, 8492), (8680, -3595, -3440), (4820, 7792, 4019)), 3, 6, 14, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0446 : BasePool := (.leaf ⟨((7795, -1540,
    -6080), (-6140, -3853, -6896), (-1280, 9104, -3947)), 3, 6, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0447 : BasePool := (.node gPool8p49_pool49Part0445
    gPool8p49_pool49Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0448 : BasePool := (.leaf ⟨((-755,
    -1060, -9920), (4700, -8813, 584), (-8800, -4616, 1163)), 3, 6, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0449 : BasePool := (.leaf ⟨((-3245,
    2600, 9100), (5720, 8203, -304), (-7540, 5104, -4147)), 3, 6, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0450 : BasePool := (.node gPool8p49_pool49Part0448
    gPool8p49_pool49Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0451 : BasePool := (.node gPool8p49_pool49Part0447
    gPool8p49_pool49Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0452 : BasePool := (.leaf ⟨((-3245, 5900, -7400), (-6860,
    3923, 6136), (6520, 7064, 2773)), 3, 6, 21, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0453 : BasePool := (.leaf ⟨((8075, 5608, 1856), (-5800,
    6931, 4292), (1120, -4540, 8845)), 3, 6, 22, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0454 : BasePool := (.node gPool8p49_pool49Part0452
    gPool8p49_pool49Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0455 : BasePool := (.leaf ⟨((3115, -472, 9496), (-6520,
    -7379, 1772), (6920, -6740, -2605)), 3, 6, 23, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0456 : BasePool := (.leaf ⟨((-1165, -5180, -8480),
    (-3004,
    -7955, 5272), (-9472, 3160, -629)), 4, 3, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0457 : BasePool := (.node gPool8p49_pool49Part0455
    gPool8p49_pool49Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0458 : BasePool := (.node gPool8p49_pool49Part0454
    gPool8p49_pool49Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0459 : BasePool := (.node gPool8p49_pool49Part0451
    gPool8p49_pool49Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0460 : BasePool := (.leaf ⟨((-187, 1540, -9884), (2380,
    -9595, -1540), (-9716, -2380, -187)), 4, 3,
    1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0461 : BasePool := (.leaf ⟨((5435, -3620, -7580), (6356,
    7675, 892), (5492, -5300, 6469)), 4, 3, 5, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0462 : BasePool := (.node gPool8p49_pool49Part0460
    gPool8p49_pool49Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0463 : BasePool := (.leaf ⟨((-8555, 1520, -4960), (5104,
    755, -8572), (-928, -9860, -1421)), 4, 3, 5, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0464 : BasePool := (.leaf ⟨((6085, 5180, 6020), (-7756,
    2245, 5908), (1708, -8260, 5381)), 4, 3, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0465 : BasePool := (.node gPool8p49_pool49Part0463
    gPool8p49_pool49Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0466 : BasePool := (.node gPool8p49_pool49Part0462
    gPool8p49_pool49Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0467 : BasePool := (.leaf ⟨((-3083, -3760, 8744), (6160,
    -7795, -1180), (7256, 5020, 4717)), 4, 3, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0468 : BasePool := (.leaf ⟨((-3853, 5380, 7504), (-9220,
    -1805, -3440), (-496, -8240, 5653)), 4, 3, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0469 : BasePool := (.node gPool8p49_pool49Part0467
    gPool8p49_pool49Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0470 : BasePool := (.leaf ⟨((-493, -6020, -7976), (-580,
    -7955, 6040), (-9976, 760, 43)), 4, 3, 11, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0471 : BasePool := (.leaf ⟨((-7867, -5900, -1844),
    (-5380,
    8005, -2660), (3044, -1100, -9467)), 4, 3, 12,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0472 : BasePool := (.node gPool8p49_pool49Part0470
    gPool8p49_pool49Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0473 : BasePool := (.node gPool8p49_pool49Part0469
    gPool8p49_pool49Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0474 : BasePool := (.node gPool8p49_pool49Part0466
    gPool8p49_pool49Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0475 : BasePool := (.node gPool8p49_pool49Part0459
    gPool8p49_pool49Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0476 : BasePool := (.leaf ⟨((5485, 3080, -7780), (-3256,
    9355, 1408), (7708,
    1760, 6131)), 4, 3, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0477 : BasePool := (.leaf ⟨((-1805, -5380, 8240), (-5884,
    -6125, -5288), (7888,
    -5800, -2059)), 4, 3, 13, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0478 : BasePool := (.node gPool8p49_pool49Part0476
    gPool8p49_pool49Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0479 : BasePool := (.leaf ⟨((3205, -2020, 9260), (7916,
    -4805, -3788),
    (5212, 8540, 59)), 4, 3, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0480 : BasePool := (.leaf ⟨((3091, 260, 9512), (-9412,
    1555,
    3016), (-1400,
    -9880, 725)), 4, 3, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0481 : BasePool := (.node gPool8p49_pool49Part0479
    gPool8p49_pool49Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0482 : BasePool := (.node gPool8p49_pool49Part0478
    gPool8p49_pool49Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0483 : BasePool := (.leaf ⟨((-7469, 1400, -6508), (5992,
    5675,
    -5656), (2900, -8120, -5075)), 4, 3, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0484 : BasePool := (.leaf ⟨((4819, 2540, -8392), (-3308,
    9395, 944),
    (8120, 2320, 5365)), 4, 3, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0485 : BasePool := (.node gPool8p49_pool49Part0483
    gPool8p49_pool49Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0486 : BasePool := (.leaf ⟨((5741, -4700, 6712), (-5788,
    3475, 7384),
    (-5800, -8120, -725)), 4, 3, 20, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0487 : BasePool := (.leaf ⟨((5515, 5720, 6080), (-7064,
    -685, 7052), (4448,
    -8180, 3661)), 4, 3, 20, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0488 : BasePool := (.node gPool8p49_pool49Part0486
    gPool8p49_pool49Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0489 : BasePool := (.node gPool8p49_pool49Part0485
    gPool8p49_pool49Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0490 : BasePool := (.node gPool8p49_pool49Part0482
    gPool8p49_pool49Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0491 : BasePool := (.leaf ⟨((6283, 4040, 6656), (-6520,
    7405, 1660), (-4256, -5380, 7283)), 4, 3, 22, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0492 : BasePool := (.leaf ⟨((-205, 1120, 9940), (-9856,
    1675,
    -392), (-1708, -9800, 1069)), 4, 3, 23, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0493 : BasePool := (.node gPool8p49_pool49Part0491
    gPool8p49_pool49Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0494 : BasePool := (.leaf ⟨((245, -4664, 8848), (8120,
    -5075, -2900), (5840, 7252, 3661)), 4, 5, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0495 : BasePool := (.leaf ⟨((-2675, -928, 9596), (8000,
    -5771,
    1672), (5380, 8120, 2285)), 4, 5, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0496 : BasePool := (.node gPool8p49_pool49Part0494
    gPool8p49_pool49Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0497 : BasePool := (.node gPool8p49_pool49Part0493
    gPool8p49_pool49Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0498 : BasePool := (.leaf ⟨((6355, 1940, -7480), (6380,
    4147, 6496), (4360, -8896, 1397)), 4, 5, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0499 : BasePool := (.leaf ⟨((-955, -5468, -8324), (6860,
    5701,
    -4532), (7220, -6140, 3205)), 4, 5, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0500 : BasePool := (.node gPool8p49_pool49Part0498
    gPool8p49_pool49Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0501 : BasePool := (.leaf ⟨((9605, 1396, 2428), (-2020,
    -2555, 9460), (1940, -9572, -2171)), 4, 5, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0502 : BasePool := (.leaf ⟨((-4205, 3080, 8540), (8120,
    -2933,
    5056), (4060, 9056, -1267)), 4, 5, 9, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0503 : BasePool := (.node gPool8p49_pool49Part0501
    gPool8p49_pool49Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0504 : BasePool := (.node gPool8p49_pool49Part0500
    gPool8p49_pool49Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0505 : BasePool := (.node gPool8p49_pool49Part0497
    gPool8p49_pool49Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0506 : BasePool := (.node gPool8p49_pool49Part0490
    gPool8p49_pool49Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0507 : BasePool := (.node gPool8p49_pool49Part0475
    gPool8p49_pool49Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0508 : BasePool := (.node gPool8p49_pool49Part0444
    gPool8p49_pool49Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0509 : BasePool := (.node gPool8p49_pool49Part0381
    gPool8p49_pool49Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p49_pool49Part0510 : BasePool := (.node gPool8p49_pool49Part0254
    gPool8p49_pool49Part0509)

/-- Generated certificate root. -/
noncomputable def pool49 : BasePool := gPool8p49_pool49Part0510

theorem pool49_ok : poolValid 23 29 dirs23 dirs29 pool49 = true := by
  decide +kernel

end Sun273568.Quad.Geo8
