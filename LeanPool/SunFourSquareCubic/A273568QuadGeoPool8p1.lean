/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable8

/-! # Quad Geo Pool8p1 -/

@[expose] public section

namespace Sun273568.Quad.Geo8
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool1` for the quad geo pool8p1 case. -/
noncomputable abbrev gPool8p1_pool1_part_0000 : BasePool := (.leaf ⟨((9365, -80, -3520), (80, -9995,
    440), (-3520, -440, -9355)), 3, 0, 24, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0001 : BasePool := (.leaf ⟨((7641, 5790, -2862), (2010,
    -6345,
    -7470), (-6138, 5130, -6009)), 0, 2, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0002 : BasePool := (.node gPool8p1_pool1_part_0000
    gPool8p1_pool1_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0003 : BasePool := (.leaf ⟨((-3609, 1770, -9162), (-9330,
    -855, 3510), (-162, 9810, 1959)), 0, 2, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0004 : BasePool := (.leaf ⟨((-8841, -450, 4662), (-2790,
    8505,
    -4470), (-3762, -5250, -7641)), 0, 2, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0005 : BasePool := (.node gPool8p1_pool1_part_0003
    gPool8p1_pool1_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0006 : BasePool := (.node gPool8p1_pool1_part_0002
    gPool8p1_pool1_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0007 : BasePool := (.leaf ⟨((9801, 930, -1782),
    (-2010, 4455, -8730), (-18, 8910, 4551)), 0, 2, 15, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0008 : BasePool := (.leaf ⟨((-8841, 450, 4662), (2790,
    8505, 4470), (-3762, 5250, -7641)), 0, 2, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0009 : BasePool := (.node gPool8p1_pool1_part_0007
    gPool8p1_pool1_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0010 : BasePool := (.leaf ⟨((5415, 3870, 7470), (-342,
    -8775, 4794), (8406, -2850, -4617)), 0, 2, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0011 : BasePool := (.leaf ⟨((-2871, -8250, -4878), (9570,
    -2745, -990), (-522, -4950, 8679)), 0, 2, 16, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0012 : BasePool := (.node gPool8p1_pool1_part_0010
    gPool8p1_pool1_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0013 : BasePool := (.node gPool8p1_pool1_part_0009
    gPool8p1_pool1_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0014 : BasePool := (.node gPool8p1_pool1_part_0006
    gPool8p1_pool1_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0015 : BasePool := (.leaf ⟨((-7641,
    -4470, 4662), (-5250, 8505, -450), (-3762, -2790, -8841)), 0, 2, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0016 : BasePool := (.leaf ⟨((-3465,
    -9270, -1470), (-9342, 3255, 1494), (-906, 1890, -9783)), 0, 2, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0017 : BasePool := (.node gPool8p1_pool1_part_0015
    gPool8p1_pool1_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0018 : BasePool := (.leaf ⟨((-873, -9870, 1386), (-9786,
    585,
    -1998), (1890, -1530, -9705)), 0, 2, 17, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0019 : BasePool := (.leaf ⟨((2295, 9330, -2790), (-2202,
    -2295, -9486), (-9486, 2790, 1527)), 0, 2, 17, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0020 : BasePool := (.node gPool8p1_pool1_part_0018
    gPool8p1_pool1_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0021 : BasePool := (.node gPool8p1_pool1_part_0017
    gPool8p1_pool1_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0022 : BasePool := (.leaf ⟨((3417, 8910, 3006), (-9306,
    2745,
    2442), (1350, -3630, 9225)), 0, 2, 20, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0023 : BasePool := (.leaf ⟨((-8793, 4050, 2526), (1674,
    7575,
    -6318), (-4470, -5130, -7335)), 0, 2, 24, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0024 : BasePool := (.node gPool8p1_pool1_part_0022
    gPool8p1_pool1_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0025 : BasePool := (.leaf ⟨((6009, 7470, 2862), (5130,
    -6345,
    5790), (6138, -2010, -7641)), 0, 2, 24, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0026 : BasePool := (.leaf ⟨((8679, 990, 4878), (4950,
    -2745,
    -8250), (522, 9570, -2871)), 0, 3, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0027 : BasePool := (.node gPool8p1_pool1_part_0025
    gPool8p1_pool1_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0028 : BasePool := (.node gPool8p1_pool1_part_0024
    gPool8p1_pool1_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0029 : BasePool := (.node gPool8p1_pool1_part_0021
    gPool8p1_pool1_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0030 : BasePool := (.node gPool8p1_pool1_part_0014
    gPool8p1_pool1_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0031 : BasePool := (.leaf ⟨((6327, 6390, -4386), (4014,
    -7545,
    -5202), (-6630, 1530,
    -7335)), 0, 3, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0032 : BasePool := (.leaf ⟨((-5337, 1470, -8334), (-5334,
    7065, 4662), (6570, 6930,
    -2985)), 0, 3, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0033 : BasePool := (.node gPool8p1_pool1_part_0031
    gPool8p1_pool1_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0034 : BasePool := (.leaf ⟨((-9351, 3510, -582), (-2610,
    -5655, 7830), (2418,
    7470, 6201)), 0, 3, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0035 : BasePool := (.leaf ⟨((-2871, -7290, -6222), (-2610,
    -5655, 7830), (-9222,
    3870, -279)), 0, 3, 6, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0036 : BasePool := (.node gPool8p1_pool1_part_0034
    gPool8p1_pool1_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0037 : BasePool := (.node gPool8p1_pool1_part_0033
    gPool8p1_pool1_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0038 : BasePool := (.leaf ⟨((-1305, -9570, -2610), (-7062,
    2745,
    -6534), (6966, 990, -7113)), 0, 3, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0039 : BasePool := (.leaf ⟨((6087, 6030, -5166), (7434,
    -6615,
    1038),
    (-2790, -4470, -8505)), 0, 3, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0040 : BasePool := (.node gPool8p1_pool1_part_0038
    gPool8p1_pool1_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0041 : BasePool := (.leaf ⟨((-4887, 5790, -6534), (-7734,
    -6345,
    162), (-4050, 5130, 7575)), 0, 3, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0042 : BasePool := (.leaf ⟨((-873, -1890, -9786), (-1386,
    -9705, 1998),
    (-9870, 1530, 585)), 0, 3, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0043 : BasePool := (.node gPool8p1_pool1_part_0041
    gPool8p1_pool1_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0044 : BasePool := (.node gPool8p1_pool1_part_0040
    gPool8p1_pool1_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0045 : BasePool := (.node gPool8p1_pool1_part_0037
    gPool8p1_pool1_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0046 : BasePool := (.leaf ⟨((7335, 6570, 1770),
    (-1422, -1065, 9846), (6654, -7470, 153)), 0, 3, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0047 : BasePool := (.leaf ⟨((-3177, -8730, -3714),
    (9486, -2985, -1098), (-150, -3870, 9225)), 0, 3, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0048 : BasePool := (.node gPool8p1_pool1_part_0046
    gPool8p1_pool1_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0049 : BasePool := (.leaf ⟨((8679, -990,
    4878), (-4950, -2745, 8250), (522, -9570, -2871)), 0, 3, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0050 : BasePool := (.leaf ⟨((-7335, -6630,
    1530), (-6222, 5625, -5454), (2754, -4950, -8247)), 0, 3, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0051 : BasePool := (.node gPool8p1_pool1_part_0049
    gPool8p1_pool1_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0052 : BasePool := (.node gPool8p1_pool1_part_0048
    gPool8p1_pool1_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0053 : BasePool := (.leaf ⟨((-8169, 4770, -3258), (-630,
    -6345, -7710), (-5742, -6090, 5481)), 0, 3, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0054 : BasePool := (.leaf ⟨((231, 6570, 7542), (-8190,
    4455,
    -3630), (-5742, -6090, 5481)), 0, 3, 18, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0055 : BasePool := (.node gPool8p1_pool1_part_0053
    gPool8p1_pool1_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0056 : BasePool := (.leaf ⟨((9639, 1890, -1902), (1530,
    -9705,
    -1890), (-2202, 1530, -9639)), 0, 3, 19, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0057 : BasePool := (.leaf ⟨((4599, 8370, -2982), (-8550,
    3255,
    -4050), (-2418, 4410, 8649)), 0, 3, 19, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0058 : BasePool := (.node gPool8p1_pool1_part_0056
    gPool8p1_pool1_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0059 : BasePool := (.node gPool8p1_pool1_part_0055
    gPool8p1_pool1_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0060 : BasePool := (.node gPool8p1_pool1_part_0052
    gPool8p1_pool1_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0061 : BasePool := (.node gPool8p1_pool1_part_0045
    gPool8p1_pool1_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0062 : BasePool := (.node gPool8p1_pool1_part_0030
    gPool8p1_pool1_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0063 : BasePool := (.leaf ⟨((6777, 2850, -6786), (-1014,
    -8775, -4698),
    (-7290, 3870, -5655)), 0, 3, 20, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0064 : BasePool := (.leaf ⟨((2745, 9570, 990), (-7062,
    1305,
    6966), (6534,
    -2610, 7113)), 0, 3, 20, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0065 : BasePool := (.node gPool8p1_pool1_part_0063
    gPool8p1_pool1_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0066 : BasePool := (.leaf ⟨((-5625, -630, -8250), (18,
    9975,
    -774), (8274,
    -450, -5607)), 0, 3, 20, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0067 : BasePool := (.leaf ⟨((7545, 3870, -5310), (3258,
    -9225,
    -2094), (-5706, -150,
    -8217)), 0, 3, 20, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0068 : BasePool := (.node gPool8p1_pool1_part_0066
    gPool8p1_pool1_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0069 : BasePool := (.node gPool8p1_pool1_part_0065
    gPool8p1_pool1_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0070 : BasePool := (.leaf ⟨((1287, 8550, 5034), (-9234,
    -825,
    3762),
    (3630, -5130, 7785)), 0, 3, 20, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0071 : BasePool := (.leaf ⟨((7785, 3630, -5130), (2202,
    -9225,
    -3186),
    (-5886, 1350, -7977)), 0, 3, 23, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0072 : BasePool := (.node gPool8p1_pool1_part_0070
    gPool8p1_pool1_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0073 : BasePool := (.leaf ⟨((8439, -1350, -5202), (-2610,
    -9495,
    -1770), (-4698, 2850, -8361)), 0, 3, 23, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0074 : BasePool := (.leaf ⟨((-4089, -4698, -7830), (-8802,
    4311,
    2010), (2430, 7710, -5895)), 0, 4, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0075 : BasePool := (.node gPool8p1_pool1_part_0073
    gPool8p1_pool1_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0076 : BasePool := (.node gPool8p1_pool1_part_0072
    gPool8p1_pool1_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0077 : BasePool := (.node gPool8p1_pool1_part_0069
    gPool8p1_pool1_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0078 : BasePool := (.leaf ⟨((6615, 3630,
    6570), (7194, -567, -6930), (-2142, 9306, -2985)), 0, 4, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0079 : BasePool := (.leaf ⟨((9639, -2202, 1530),
    (-1902, -9639, -1890), (1890, 1530, -9705)), 0, 4, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0080 : BasePool := (.node gPool8p1_pool1_part_0078
    gPool8p1_pool1_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0081 : BasePool := (.leaf ⟨((-8631, -4842,
    1470), (5058, -8169, 2790), (-150, 3150, 9495)), 0, 4, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0082 : BasePool := (.leaf ⟨((-8775, 3150, 3630),
    (-4806, -5817, -6570), (42, -7506, 6615)), 0, 4, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0083 : BasePool := (.node gPool8p1_pool1_part_0081
    gPool8p1_pool1_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0084 : BasePool := (.node gPool8p1_pool1_part_0080
    gPool8p1_pool1_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0085 : BasePool := (.leaf ⟨((-7335,
    1530, -6630), (2754, -8247, -4950), (-6222, -5454, 5625)), 0, 4, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0086 : BasePool := (.leaf ⟨((6615,
    -4470, 6030), (6846, 297, -7290), (3078, 8946, 3255)), 0, 4, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0087 : BasePool := (.node gPool8p1_pool1_part_0085
    gPool8p1_pool1_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0088 : BasePool := (.leaf ⟨((8247,
    2754, -4950), (1530, 7335, 6630), (5454, -6222, 5625)), 0, 4, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0089 : BasePool := (.leaf ⟨((7623, -2214,
    6090), (-5310, 3255, 7830), (-3714, -9198, 1305)), 0, 4, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0090 : BasePool := (.node gPool8p1_pool1_part_0088
    gPool8p1_pool1_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0091 : BasePool := (.node gPool8p1_pool1_part_0087
    gPool8p1_pool1_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0092 : BasePool := (.node gPool8p1_pool1_part_0084
    gPool8p1_pool1_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0093 : BasePool := (.node gPool8p1_pool1_part_0077
    gPool8p1_pool1_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0094 : BasePool := (.leaf ⟨((9495, 2790, -1470), (-1026,
    7143,
    6930), (2982, -6426, 7065)), 0, 4, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0095 : BasePool := (.leaf ⟨((3177, 8814, 3510), (6630, 585,
    -7470), (-6786, 4698, -5655)), 0, 4, 21, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0096 : BasePool := (.node gPool8p1_pool1_part_0094
    gPool8p1_pool1_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0097 : BasePool := (.leaf ⟨((-2439, 1602, -9570), (4698,
    -8439, -2610), (-8490, -5130, 1305)), 0, 4, 23, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0098 : BasePool := (.leaf ⟨((3303, -5454, 7710), (-6390,
    -7305, -2430), (6954, -4122, -5895)), 0, 4, 23, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0099 : BasePool := (.node gPool8p1_pool1_part_0097
    gPool8p1_pool1_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0100 : BasePool := (.node gPool8p1_pool1_part_0096
    gPool8p1_pool1_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0101 : BasePool := (.leaf ⟨((8505, 5250, -450), (4470,
    -7641,
    -4662), (-2790, 3762, -8841)), 0, 6,
    1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0102 : BasePool := (.leaf ⟨((-7305, 1890, -6570), (6570,
    4599,
    -5982), (1890, -8682, -4599)), 0, 6, 2,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0103 : BasePool := (.node gPool8p1_pool1_part_0101
    gPool8p1_pool1_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0104 : BasePool := (.leaf ⟨((-7545, -5058, 4194), (-6570,
    5895, -4710), (-90, -6306, -7767)), 0, 6,
    4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0105 : BasePool := (.leaf ⟨((-1305, -7302, -6714), (9570,
    855,
    -2790), (2610, -6786, 6873)), 0, 6, 5,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0106 : BasePool := (.node gPool8p1_pool1_part_0104
    gPool8p1_pool1_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0107 : BasePool := (.node gPool8p1_pool1_part_0103
    gPool8p1_pool1_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0108 : BasePool := (.node gPool8p1_pool1_part_0100
    gPool8p1_pool1_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0109 : BasePool := (.leaf ⟨((1305, 3714, 9198), (-6090,
    7623,
    -2214), (-7830, -5310,
    3255)), 0, 6, 5, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0110 : BasePool := (.leaf ⟨((5625, 6978, 4446), (-6630,
    585,
    7470), (4950, -7146, 4953)),
    0, 6, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0111 : BasePool := (.node gPool8p1_pool1_part_0109
    gPool8p1_pool1_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0112 : BasePool := (.leaf ⟨((-6615, -6846, 3078), (-4470,
    297,
    -8946), (6030, -7290,
    -3255)), 0, 6, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0113 : BasePool := (.leaf ⟨((-7335, 498, 6786), (-1770,
    9495,
    -2610), (-6570, -3114,
    -6873)), 0, 6, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0114 : BasePool := (.node gPool8p1_pool1_part_0112
    gPool8p1_pool1_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0115 : BasePool := (.node gPool8p1_pool1_part_0111
    gPool8p1_pool1_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0116 : BasePool := (.leaf ⟨((2295, 3930, 8910), (-5790,
    7911,
    -1998),
    (-7830, -4698, 4089)), 0, 6, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0117 : BasePool := (.leaf ⟨((-7545, -6030, -2610), (90,
    3879,
    -9222),
    (6570, -6978, -2871)), 0, 6, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0118 : BasePool := (.node gPool8p1_pool1_part_0116
    gPool8p1_pool1_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0119 : BasePool := (.leaf ⟨((3255, 4050, 8550), (-9270,
    -441,
    3738),
    (1890, -9138, 3609)), 0, 6, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0120 : BasePool := (.leaf ⟨((6345, 7578, -1554), (4770,
    -5415,
    -6930),
    (-6090, 3654, -7047)), 0, 6, 13, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0121 : BasePool := (.node gPool8p1_pool1_part_0119
    gPool8p1_pool1_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0122 : BasePool := (.node gPool8p1_pool1_part_0118
    gPool8p1_pool1_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0123 : BasePool := (.node gPool8p1_pool1_part_0115
    gPool8p1_pool1_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0124 : BasePool := (.node gPool8p1_pool1_part_0108
    gPool8p1_pool1_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0125 : BasePool := (.node gPool8p1_pool1_part_0093
    gPool8p1_pool1_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0126 : BasePool := (.node gPool8p1_pool1_part_0062
    gPool8p1_pool1_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0127 : BasePool := (.leaf ⟨((-1305, -6090, -7830), (1470,
    -7929, 5922), (-9810, -378, 1929)), 0, 6, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0128 : BasePool := (.leaf ⟨((-2295, -5790, -7830), (3930,
    -7911, 4698), (-8910, -1998, 4089)), 0, 6, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0129 : BasePool := (.node gPool8p1_pool1_part_0127
    gPool8p1_pool1_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0130 : BasePool := (.leaf ⟨((-9495, -2010, 2430), (-2850,
    2169, -9342), (1350, -9558, -2631)), 0, 6, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0131 : BasePool := (.leaf ⟨((6615, 2142, 7194), (6570,
    2985,
    -6930), (-3630, 9306, 567)), 0, 6, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0132 : BasePool := (.node gPool8p1_pool1_part_0130
    gPool8p1_pool1_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0133 : BasePool := (.node gPool8p1_pool1_part_0129
    gPool8p1_pool1_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0134 : BasePool := (.leaf ⟨((-5145, 3510, -7830), (-1890,
    -9369, -2958), (-8370, -42, 5481)), 0, 6, 19,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0135 : BasePool := (.leaf ⟨((9495, 2982, -1026), (-1470,
    7065,
    6930), (2790, -6426, 7143)), 0, 6, 19, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0136 : BasePool := (.node gPool8p1_pool1_part_0134
    gPool8p1_pool1_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0137 : BasePool := (.leaf ⟨((2745, 8250, 4950), (-9570,
    2871,
    522), (-990, -4878, 8679)), 0, 6, 19, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0138 : BasePool := (.leaf ⟨((-6615, -7434, -1038), (-6030,
    6087, -5166), (4470, -2790, -8505)), 0, 6, 19, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0139 : BasePool := (.node gPool8p1_pool1_part_0137
    gPool8p1_pool1_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0140 : BasePool := (.node gPool8p1_pool1_part_0136
    gPool8p1_pool1_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0141 : BasePool := (.node gPool8p1_pool1_part_0133
    gPool8p1_pool1_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0142 : BasePool := (.leaf ⟨((-4455, 3630, -8190), (6090,
    -5481, -5742), (-6570, -7542,
    231)), 0, 6, 20, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0143 : BasePool := (.leaf ⟨((6345, 7710, -630), (6090,
    -5481,
    -5742), (-4770, 3258,
    -8169)), 0, 6, 20, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0144 : BasePool := (.node gPool8p1_pool1_part_0142
    gPool8p1_pool1_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0145 : BasePool := (.leaf ⟨((7575, 1674, 6318), (4050,
    -8793,
    -2526), (5130,
    4470, -7335)), 0, 6, 23, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0146 : BasePool := (.leaf ⟨((6615, 6570, 3630), (-4470,
    7335,
    -5130), (-6030, 1770,
    7785)), 0, 0, 20, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0147 : BasePool := (.node gPool8p1_pool1_part_0145
    gPool8p1_pool1_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0148 : BasePool := (.node gPool8p1_pool1_part_0144
    gPool8p1_pool1_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0149 : BasePool := (.leaf ⟨((2605, 1240, 9580), (4360,
    -9005,
    -20), (8620,
    4180, -2885)), 1, 0, 8, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0150 : BasePool := (.leaf ⟨((-5125, -3380, -7900), (-1900,
    -8525, 4880), (-8380,
    4000, 3725)), 3, 0, 20, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0151 : BasePool := (.node gPool8p1_pool1_part_0149
    gPool8p1_pool1_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0152 : BasePool := (.leaf ⟨((-5645, -8260, -80), (6940,
    -4795,
    5380),
    (-4480, 2980, 8435)), 3, 0, 22, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0153 : BasePool := (.leaf ⟨((-9225, -3630, 1350), (-2442,
    2745, -9306),
    (3006, -8910, -3417)), 0, 2, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0154 : BasePool := (.node gPool8p1_pool1_part_0152
    gPool8p1_pool1_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0155 : BasePool := (.node gPool8p1_pool1_part_0151
    gPool8p1_pool1_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0156 : BasePool := (.node gPool8p1_pool1_part_0148
    gPool8p1_pool1_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0157 : BasePool := (.node gPool8p1_pool1_part_0141
    gPool8p1_pool1_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0158 : BasePool := (.leaf ⟨((9657, -1770,
    1926), (174, 7785, 6282), (-2610, -6030, 7545)), 0, 2, 8, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0159 : BasePool := (.leaf ⟨((-7545, 1530, 6390),
    (-5202, -7335, -4386), (4014, -6630, 6327)), 0, 2, 15, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0160 : BasePool := (.node gPool8p1_pool1_part_0158
    gPool8p1_pool1_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0161 : BasePool := (.leaf ⟨((3177, -150,
    9486), (-3714, -9225, 1098), (8730, -3870, -2985)), 0, 2, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0162 : BasePool := (.leaf ⟨((7545, -6570, 90),
    (5058, 5895, 6306), (-4194, -4710, 7767)), 0, 3, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0163 : BasePool := (.node gPool8p1_pool1_part_0161
    gPool8p1_pool1_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0164 : BasePool := (.node gPool8p1_pool1_part_0160
    gPool8p1_pool1_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0165 : BasePool := (.leaf ⟨((7047,
    -6090, 3654), (1554, 6345, 7578), (-6930, -4770, 5415)), 0, 3, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0166 : BasePool := (.leaf ⟨((1065, -7470,
    -6570), (-4122, -6345, 6546), (-9054, 2010, -3753)), 0, 3, 11, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0167 : BasePool := (.node gPool8p1_pool1_part_0165
    gPool8p1_pool1_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0168 : BasePool := (.leaf ⟨((7977,
    1350, -5886), (3186, -9225, 2202), (-5130, -3630, -7785)), 0, 3, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0169 : BasePool := (.leaf ⟨((6009,
    -5130, 6138), (-7470, -6345, 2010), (2862, -5790, -7641)), 0, 3, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0170 : BasePool := (.node gPool8p1_pool1_part_0168
    gPool8p1_pool1_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0171 : BasePool := (.node gPool8p1_pool1_part_0167
    gPool8p1_pool1_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0172 : BasePool := (.node gPool8p1_pool1_part_0164
    gPool8p1_pool1_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0173 : BasePool := (.leaf ⟨((-7623, -5310, 3714), (2214,
    3255,
    9198), (-6090, 7830, -1305)), 0, 3, 19,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0174 : BasePool := (.leaf ⟨((4455, 8730, 2010), (1602,
    -2985,
    9414), (8814, -3870, -2727)), 0, 3, 23, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0175 : BasePool := (.node gPool8p1_pool1_part_0173
    gPool8p1_pool1_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0176 : BasePool := (.leaf ⟨((-5193, -3870, -7626), (-7974,
    5415, 2682), (3090, 7470, -5895)), 0, 3, 23,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0177 : BasePool := (.leaf ⟨((-9303, 450, 3654), (3546,
    -1575,
    9222), (990, 9870, 1305)), 0, 3, 24, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0178 : BasePool := (.node gPool8p1_pool1_part_0176
    gPool8p1_pool1_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0179 : BasePool := (.node gPool8p1_pool1_part_0175
    gPool8p1_pool1_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0180 : BasePool := (.leaf ⟨((-855, -9810, 1770), (7974,
    393,
    6030), (-5982, 1926, 7785)), 0, 4, 2,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0181 : BasePool := (.leaf ⟨((-7623, 3714, -5310), (-6090,
    -1305, 7830), (2214, 9198, 3255)), 0, 4, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0182 : BasePool := (.node gPool8p1_pool1_part_0180
    gPool8p1_pool1_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0183 : BasePool := (.leaf ⟨((5481, 7542, -3630), (5742,
    -231,
    8190), (6090, -6570, -4455)), 0, 4, 24, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0184 : BasePool := (.leaf ⟨((-4455, 6090, -6570), (-3630,
    5481, 7542), (8190, 5742, -231)), 0, 6, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0185 : BasePool := (.node gPool8p1_pool1_part_0183
    gPool8p1_pool1_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0186 : BasePool := (.node gPool8p1_pool1_part_0182
    gPool8p1_pool1_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0187 : BasePool := (.node gPool8p1_pool1_part_0179
    gPool8p1_pool1_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0188 : BasePool := (.node gPool8p1_pool1_part_0172
    gPool8p1_pool1_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0189 : BasePool := (.node gPool8p1_pool1_part_0157
    gPool8p1_pool1_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0190 : BasePool := (.leaf ⟨((-825, 1026, -9918), (-8550,
    -5193, 174), (-5130,
    8490, 1305)), 0, 6, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0191 : BasePool := (.leaf ⟨((8505, 2790, -4470), (450,
    -8841,
    -4662), (-5250, 3762,
    -7641)), 0, 6, 21, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0192 : BasePool := (.node gPool8p1_pool1_part_0190
    gPool8p1_pool1_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0193 : BasePool := (.leaf ⟨((8459, -4360, -3088), (4088,
    9005,
    -1516), (3440, 20,
    9395)), 1, 2, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0194 : BasePool := (.leaf ⟨((-8389, 20, -5452), (-5348,
    1915,
    8236), (1060, 9820, -1595)),
    1, 2, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0195 : BasePool := (.node gPool8p1_pool1_part_0193
    gPool8p1_pool1_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0196 : BasePool := (.node gPool8p1_pool1_part_0192
    gPool8p1_pool1_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0197 : BasePool := (.leaf ⟨((4469, 8840, -1408), (-8008,
    3245,
    -5044), (-4000, 3380,
    8525)), 1, 2, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0198 : BasePool := (.leaf ⟨((7661, -1540, 6248), (-2948,
    7795,
    5536), (-5720, -6080, 5515)),
    1, 2, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0199 : BasePool := (.node gPool8p1_pool1_part_0197
    gPool8p1_pool1_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0200 : BasePool := (.leaf ⟨((7435, 2320, 6280), (4304,
    -8845,
    -1828), (5128, 4060,
    -7571)), 1, 2, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0201 : BasePool := (.leaf ⟨((9589, 760, 2752), (2248,
    -7955,
    -5636), (1760, 6020, -7795)),
    1, 2, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0202 : BasePool := (.node gPool8p1_pool1_part_0200
    gPool8p1_pool1_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0203 : BasePool := (.node gPool8p1_pool1_part_0199
    gPool8p1_pool1_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0204 : BasePool := (.node gPool8p1_pool1_part_0196
    gPool8p1_pool1_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0205 : BasePool := (.leaf ⟨((6293, 3440, -6976), (2320,
    -9395,
    -2540),
    (-7424, -20, -6707)), 1, 2, 16, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0206 : BasePool := (.leaf ⟨((9395, -2080, -2740), (3424,
    4885,
    8032), (-332,
    -8480, 5299)), 1, 2, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0207 : BasePool := (.node gPool8p1_pool1_part_0205
    gPool8p1_pool1_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0208 : BasePool := (.leaf ⟨((-6707, -6560, -3476), (-4960,
    7445, -4480),
    (5524, -1280, -8243)), 1, 2, 19, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0209 : BasePool := (.leaf ⟨((-8149, -5800, -232), (3832,
    -5075, -7724),
    (4360, -6380, 6355)), 1, 2, 21, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0210 : BasePool := (.node gPool8p1_pool1_part_0208
    gPool8p1_pool1_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0211 : BasePool := (.node gPool8p1_pool1_part_0207
    gPool8p1_pool1_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0212 : BasePool := (.leaf ⟨((3445, 2080, 9160), (-1856,
    9715,
    -1508), (-9208, -1180, 3731)), 1, 2, 22, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0213 : BasePool := (.leaf ⟨((9365, 1280, -3280), (-1856,
    9715,
    -1508), (2992, 2020, 9331)), 1, 2, 22, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0214 : BasePool := (.node gPool8p1_pool1_part_0212
    gPool8p1_pool1_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0215 : BasePool := (.leaf ⟨((-5771, -4640, -6728), (-4928,
    -4595, 7396), (-6520, 7580, 365)), 1, 2, 24, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0216 : BasePool := (.leaf ⟨((-3541, -7720, 5288), (6712,
    -6035,
    -4316), (6520, 2020, 7315)), 1, 3, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0217 : BasePool := (.node gPool8p1_pool1_part_0215
    gPool8p1_pool1_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0218 : BasePool := (.node gPool8p1_pool1_part_0214
    gPool8p1_pool1_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0219 : BasePool := (.node gPool8p1_pool1_part_0211
    gPool8p1_pool1_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0220 : BasePool := (.node gPool8p1_pool1_part_0204
    gPool8p1_pool1_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0221 : BasePool := (.leaf ⟨((-8627,
    4180, -2864), (-3500, -9005, -2600), (-3664, -1240, 9227)), 1, 3, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0222 : BasePool := (.leaf ⟨((595, -8780,
    -4760), (9716, -595, 2312), (-2312, -4760, 8491)), 1, 3, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0223 : BasePool := (.node gPool8p1_pool1_part_0221
    gPool8p1_pool1_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0224 : BasePool := (.leaf ⟨((-3973,
    -4060, -8236), (5900, -8005, 1100), (-7036, -4420, 5573)), 1, 3, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0225 : BasePool := (.leaf ⟨((1285, 1420,
    9820), (8764, -4805, -452), (4652, 8660, -1861)), 1, 3, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0226 : BasePool := (.node gPool8p1_pool1_part_0224
    gPool8p1_pool1_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0227 : BasePool := (.node gPool8p1_pool1_part_0223
    gPool8p1_pool1_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0228 : BasePool := (.leaf ⟨((-6835, 620, 7280), (3436,
    -8525,
    3952), (6448, 5200, 5611)), 1, 3, 6, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0229 : BasePool := (.leaf ⟨((8747,
    4280, -2296), (1240, 2605, 9580), (4696, -8660, 1747)), 1, 3, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0230 : BasePool := (.node gPool8p1_pool1_part_0228
    gPool8p1_pool1_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0231 : BasePool := (.leaf ⟨((-4987,
    -7300, -4684), (8180, -5755, 260), (-2884, -3700, 8837)), 1, 3, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0232 : BasePool := (.leaf ⟨((-9995, -80,
    -440), (-304, 8435, 5372), (328, 5380, -8429)), 1, 3, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0233 : BasePool := (.node gPool8p1_pool1_part_0231
    gPool8p1_pool1_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0234 : BasePool := (.node gPool8p1_pool1_part_0230
    gPool8p1_pool1_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0235 : BasePool := (.node gPool8p1_pool1_part_0227
    gPool8p1_pool1_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0236 : BasePool := (.leaf ⟨((-3781, -9220, -892), (8492,
    -3835, 3644), (-3700, 620, 9275)), 1, 3, 8, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0237 : BasePool := (.leaf ⟨((3307, 8800, 3424), (9440,
    -2995,
    -1420), (-224, 3700, -9293)), 1, 3, 9, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0238 : BasePool := (.node gPool8p1_pool1_part_0236
    gPool8p1_pool1_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0239 : BasePool := (.leaf ⟨((-9355, -3520, 440), (-2464,
    5555,
    -7948), (2552, -7540, -6061)), 1, 3, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0240 : BasePool := (.leaf ⟨((8627, 3980, -3136), (1420,
    4045,
    9040), (4864, -8240, 2923)), 1, 3, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0241 : BasePool := (.node gPool8p1_pool1_part_0239
    gPool8p1_pool1_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0242 : BasePool := (.node gPool8p1_pool1_part_0238
    gPool8p1_pool1_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0243 : BasePool := (.leaf ⟨((6971, 3980, 5972), (-7172,
    4165,
    5596), (-260, -8180, 5755)), 1, 3, 14, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0244 : BasePool := (.leaf ⟨((3245, 3380, 8840), (5044,
    -8525,
    1408), (8008, 4000, -4469)), 1, 3, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0245 : BasePool := (.node gPool8p1_pool1_part_0243
    gPool8p1_pool1_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0246 : BasePool := (.leaf ⟨((-5365, -7480, 3920), (-3016,
    6035, 7388), (-7888, 2780, -5491)), 1, 3, 17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0247 : BasePool := (.leaf ⟨((-8635, 4220, 2780), (-3476,
    -965,
    -9332), (-3668, -9020, 2299)), 1, 3, 18, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0248 : BasePool := (.node gPool8p1_pool1_part_0246
    gPool8p1_pool1_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0249 : BasePool := (.node gPool8p1_pool1_part_0245
    gPool8p1_pool1_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0250 : BasePool := (.node gPool8p1_pool1_part_0242
    gPool8p1_pool1_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0251 : BasePool := (.node gPool8p1_pool1_part_0235
    gPool8p1_pool1_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0252 : BasePool := (.node gPool8p1_pool1_part_0220
    gPool8p1_pool1_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0253 : BasePool := (.node gPool8p1_pool1_part_0189
    gPool8p1_pool1_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0254 : BasePool := (.node gPool8p1_pool1_part_0126
    gPool8p1_pool1_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0255 : BasePool := (.leaf ⟨((6355, -6380, 4360), (-7724,
    -5075,
    3832), (-232, -5800, -8149)), 1, 3, 19, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0256 : BasePool := (.leaf ⟨((-3731, 2980, -8792), (-3292,
    8435,
    4256), (8680, 4480, -2165)), 1, 3, 19, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0257 : BasePool := (.node gPool8p1_pool1_part_0255
    gPool8p1_pool1_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0258 : BasePool := (.leaf ⟨((-7405, -5380, 4040), (-6724,
    6125, -4168), (-232, -5800, -8149)), 1, 3, 19, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0259 : BasePool := (.leaf ⟨((-5075, 3880, -7700), (1624,
    9205, 3568), (8468, 560, -5299)), 1, 3, 19, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0260 : BasePool := (.node gPool8p1_pool1_part_0258
    gPool8p1_pool1_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0261 : BasePool := (.node gPool8p1_pool1_part_0257
    gPool8p1_pool1_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0262 : BasePool := (.leaf ⟨((2171, 1940, 9572),
    (2428, -9605, 1396), (9460, 2020, -2555)), 1, 3, 20, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0263 : BasePool := (.leaf ⟨((-9101, -1520, 3868), (3632,
    -7435, 5624), (2020, 6520, 7315)), 1, 3, 24, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0264 : BasePool := (.node gPool8p1_pool1_part_0262
    gPool8p1_pool1_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0265 : BasePool := (.leaf ⟨((-8525, -3380, 4000), (5044,
    -3245, 8008), (-1408, 8840, 4469)), 1, 3, 24, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0266 : BasePool := (.leaf ⟨((-8891, 4588, -20), (1340,
    2555,
    -9580), (-4388, -8516, -2885)), 1, 4, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0267 : BasePool := (.node gPool8p1_pool1_part_0265
    gPool8p1_pool1_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0268 : BasePool := (.node gPool8p1_pool1_part_0264
    gPool8p1_pool1_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0269 : BasePool := (.node gPool8p1_pool1_part_0261
    gPool8p1_pool1_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0270 : BasePool := (.leaf ⟨((5299, 3568,
    -7700), (560, -9205, -3880), (-8468, 1624, -5075)), 1, 4, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0271 : BasePool := (.leaf ⟨((-1453, -6196,
    -7720), (1396, -7853, 6040), (-9800, -200, 2005)), 1, 4, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0272 : BasePool := (.node gPool8p1_pool1_part_0270
    gPool8p1_pool1_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0273 : BasePool := (.leaf ⟨((-7403,
    1504, -6560), (6496, 4147, -6380), (1760, -8980, -4045)), 1, 4, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0274 : BasePool := (.leaf ⟨((-6061, -5452,
    -5800), (3700, 4525, -8120), (7048, -7064, -725)), 1, 4, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0275 : BasePool := (.node gPool8p1_pool1_part_0273
    gPool8p1_pool1_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0276 : BasePool := (.node gPool8p1_pool1_part_0272
    gPool8p1_pool1_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0277 : BasePool := (.leaf ⟨((-5261, -8252, 2080), (-5180,
    1165, -8480), (6752, -5536, -4885)), 1, 4, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0278 : BasePool := (.leaf ⟨((-9365, -80, 3520), (-2768,
    6349,
    -7220), (-2176, -7732, -5965)), 1, 4, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0279 : BasePool := (.node gPool8p1_pool1_part_0277
    gPool8p1_pool1_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0280 : BasePool := (.leaf ⟨((-3347, -6404, -6920), (9404,
    -2797, -1960), (-680, -7160, 6955)), 1, 4, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0281 : BasePool := (.leaf ⟨((8845, -2960, -3620), (-3248,
    -9461, -200), (-3364, 1352, -9325)), 1, 4, 7, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0282 : BasePool := (.node gPool8p1_pool1_part_0280
    gPool8p1_pool1_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0283 : BasePool := (.node gPool8p1_pool1_part_0279
    gPool8p1_pool1_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0284 : BasePool := (.node gPool8p1_pool1_part_0276
    gPool8p1_pool1_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0285 : BasePool := (.node gPool8p1_pool1_part_0269
    gPool8p1_pool1_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0286 : BasePool := (.leaf ⟨((8627, -3136, 3980), (4864,
    2923,
    -8240), (1420, 9040,
    4045)), 1, 4, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0287 : BasePool := (.leaf ⟨((-8659, 5012, -40), (-2900,
    -5075,
    -8120), (-4088, -7016,
    5845)), 1, 4, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0288 : BasePool := (.node gPool8p1_pool1_part_0286
    gPool8p1_pool1_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0289 : BasePool := (.leaf ⟨((2549, -4432, 8600), (5680,
    7885,
    2380), (-7832, 4276,
    4525)), 1, 4, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0290 : BasePool := (.leaf ⟨((-4045, 1760, -8980), (4288,
    -8309, -3560), (-8084, -5288,
    2605)), 1, 4, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0291 : BasePool := (.node gPool8p1_pool1_part_0289
    gPool8p1_pool1_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0292 : BasePool := (.node gPool8p1_pool1_part_0288
    gPool8p1_pool1_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0293 : BasePool := (.leaf ⟨((1907, 8624, 4700), (176, 4757,
    -8800),
    (-9820, 1760, 755)), 1, 4, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0294 : BasePool := (.leaf ⟨((-8749, -568, 4820), (-4360,
    -3445, -8320), (2132,
    -9376, 2765)), 1, 4, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0295 : BasePool := (.node gPool8p1_pool1_part_0293
    gPool8p1_pool1_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0296 : BasePool := (.leaf ⟨((-8749, 2132, -4360), (-4820,
    -2765, 8320),
    (568, 9376, 3445)), 1, 4, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0297 : BasePool := (.leaf ⟨((7547, -6196, 2180), (6404,
    6203,
    -4540), (1460,
    4820, 8645)), 1, 4, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0298 : BasePool := (.node gPool8p1_pool1_part_0296
    gPool8p1_pool1_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0299 : BasePool := (.node gPool8p1_pool1_part_0295
    gPool8p1_pool1_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0300 : BasePool := (.node gPool8p1_pool1_part_0292
    gPool8p1_pool1_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0301 : BasePool := (.leaf ⟨((-5365, -7480, 3920), (-6728,
    979, -7340), (5104, -6572, -5555)), 1, 4, 17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0302 : BasePool := (.leaf ⟨((-9331, 1508, -3280), (-2020,
    -9715, 1280), (-2992, 1856, 9365)), 1, 4, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0303 : BasePool := (.node gPool8p1_pool1_part_0301
    gPool8p1_pool1_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0304 : BasePool := (.leaf ⟨((8315, -4420, 3380), (52,
    6139, 7900), (-5564, -6548, 5125)), 1, 4, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0305 : BasePool := (.leaf ⟨((-6853, 1004, 7220), (-7004,
    -3653, -6140), (2020, -9260, 3205)), 1, 4, 18, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0306 : BasePool := (.node gPool8p1_pool1_part_0304
    gPool8p1_pool1_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0307 : BasePool := (.node gPool8p1_pool1_part_0303
    gPool8p1_pool1_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0308 : BasePool := (.leaf ⟨((-6989, -2048,
    -6860), (-4640, -6005, 6520), (-5452, 7736, 3245)), 1, 4, 18, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0309 : BasePool := (.leaf ⟨((-8581, 3308,
    -3940), (-4700, -1925, 8620), (2092, 9244, 3205)), 1, 4, 19, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0310 : BasePool := (.node gPool8p1_pool1_part_0308
    gPool8p1_pool1_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0311 : BasePool := (.leaf ⟨((-5051,
    -5732, 6460), (-8620, 2885, -4180), (532, -7676, -6395)), 1, 4, 19, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0312 : BasePool := (.leaf ⟨((5491,
    -4388, 7120), (-4060, -8845, -2320), (7312, -1616, -6635)), 1, 4, 24, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0313 : BasePool := (.node gPool8p1_pool1_part_0311
    gPool8p1_pool1_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0314 : BasePool := (.node gPool8p1_pool1_part_0310
    gPool8p1_pool1_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0315 : BasePool := (.node gPool8p1_pool1_part_0307
    gPool8p1_pool1_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0316 : BasePool := (.node gPool8p1_pool1_part_0300
    gPool8p1_pool1_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0317 : BasePool := (.node gPool8p1_pool1_part_0285
    gPool8p1_pool1_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0318 : BasePool := (.leaf ⟨((-9043, -1576, 3980), (-4024,
    -43,
    -9160), (1460, -9880, -595)),
    1, 4, 24, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0319 : BasePool := (.leaf ⟨((9395, -2740, -2080), (-3380,
    -6227, -7064), (640, 7336, -6773)), 1,
    6, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0320 : BasePool := (.node gPool8p1_pool1_part_0318
    gPool8p1_pool1_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0321 : BasePool := (.leaf ⟨((1555, 3016, 9412), (-9880,
    725,
    1400), (-260, -9512, 3091)), 1,
    6, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0322 : BasePool := (.leaf ⟨((7795, -6140, -1280), (-1540,
    -3853, 9104), (-6080, -6896, -3947)), 1, 6,
    9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0323 : BasePool := (.node gPool8p1_pool1_part_0321
    gPool8p1_pool1_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0324 : BasePool := (.node gPool8p1_pool1_part_0320
    gPool8p1_pool1_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0325 : BasePool := (.leaf ⟨((-9275, -3332, -1724), (-2900,
    3451, 8932), (-2380, 8780,
    -4165)), 1, 6, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0326 : BasePool := (.leaf ⟨((-9595, 812, -2716), (-1540,
    -9541, 2588), (-2380, 2900,
    9275)), 1, 6, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0327 : BasePool := (.node gPool8p1_pool1_part_0325
    gPool8p1_pool1_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0328 : BasePool := (.leaf ⟨((9605, -2428, -1396), (-1940,
    -2171, -9572), (2020,
    9460, -2555)), 1, 6, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0329 : BasePool := (.leaf ⟨((595, -9716, -2312), (8780,
    -595,
    4760), (-4760, -2312,
    8491)), 1, 6, 15, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0330 : BasePool := (.node gPool8p1_pool1_part_0328
    gPool8p1_pool1_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0331 : BasePool := (.node gPool8p1_pool1_part_0327
    gPool8p1_pool1_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0332 : BasePool := (.node gPool8p1_pool1_part_0324
    gPool8p1_pool1_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0333 : BasePool := (.leaf ⟨((-5075, -4664, 7252), (8120,
    245,
    5840), (-2900, 8848, 3661)), 1, 6, 18, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0334 : BasePool := (.leaf ⟨((-2555, -8468, -4676), (-4060,
    -3451,
    8468), (-8780, 4060, -2555)), 1, 6, 19, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0335 : BasePool := (.node gPool8p1_pool1_part_0333
    gPool8p1_pool1_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0336 : BasePool := (.leaf ⟨((-8645, 3364, 3748), (4820,
    7685,
    4220), (-1460, 5452, -8261)), 1, 6, 19, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0337 : BasePool := (.leaf ⟨((9715, 928, -2204), (2080,
    -7829,
    5872),
    (-1180, -6160, -7795)), 1, 6, 20, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0338 : BasePool := (.node gPool8p1_pool1_part_0336
    gPool8p1_pool1_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0339 : BasePool := (.node gPool8p1_pool1_part_0335
    gPool8p1_pool1_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0340 : BasePool := (.leaf ⟨((8555, -4192, 3056), (-4640,
    -8819, 892), (2320, -2180, -9485)), 1, 6, 20, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0341 : BasePool := (.leaf ⟨((9605, 1940, -2020), (2020,
    -9797,
    196), (-1940, -596, -9797)), 1, 6, 21, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0342 : BasePool := (.node gPool8p1_pool1_part_0340
    gPool8p1_pool1_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0343 : BasePool := (.leaf ⟨((3245, -3592, 8756), (-4760,
    7381, 4792), (-8180, -5720, 685)), 1, 6, 22, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0344 : BasePool := (.leaf ⟨((8555, -5104, -928), (-4880,
    -8525,
    1900), (-1760, -1172, -9779)), 1, 6, 22, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0345 : BasePool := (.node gPool8p1_pool1_part_0343
    gPool8p1_pool1_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0346 : BasePool := (.node gPool8p1_pool1_part_0342
    gPool8p1_pool1_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0347 : BasePool := (.node gPool8p1_pool1_part_0339
    gPool8p1_pool1_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0348 : BasePool := (.node gPool8p1_pool1_part_0332
    gPool8p1_pool1_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0349 : BasePool := (.leaf ⟨((-3973,
    -580, -9164), (-2740, 9605, 580), (8764, 2740, -3973)), 2, 2, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0350 : BasePool := (.leaf ⟨((-1709, -7220,
    -6712), (-8588, 4435, -2584), (4840, 5320, -6955)), 2, 2, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0351 : BasePool := (.node gPool8p1_pool1_part_0349
    gPool8p1_pool1_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0352 : BasePool := (.leaf ⟨((8315, 4820,
    -2780), (5156, -4795, 7108), (2092, -7340, -6469)), 2, 2, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0353 : BasePool := (.leaf ⟨((-8275, -5620,
    -200), (1676, -2125, -9632), (5368, -8000, 2699)), 2, 2, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0354 : BasePool := (.node gPool8p1_pool1_part_0352
    gPool8p1_pool1_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0355 : BasePool := (.node gPool8p1_pool1_part_0351
    gPool8p1_pool1_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0356 : BasePool := (.leaf ⟨((-8645, -980, 4940), (-1724,
    -8645, -4732), (4732, -4940, 7301)), 2, 2, 2, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0357 : BasePool := (.leaf ⟨((1555, 4420, 8840), (-9724,
    2285,
    568), (-1768, -8680, 4651)), 2, 2, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0358 : BasePool := (.node gPool8p1_pool1_part_0356
    gPool8p1_pool1_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0359 : BasePool := (.leaf ⟨((-9989, -140, 548), (548,
    -4795,
    8764), (140, 8780, 4795)), 2, 2, 7, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0360 : BasePool := (.leaf ⟨((8075,
    -1120, 5800), (-1856, 8845, 4292), (-5608, -4540, 6931)), 2, 2, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0361 : BasePool := (.node gPool8p1_pool1_part_0359
    gPool8p1_pool1_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0362 : BasePool := (.node gPool8p1_pool1_part_0358
    gPool8p1_pool1_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0363 : BasePool := (.node gPool8p1_pool1_part_0355
    gPool8p1_pool1_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0364 : BasePool := (.leaf ⟨((-8149, 4040, 4168), (-232,
    -7405,
    6724), (5800, 5380, 6125)), 2, 2, 9, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0365 : BasePool := (.leaf ⟨((8819, 4640, 892), (4192,
    -8555,
    3056), (2180, -2320, -9485)), 2, 2, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0366 : BasePool := (.node gPool8p1_pool1_part_0364
    gPool8p1_pool1_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0367 : BasePool := (.leaf ⟨((-2605, -6280, -7340), (-7624,
    6005, -2432), (5932, 4960, -6349)), 2, 2, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0368 : BasePool := (.leaf ⟨((6227, 3380, -7064), (2740,
    -9395,
    -2080), (-7336, -640, -6773)), 2, 2, 13, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0369 : BasePool := (.node gPool8p1_pool1_part_0367
    gPool8p1_pool1_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0370 : BasePool := (.node gPool8p1_pool1_part_0366
    gPool8p1_pool1_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0371 : BasePool := (.leaf ⟨((-4045, -8980, -1760), (-8084,
    2605, 5288), (-4288, 3560, -8309)), 2, 2, 14,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0372 : BasePool := (.leaf ⟨((-7181, 4960, 4892), (-608,
    -7445,
    6656), (6940, 4480, 5645)), 2, 2, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0373 : BasePool := (.node gPool8p1_pool1_part_0371
    gPool8p1_pool1_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0374 : BasePool := (.leaf ⟨((3323, 3500, 8764), (-9380,
    2245,
    2660), (-1036, -9100, 4027)), 2, 2, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0375 : BasePool := (.leaf ⟨((-9995, -80, 440), (-304, 8435,
    -5372), (-328, -5380, -8429)), 2, 2, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0376 : BasePool := (.node gPool8p1_pool1_part_0374
    gPool8p1_pool1_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0377 : BasePool := (.node gPool8p1_pool1_part_0373
    gPool8p1_pool1_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0378 : BasePool := (.node gPool8p1_pool1_part_0370
    gPool8p1_pool1_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0379 : BasePool := (.node gPool8p1_pool1_part_0363
    gPool8p1_pool1_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0380 : BasePool := (.node gPool8p1_pool1_part_0348
    gPool8p1_pool1_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0381 : BasePool := (.node gPool8p1_pool1_part_0317
    gPool8p1_pool1_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0382 : BasePool := (.leaf ⟨((-9275, 2380, 2900), (1724,
    -4165,
    8932),
    (3332, 8780, 3451)), 2, 2, 19, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0383 : BasePool := (.leaf ⟨((-7979, 5800, -1672), (1928,
    5075,
    8404), (5720,
    6380, -5165)), 2, 2, 19, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0384 : BasePool := (.node gPool8p1_pool1_part_0382
    gPool8p1_pool1_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0385 : BasePool := (.leaf ⟨((6541, -2660, 7088), (5788,
    7795,
    -2416),
    (-4880, 5680, 6635)), 2, 2, 20, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0386 : BasePool := (.leaf ⟨((-8147, -5720, 1004), (200,
    -2005,
    -9800), (5804,
    -7960, 1747)), 2, 2, 21, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0387 : BasePool := (.node gPool8p1_pool1_part_0385
    gPool8p1_pool1_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0388 : BasePool := (.node gPool8p1_pool1_part_0384
    gPool8p1_pool1_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0389 : BasePool := (.leaf ⟨((-5779, -7900, -2072), (-1828,
    3725,
    -9104), (7960, -4880, -3595)), 2, 2, 22, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0390 : BasePool := (.leaf ⟨((-4499, 280, -8932), (-2632,
    9515,
    1624), (8540, 3080, -4205)), 2, 2, 24, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0391 : BasePool := (.node gPool8p1_pool1_part_0389
    gPool8p1_pool1_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0392 : BasePool := (.leaf ⟨((3539, 9260, -1352), (-4652,
    2995,
    8336), (8120, -2320, 5365)), 2, 3, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0393 : BasePool := (.leaf ⟨((-3115, -5320, -7880), (1064,
    8045,
    -5852), (9448, -2660, -1939)), 2, 3, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0394 : BasePool := (.node gPool8p1_pool1_part_0392
    gPool8p1_pool1_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0395 : BasePool := (.node gPool8p1_pool1_part_0391
    gPool8p1_pool1_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0396 : BasePool := (.node gPool8p1_pool1_part_0388
    gPool8p1_pool1_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0397 : BasePool := (.leaf ⟨((-9043, 1460,
    4024), (3980, -595, 9160), (1576, 9880, -43)), 2, 3, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0398 : BasePool := (.leaf ⟨((-7403, -1760, -6496),
    (-6560, 4045, 6380), (1504, 8980, -4147)), 2, 3, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0399 : BasePool := (.node gPool8p1_pool1_part_0397
    gPool8p1_pool1_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0400 : BasePool := (.leaf ⟨((9485, -2980, 1120),
    (-3164, -8435, 4352), (-352, -4480, -8939)), 2, 3, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0401 : BasePool := (.leaf ⟨((8813, -3880, 2716),
    (-3880, -9205, -560), (2716, -560, -9613)), 2, 3, 10, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0402 : BasePool := (.node gPool8p1_pool1_part_0400
    gPool8p1_pool1_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0403 : BasePool := (.node gPool8p1_pool1_part_0399
    gPool8p1_pool1_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0404 : BasePool := (.leaf ⟨((1709,
    9320, -3212), (8312, -3115, -4616), (-5300, -1880, -8275)), 2, 3, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0405 : BasePool := (.leaf ⟨((8659,
    -2900, 4088), (5012, 5075, -7016), (-40, 8120, 5845)), 2, 3, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0406 : BasePool := (.node gPool8p1_pool1_part_0404
    gPool8p1_pool1_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0407 : BasePool := (.leaf ⟨((8627,
    560, -5036), (4880, -3595, 7960), (-1364, -9320, -3373)), 2, 3, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0408 : BasePool := (.leaf ⟨((-3571,
    -9040, -2372), (9328, -3605, -304), (-580, -2320, 9715)), 2, 3, 13, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0409 : BasePool := (.node gPool8p1_pool1_part_0407
    gPool8p1_pool1_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0410 : BasePool := (.node gPool8p1_pool1_part_0406
    gPool8p1_pool1_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0411 : BasePool := (.node gPool8p1_pool1_part_0403
    gPool8p1_pool1_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0412 : BasePool := (.node gPool8p1_pool1_part_0396
    gPool8p1_pool1_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0413 : BasePool := (.leaf ⟨((5075, 7880, -3500), (-1624,
    -3115, -9368), (-8468, 5320, -301)), 2, 3,
    13, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0414 : BasePool := (.leaf ⟨((7675, 5620, -3100), (6076,
    -4805,
    6332), (2068, -6740, -7099)), 2, 3, 14,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0415 : BasePool := (.node gPool8p1_pool1_part_0413
    gPool8p1_pool1_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0416 : BasePool := (.leaf ⟨((9203, 3920, 196), (-3920,
    9205,
    -40), (-196, -40, 10003)), 2, 3, 15,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0417 : BasePool := (.leaf ⟨((-9787, -1420, 1516), (-2020,
    4805, -8540), (484, -8660, -4987)), 2, 3, 15,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0418 : BasePool := (.node gPool8p1_pool1_part_0416
    gPool8p1_pool1_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0419 : BasePool := (.node gPool8p1_pool1_part_0415
    gPool8p1_pool1_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0420 : BasePool := (.leaf ⟨((2699, 8000, 5368), (-9632,
    2125,
    1676), (200, -5620, 8275)), 2,
    3, 15, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0421 : BasePool := (.leaf ⟨((3221, 8240, 4672), (4528,
    2995,
    -8404), (-8320, 4820, -2765)), 2, 3, 20,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0422 : BasePool := (.node gPool8p1_pool1_part_0420
    gPool8p1_pool1_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0423 : BasePool := (.leaf ⟨((-9715, 1280, 2020), (-1856,
    -9365, -2992), (1508, -3280, 9331)), 2, 3,
    20, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0424 : BasePool := (.leaf ⟨((9779, -1900, 928), (-1172,
    -8525,
    -5104), (1760, 4880, -8555)), 2, 3, 23,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0425 : BasePool := (.node gPool8p1_pool1_part_0423
    gPool8p1_pool1_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0426 : BasePool := (.node gPool8p1_pool1_part_0422
    gPool8p1_pool1_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0427 : BasePool := (.node gPool8p1_pool1_part_0419
    gPool8p1_pool1_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0428 : BasePool := (.leaf ⟨((-3667, -6520, -6644), (-3160,
    -5845, 7480), (-8756,
    4840, 83)), 2, 3, 23, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0429 : BasePool := (.leaf ⟨((6203, 4820, 6196), (4540,
    -8645,
    2180), (6404, 1460,
    -7547)), 2, 3, 23, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0430 : BasePool := (.node gPool8p1_pool1_part_0428
    gPool8p1_pool1_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0431 : BasePool := (.leaf ⟨((3973, 7036, 5900), (8236,
    -5573,
    1100), (4060, 4420,
    -8005)), 2, 4, 1, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0432 : BasePool := (.leaf ⟨((6541, -7088, 2660), (4880,
    6635,
    5680), (-5788, -2416,
    7795)), 2, 4, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0433 : BasePool := (.node gPool8p1_pool1_part_0431
    gPool8p1_pool1_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0434 : BasePool := (.node gPool8p1_pool1_part_0430
    gPool8p1_pool1_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0435 : BasePool := (.leaf ⟨((6443, 6776, -3560), (-4376,
    -557,
    -8980),
    (-6280, 7340, 2605)), 2, 4, 7, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0436 : BasePool := (.leaf ⟨((6293, 3776, -6800), (-7424,
    307,
    -6700), (-2320,
    9260, 2995)), 2, 4, 7, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0437 : BasePool := (.node gPool8p1_pool1_part_0435
    gPool8p1_pool1_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0438 : BasePool := (.leaf ⟨((2477, 9164, 3160), (-9164,
    3277,
    -2320), (-3160,
    -2320, 9205)), 2, 4, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0439 : BasePool := (.leaf ⟨((-4165, -1180, -9020), (-9068,
    -251, 4220), (-724, 9932,
    -965)), 2, 4, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0440 : BasePool := (.node gPool8p1_pool1_part_0438
    gPool8p1_pool1_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0441 : BasePool := (.node gPool8p1_pool1_part_0437
    gPool8p1_pool1_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0442 : BasePool := (.node gPool8p1_pool1_part_0434
    gPool8p1_pool1_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0443 : BasePool := (.node gPool8p1_pool1_part_0427
    gPool8p1_pool1_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0444 : BasePool := (.node gPool8p1_pool1_part_0412
    gPool8p1_pool1_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0445 : BasePool := (.leaf ⟨((-7693, -6076, -2000),
    (-1724, -1043, 9800), (-6160, 7880, -245)), 2, 4, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0446 : BasePool := (.leaf ⟨((-1613, -9716, 1760),
    (-8716, 563, -4880), (4640, -2320, -8555)), 2, 4, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0447 : BasePool := (.node gPool8p1_pool1_part_0445
    gPool8p1_pool1_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0448 : BasePool := (.leaf ⟨((-5683, 944,
    -8180), (-5744, 6667, 4760), (5900, 7400, -3245)), 2, 4, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0449 : BasePool := (.leaf ⟨((5237, -3616, 7720),
    (-6016, -7987, 340), (6040, -4820, -6355)), 2, 4, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0450 : BasePool := (.node gPool8p1_pool1_part_0448
    gPool8p1_pool1_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0451 : BasePool := (.node gPool8p1_pool1_part_0447
    gPool8p1_pool1_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0452 : BasePool := (.leaf ⟨((-1165,
    -3280, -9380), (-9232, 3851, -200), (3676, 8632, -3475)), 2, 4, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0453 : BasePool := (.leaf ⟨((6955, 4360,
    5720), (3752, 4589, -8060), (-6136, 7748, 1555)), 2, 4, 13, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0454 : BasePool := (.node gPool8p1_pool1_part_0452
    gPool8p1_pool1_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0455 : BasePool := (.leaf ⟨((7547, 6404,
    -1460), (-6196, 6203, -4820), (-2180, 4540, 8645)), 2, 4, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0456 : BasePool := (.leaf ⟨((235, -1280,
    9920), (7168, -6899, -1060), (6976, 7132, 755)), 2, 4, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0457 : BasePool := (.node gPool8p1_pool1_part_0455
    gPool8p1_pool1_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0458 : BasePool := (.node gPool8p1_pool1_part_0454
    gPool8p1_pool1_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0459 : BasePool := (.node gPool8p1_pool1_part_0451
    gPool8p1_pool1_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0460 : BasePool := (.leaf ⟨((8627, 1364, -4880), (5036,
    -3373,
    7960), (-560, -9320, -3595)), 2, 4, 18, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0461 : BasePool := (.leaf ⟨((-1421, -5372, -8320), (-9860,
    1555, 680), (928, 8296, -5515)), 2, 4, 19, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0462 : BasePool := (.node gPool8p1_pool1_part_0460
    gPool8p1_pool1_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0463 : BasePool := (.leaf ⟨((-5491, -7312, 4060), (7120,
    -6635, -2320), (4388, 1616, 8845)), 2, 4, 23, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0464 : BasePool := (.leaf ⟨((-1235, -4820, -8680), (8492,
    4019, -3440), (5144, -7792, 3595)), 2, 4, 23, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0465 : BasePool := (.node gPool8p1_pool1_part_0463
    gPool8p1_pool1_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0466 : BasePool := (.node gPool8p1_pool1_part_0462
    gPool8p1_pool1_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0467 : BasePool := (.leaf ⟨((8389, -3452, 4220), (-4820,
    -8315, 2780), (2548, -4364, -8635)), 2, 4, 23,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0468 : BasePool := (.leaf ⟨((-8173, 764, -5720), (-2236,
    8723,
    4360), (5320, 4840, -6955)), 2, 4, 23, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0469 : BasePool := (.node gPool8p1_pool1_part_0467
    gPool8p1_pool1_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0470 : BasePool := (.leaf ⟨((-2285, -8120, -5380), (1672,
    -5771, 8000), (-9596, 928, 2675)), 2, 4, 24, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0471 : BasePool := (.leaf ⟨((8435, -4480, 2980), (4352,
    8939,
    1120), (-3164, 352, 9485)), 2, 4, 24, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0472 : BasePool := (.node gPool8p1_pool1_part_0470
    gPool8p1_pool1_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0473 : BasePool := (.node gPool8p1_pool1_part_0469
    gPool8p1_pool1_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0474 : BasePool := (.node gPool8p1_pool1_part_0466
    gPool8p1_pool1_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0475 : BasePool := (.node gPool8p1_pool1_part_0459
    gPool8p1_pool1_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0476 : BasePool := (.leaf ⟨((-595, 1256, -9908), (-9880,
    -1525, 400), (-1460, 9808,
    1331)), 2, 6, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0477 : BasePool := (.leaf ⟨((-3445, -9376, 568), (8320,
    -2765,
    4820), (-4360, 2132, 8749)),
    2, 6, 7, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0478 : BasePool := (.node gPool8p1_pool1_part_0476
    gPool8p1_pool1_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0479 : BasePool := (.leaf ⟨((-5485, 2204, -8072), (2020,
    9715,
    1280), (8120, -928, -5771)),
    2, 6, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0480 : BasePool := (.leaf ⟨((1805, -640, 9820), (-9440,
    -2933,
    1544), (2780, -9544, -1133)), 2, 6,
    8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0481 : BasePool := (.node gPool8p1_pool1_part_0479
    gPool8p1_pool1_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0482 : BasePool := (.node gPool8p1_pool1_part_0478
    gPool8p1_pool1_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0483 : BasePool := (.leaf ⟨((9325, -356, 3608), (3620, 365,
    -9320), (200, 9992, 469)), 2,
    6, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0484 : BasePool := (.leaf ⟨((-7795, -2416, 5788), (-5680,
    6635, -4880), (-2660, -7088, -6541)), 2, 6,
    9, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0485 : BasePool := (.node gPool8p1_pool1_part_0483
    gPool8p1_pool1_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0486 : BasePool := (.leaf ⟨((-6805, 2864, -6752), (-5680,
    -7885, 2380), (-4640, 5452, 6989)), 2,
    6, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0487 : BasePool := (.leaf ⟨((595, 9880, 1460), (-9160, -43,
    4024), (3980, -1576, 9043)), 2, 6, 15,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0488 : BasePool := (.node gPool8p1_pool1_part_0486
    gPool8p1_pool1_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0489 : BasePool := (.node gPool8p1_pool1_part_0485
    gPool8p1_pool1_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0490 : BasePool := (.node gPool8p1_pool1_part_0482
    gPool8p1_pool1_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0491 : BasePool := (.leaf ⟨((-7435, 4304, 5128), (-2320,
    -8845, 4060), (6280, 1828,
    7571)), 2, 6, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0492 : BasePool := (.leaf ⟨((5755, -2636, 7748), (3620,
    -7675,
    -5300), (7340, 5852,
    -3461)), 2, 6, 15, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0493 : BasePool := (.node gPool8p1_pool1_part_0491
    gPool8p1_pool1_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0494 : BasePool := (.leaf ⟨((-725, 232, -9976), (9800,
    1901,
    -668), (1880, -9820,
    -365)), 2, 6, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0495 : BasePool := (.leaf ⟨((-9275, 892, 3644), (-3700,
    -3781,
    -8492), (620, -9220,
    3835)), 2, 6, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0496 : BasePool := (.node gPool8p1_pool1_part_0494
    gPool8p1_pool1_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0497 : BasePool := (.node gPool8p1_pool1_part_0493
    gPool8p1_pool1_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0498 : BasePool := (.leaf ⟨((-4205, -5348, -7336), (-4060,
    8339, -3752),
    (8120, 1400, -5675)), 2, 6, 17, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0499 : BasePool := (.leaf ⟨((7675, -428, 6404), (700, 9979,
    -172), (-6380,
    580, 7685)), 2, 6, 19, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0500 : BasePool := (.node gPool8p1_pool1_part_0498
    gPool8p1_pool1_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0501 : BasePool := (.leaf ⟨((-9605, 340, 2780), (2780,
    2363,
    9316), (-340,
    9716, -2363)), 2, 6, 19, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0502 : BasePool := (.leaf ⟨((235, 8704, 4928), (-1280,
    4915,
    -8620), (-9920, -428,
    1229)), 2, 6, 19, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0503 : BasePool := (.node gPool8p1_pool1_part_0501
    gPool8p1_pool1_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0504 : BasePool := (.node gPool8p1_pool1_part_0500
    gPool8p1_pool1_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0505 : BasePool := (.node gPool8p1_pool1_part_0497
    gPool8p1_pool1_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0506 : BasePool := (.node gPool8p1_pool1_part_0490
    gPool8p1_pool1_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0507 : BasePool := (.node gPool8p1_pool1_part_0475
    gPool8p1_pool1_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0508 : BasePool := (.node gPool8p1_pool1_part_0444
    gPool8p1_pool1_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0509 : BasePool := (.node gPool8p1_pool1_part_0381
    gPool8p1_pool1_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p1_pool1_part_0510 : BasePool := (.node gPool8p1_pool1_part_0254
    gPool8p1_pool1_part_0509)

/-- Generated certificate root. -/
noncomputable def pool1 : BasePool := gPool8p1_pool1_part_0510

theorem pool1_ok : poolValid 23 29 dirs23 dirs29 pool1 = true := by
  decide +kernel

end Sun273568.Quad.Geo8
